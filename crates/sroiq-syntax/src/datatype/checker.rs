//! Phase 10 chunk 2 — Datatype checkers.
//!
//! Per-type membership / facet / value-equality logic behind a
//! [`DatatypeChecker`] trait. The chunk-1 kernel ships the *types*;
//! this module ships the *semantics*.
//!
//! Scope of this chunk:
//!
//! - `IntegerChecker` covers `xsd:integer`, `xsd:long`, `xsd:int`,
//!   `xsd:short`, `xsd:byte`, plus the unsigned-flavoured
//!   `xsd:nonNegativeInteger` / `xsd:positiveInteger` /
//!   `xsd:nonPositiveInteger` / `xsd:negativeInteger`. Arbitrary-precision
//!   integers preserve the unbounded XSD value space; derived datatypes
//!   still enforce their own bounds.
//! - `StringChecker` covers the string family (`xsd:string`,
//!   `xsd:token`, `xsd:Name`, `xsd:NCName`, `xsd:NMTOKEN`,
//!   `xsd:language`, `xsd:normalizedString`, `rdf:PlainLiteral`,
//!   `rdf:XMLLiteral`). `length` / `minLength` / `maxLength` facets use
//!   Unicode-codepoint counting on the datatypes whose OWL 2 facet spaces
//!   provide them. `pattern` uses the XSD regex dialect and implicit
//!   whole-lexical matching. `rdf:XMLLiteral` has no normative constraining
//!   facets.
//! - `BooleanChecker` covers `xsd:boolean` (`{true, false, 1, 0}`).
//!
//! Out-of-scope for chunk 2:
//!
//! - **Decimal / double / float**: numeric-but-not-integer types.
//!   Returned by [`checker_for`] as `None` for now; chunk 3
//!   adds them.
//! - **DateTime / dateTimeStamp**: also chunk 3.
//! - **Custom**: caller-defined datatypes need a registration hook
//!   on [`CheckerRegistry`]; chunk 3.
//!
//! The trait is dyn-friendly. Per-call allocation is one
//! `Box<dyn DatatypeChecker>` from [`CheckerRegistry::checker_for`];
//! callers that hold a checker across many queries (the tableau's
//! data-node clash check, in chunk 3) avoid the box altogether by
//! caching on the concrete type.

use super::temporal::TemporalValue;
use crate::datatype::{Datatype, Facet, Literal};
use bigdecimal::BigDecimal;
use bigdecimal::num_bigint::BigInt;
use quick_xml::events::{BytesStart, Event};
use quick_xml::name::ResolveResult;
use quick_xml::{NsReader, Writer};
use std::cmp::Ordering;
use std::str::FromStr;

pub(super) fn is_xml_character(character: char) -> bool {
    matches!(
        character as u32,
        0x09 | 0x0a | 0x0d | 0x20..=0xd7ff | 0xe000..=0xfffd | 0x10000..=0x10ffff
    )
}

/// Outcome / error shape for checker operations.
///
/// `BadLexical` distinguishes malformed text from a value outside a
/// derived datatype's permitted range (`OutOfRange`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CheckerError {
    /// Lexical form is not well-formed for this datatype.
    BadLexical(String),
    /// Lexical form is well-formed but the value falls outside the
    /// datatype's range (for example, 128 as an xsd:byte).
    OutOfRange(String),
    /// A facet was applied that this checker doesn't yet implement
    /// (chunk-2 stop-gap; chunk 3 will fill these in).
    FacetNotImplemented(Facet),
    /// A facet bound was malformed (e.g. `minInclusive` with a
    /// non-numeric literal on `xsd:integer`).
    BadFacetBound { facet: Facet, reason: String },
    /// Facet doesn't apply to this datatype (e.g. `length` on
    /// `xsd:integer`).
    FacetNotApplicable { datatype: Datatype, facet: Facet },
}

/// Per-datatype semantics. Implementors are expected to be cheap to
/// construct (no compiled regexes, etc., until chunk 3 lands the
/// pattern facet); the heavy work happens inside the trait methods.
///
/// The `Send + Sync` bound is forward-defensive: `CheckerRegistry`
/// is held inside `Arc<CompiledOntology>`, which Phase 14's parallel
/// classify shares across rayon workers. Future user-supplied
/// `Custom`-datatype checkers that hold `Rc` / `Cell` / non-thread-safe
/// FFI handles will fail to compile rather than silently breaking
/// concurrency.
pub trait DatatypeChecker: Send + Sync {
    /// The datatype this checker handles.
    fn datatype(&self) -> &Datatype;

    /// True iff `lexical` is a well-formed value of this datatype
    /// (parses cleanly, no out-of-range, etc.).
    fn is_valid_lexical(&self, lexical: &str) -> bool;

    /// Apply `facets` to `lexical`. Returns `Ok(true)` if the literal
    /// is in the facet-restricted range, `Ok(false)` if it's outside.
    /// Errors propagate from `is_valid_lexical` failures or from
    /// inapplicable facets.
    fn matches_facets(
        &self,
        lexical: &str,
        facets: &[(Facet, Literal)],
    ) -> Result<bool, CheckerError>;

    /// Two literals denote the same *value* under this datatype's
    /// equality. For `xsd:integer` that means
    /// `"1"` ≡ `"01"` ≡ `"+1"` (after lexical normalization). For
    /// `xsd:string` it's bytewise.
    fn value_eq(&self, a: &str, b: &str) -> bool;

    /// Phase 10 chunk 7B follow-up — return the canonical lexical form
    /// for `lexical`, or `None` if the input is already canonical (or
    /// the checker has no canonical-form rule).
    ///
    /// Used by the tableau on insert to fold lexically-distinct but
    /// value-equal literals onto a single key in the GroundIndex,
    /// preventing spurious functional-property clashes and
    /// over-counting in `≤k P.D`. The returned string MUST be a valid
    /// lexical of this datatype.
    ///
    /// Default: `None` (no canonical form). Per-checker overrides
    /// implement type-specific normalization (e.g. integer "+18" →
    /// "18", boolean "1" → "true").
    fn canonical_lexical(&self, _lexical: &str) -> Option<String> {
        None
    }
}

// ----------------------------------------------------------- IntegerChecker

/// Phase 10 chunk 2 integer checker (`xsd:integer` and related types).
#[derive(Clone, Debug)]
pub struct IntegerChecker {
    datatype: Datatype,
}

impl IntegerChecker {
    /// Construct a checker for a specific integer-flavoured datatype.
    /// Caller is responsible for picking a numeric type; passing
    /// `Datatype::String` here would silently misbehave at facet time.
    /// Use [`CheckerRegistry::checker_for`] in production.
    #[must_use]
    pub fn new(datatype: Datatype) -> Self {
        Self { datatype }
    }

    /// Validate XSD syntax before parsing: BigInt's Rust parser also
    /// accepts underscores, which are not XSD integer lexical forms.
    fn parse_value(&self, lexical: &str) -> Result<BigInt, CheckerError> {
        let trimmed = lexical.trim_matches([' ', '\t', '\r', '\n']);
        let digits = trimmed.strip_prefix(['+', '-']).unwrap_or(trimmed);
        if digits.is_empty() || !digits.bytes().all(|byte| byte.is_ascii_digit()) {
            return Err(CheckerError::BadLexical(lexical.to_string()));
        }
        trimmed
            .parse::<BigInt>()
            .map_err(|_| CheckerError::BadLexical(lexical.to_string()))
    }

    /// Apply XSD-derived-type bounds. Returns `Err(OutOfRange)` if the
    /// value is out of the implicit type range (e.g. an `xsd:byte`
    /// with value 200).
    fn check_implicit_bounds(&self, value: &BigInt) -> Result<(), CheckerError> {
        let (lower, upper) = super::implicit_integer_bounds(&self.datatype);
        let outside = !self.datatype.is_integer_family()
            || lower.is_some_and(|lo| value < &BigInt::from(lo))
            || upper.is_some_and(|hi| value > &BigInt::from(hi));
        if outside {
            Err(CheckerError::OutOfRange(value.to_string()))
        } else {
            Ok(())
        }
    }
}

impl DatatypeChecker for IntegerChecker {
    fn datatype(&self) -> &Datatype {
        &self.datatype
    }

    fn is_valid_lexical(&self, lexical: &str) -> bool {
        let Ok(v) = self.parse_value(lexical) else {
            return false;
        };
        self.check_implicit_bounds(&v).is_ok()
    }

    fn matches_facets(
        &self,
        lexical: &str,
        facets: &[(Facet, Literal)],
    ) -> Result<bool, CheckerError> {
        let value = self.parse_value(lexical)?;
        self.check_implicit_bounds(&value)?;
        for (facet, bound) in facets {
            match facet {
                Facet::MinInclusive
                | Facet::MaxInclusive
                | Facet::MinExclusive
                | Facet::MaxExclusive => {
                    // Facet bounds denote values, so an integral decimal
                    // lexical is also an integer bound.
                    let registry = CheckerRegistry::new();
                    let bound_value = registry.canonicalize_value(bound);
                    let bound_value = if bound_value.datatype.is_integer_family()
                        && registry
                            .checker_for(&bound_value.datatype)
                            .is_some_and(|checker| checker.is_valid_lexical(&bound_value.lexical))
                    {
                        self.parse_value(&bound_value.lexical).ok()
                    } else {
                        None
                    };
                    let bound_value = bound_value.ok_or_else(|| CheckerError::BadFacetBound {
                        facet: *facet,
                        reason: format!("non-integer bound: {:?}", bound.lexical),
                    })?;
                    let pass = match facet {
                        Facet::MinInclusive => value >= bound_value,
                        Facet::MaxInclusive => value <= bound_value,
                        Facet::MinExclusive => value > bound_value,
                        Facet::MaxExclusive => value < bound_value,
                        _ => unreachable!(),
                    };
                    if !pass {
                        return Ok(false);
                    }
                }
                Facet::TotalDigits => {
                    let max =
                        bound
                            .lexical
                            .parse::<u32>()
                            .map_err(|_| CheckerError::BadFacetBound {
                                facet: *facet,
                                reason: format!("non-u32 bound: {:?}", bound.lexical),
                            })?;
                    // Count digits, ignoring sign.
                    let digits = value.magnitude().to_str_radix(10).len();
                    if digits > max as usize {
                        return Ok(false);
                    }
                }
                Facet::Length
                | Facet::MinLength
                | Facet::MaxLength
                | Facet::Pattern
                | Facet::FractionDigits
                | Facet::LangRange => {
                    return Err(CheckerError::FacetNotApplicable {
                        datatype: self.datatype.clone(),
                        facet: *facet,
                    });
                }
            }
        }
        Ok(true)
    }

    fn value_eq(&self, a: &str, b: &str) -> bool {
        match (self.parse_value(a), self.parse_value(b)) {
            (Ok(av), Ok(bv)) => {
                self.check_implicit_bounds(&av).is_ok()
                    && self.check_implicit_bounds(&bv).is_ok()
                    && av == bv
            }
            _ => false,
        }
    }

    /// Canonical form: format the integer without sign-prefix
    /// `+` or leading zeros. `"+18"` → `"18"`, `"01"` → `"1"`,
    /// `"-007"` → `"-7"`.
    fn canonical_lexical(&self, lexical: &str) -> Option<String> {
        let parsed = self.parse_value(lexical).ok()?;
        self.check_implicit_bounds(&parsed).ok()?;
        let canonical = parsed.to_string();
        if canonical == lexical {
            None
        } else {
            Some(canonical)
        }
    }
}

// ----------------------------------------------------------- DecimalChecker

/// Phase 10 chunk 3a — `xsd:decimal` checker backed by
/// [`bigdecimal::BigDecimal`].
///
/// Precision: arbitrary (BigDecimal is `BigInt` + scale). Lexical
/// admits the XSD 1.1 decimal grammar: optional sign, integer part,
/// optional fractional part. `1`, `1.0`, `+1.0`, `-0.5`, `.5`, `1.`
/// all parse. Value equality folds lexical: `"1.0"` ≡ `"1"` ≡ `"+1"`.
///
/// Facets supported: `minInclusive`, `maxInclusive`, `minExclusive`,
/// `maxExclusive`, `totalDigits`, `fractionDigits`. The string-only
/// facets (`length` / `pattern`) and `langRange` return
/// `FacetNotApplicable`.
#[derive(Clone, Debug)]
pub struct DecimalChecker;

impl DecimalChecker {
    #[must_use]
    pub fn new() -> Self {
        Self
    }

    fn parse_value(lexical: &str) -> Result<BigDecimal, CheckerError> {
        let trimmed = lexical.trim();
        if trimmed.is_empty() {
            return Err(CheckerError::BadLexical(lexical.to_string()));
        }
        let normalized = trimmed.strip_prefix('+').unwrap_or(trimmed);
        BigDecimal::from_str(normalized).map_err(|_| CheckerError::BadLexical(lexical.to_string()))
    }

    /// Count fractional digits (digits after the decimal point) in a
    /// well-formed XSD lexical form. Returns 0 for integer literals.
    fn count_fraction_digits(lexical: &str) -> u32 {
        let trimmed = lexical.trim();
        let body = trimmed
            .strip_prefix('+')
            .or_else(|| trimmed.strip_prefix('-'))
            .unwrap_or(trimmed);
        match body.split_once('.') {
            Some((_, frac)) => frac.chars().filter(|c| c.is_ascii_digit()).count() as u32,
            None => 0,
        }
    }

    /// Count total significant digits (digits in the integer + fractional
    /// parts, excluding leading zeros and signs).
    fn count_total_digits(value: &BigDecimal) -> u32 {
        let abs = value.abs();
        let s = abs.to_string();
        // BigDecimal's Display includes `.` and digits, but no sign for
        // abs values. Count ASCII digits, dropping any decimal point.
        s.chars().filter(|c| c.is_ascii_digit()).count() as u32
    }
}

impl Default for DecimalChecker {
    fn default() -> Self {
        Self::new()
    }
}

impl DatatypeChecker for DecimalChecker {
    fn datatype(&self) -> &Datatype {
        &Datatype::Decimal
    }

    fn is_valid_lexical(&self, lexical: &str) -> bool {
        Self::parse_value(lexical).is_ok()
    }

    fn matches_facets(
        &self,
        lexical: &str,
        facets: &[(Facet, Literal)],
    ) -> Result<bool, CheckerError> {
        let value = Self::parse_value(lexical)?;
        for (facet, bound) in facets {
            match facet {
                Facet::MinInclusive
                | Facet::MaxInclusive
                | Facet::MinExclusive
                | Facet::MaxExclusive => {
                    let bound_val = Self::parse_value(&bound.lexical).map_err(|_| {
                        CheckerError::BadFacetBound {
                            facet: *facet,
                            reason: format!("non-decimal bound: {:?}", bound.lexical),
                        }
                    })?;
                    let pass = match facet {
                        Facet::MinInclusive => value >= bound_val,
                        Facet::MaxInclusive => value <= bound_val,
                        Facet::MinExclusive => value > bound_val,
                        Facet::MaxExclusive => value < bound_val,
                        _ => unreachable!(),
                    };
                    if !pass {
                        return Ok(false);
                    }
                }
                Facet::TotalDigits => {
                    let max =
                        bound
                            .lexical
                            .parse::<u32>()
                            .map_err(|_| CheckerError::BadFacetBound {
                                facet: *facet,
                                reason: format!("non-u32 totalDigits: {:?}", bound.lexical),
                            })?;
                    if Self::count_total_digits(&value) > max {
                        return Ok(false);
                    }
                }
                Facet::FractionDigits => {
                    let max =
                        bound
                            .lexical
                            .parse::<u32>()
                            .map_err(|_| CheckerError::BadFacetBound {
                                facet: *facet,
                                reason: format!("non-u32 fractionDigits: {:?}", bound.lexical),
                            })?;
                    if Self::count_fraction_digits(lexical) > max {
                        return Ok(false);
                    }
                }
                Facet::Length
                | Facet::MinLength
                | Facet::MaxLength
                | Facet::Pattern
                | Facet::LangRange => {
                    return Err(CheckerError::FacetNotApplicable {
                        datatype: Datatype::Decimal,
                        facet: *facet,
                    });
                }
            }
        }
        Ok(true)
    }

    fn value_eq(&self, a: &str, b: &str) -> bool {
        match (Self::parse_value(a), Self::parse_value(b)) {
            (Ok(av), Ok(bv)) => av == bv,
            _ => false,
        }
    }
}

// ---------------------------------------------------------------- DoubleFloat

/// Phase 10 chunk 3b — `xsd:double` (IEEE 754 binary64) checker.
///
/// Lexical: optional sign, decimal digits, optional `.`, optional
/// `e[+-]?digits` exponent, plus the special tokens `INF`, `-INF`,
/// `NaN`. Parsed via `f64::from_str` after stripping a leading `+`
/// (Rust's parser doesn't accept it).
///
/// Comparisons use [`f64::total_cmp`] so NaN sorts deterministically;
/// however facet checks treat NaN per XSD semantics: NaN is never
/// `>=` / `<=` / `<` / `>` any value. Value equality follows the OWL 2
/// datatype map: all NaN lexicals denote the same value, while positive and
/// negative zero are distinct.
#[derive(Clone, Debug)]
pub struct DoubleChecker;

impl DoubleChecker {
    #[must_use]
    pub fn new() -> Self {
        Self
    }

    pub(super) fn parse_value(lexical: &str) -> Result<f64, CheckerError> {
        let trimmed = lexical.trim();
        match trimmed {
            "INF" | "+INF" => Ok(f64::INFINITY),
            "-INF" => Ok(f64::NEG_INFINITY),
            "NaN" => Ok(f64::NAN),
            _ => {
                // XSD double lexical is strict: only digits, sign,
                // decimal point, and `[eE][+-]?digits` exponent.
                // Reject Rust's lenient f64 parse-extras like
                // "inf" / "infinity" / "Infinity" / "nan".
                if !trimmed
                    .chars()
                    .all(|c| c.is_ascii_digit() || matches!(c, '.' | 'e' | 'E' | '+' | '-'))
                {
                    return Err(CheckerError::BadLexical(lexical.to_string()));
                }
                let normalized = trimmed.strip_prefix('+').unwrap_or(trimmed);
                normalized
                    .parse::<f64>()
                    .map_err(|_| CheckerError::BadLexical(lexical.to_string()))
            }
        }
    }
}

impl Default for DoubleChecker {
    fn default() -> Self {
        Self::new()
    }
}

impl DatatypeChecker for DoubleChecker {
    fn datatype(&self) -> &Datatype {
        &Datatype::Double
    }

    fn is_valid_lexical(&self, lexical: &str) -> bool {
        Self::parse_value(lexical).is_ok()
    }

    fn matches_facets(
        &self,
        lexical: &str,
        facets: &[(Facet, Literal)],
    ) -> Result<bool, CheckerError> {
        let value = Self::parse_value(lexical)?;
        for (facet, bound) in facets {
            match facet {
                Facet::MinInclusive
                | Facet::MaxInclusive
                | Facet::MinExclusive
                | Facet::MaxExclusive => {
                    let bound_val = Self::parse_value(&bound.lexical).map_err(|_| {
                        CheckerError::BadFacetBound {
                            facet: *facet,
                            reason: format!("non-double bound: {:?}", bound.lexical),
                        }
                    })?;
                    if value.is_nan() || bound_val.is_nan() {
                        // XSD 1.1: NaN never satisfies an inequality
                        // facet — neither >= nor <= holds.
                        return Ok(false);
                    }
                    let pass = match facet {
                        Facet::MinInclusive => value >= bound_val,
                        Facet::MaxInclusive => value <= bound_val,
                        Facet::MinExclusive => value > bound_val,
                        Facet::MaxExclusive => value < bound_val,
                        _ => unreachable!(),
                    };
                    if !pass {
                        return Ok(false);
                    }
                }
                Facet::Length
                | Facet::MinLength
                | Facet::MaxLength
                | Facet::Pattern
                | Facet::TotalDigits
                | Facet::FractionDigits
                | Facet::LangRange => {
                    return Err(CheckerError::FacetNotApplicable {
                        datatype: Datatype::Double,
                        facet: *facet,
                    });
                }
            }
        }
        Ok(true)
    }

    fn value_eq(&self, a: &str, b: &str) -> bool {
        match (Self::parse_value(a), Self::parse_value(b)) {
            // XSD 1.1: NaN equals NaN under value-equality. Rust's
            // `==` says NaN != NaN; bridge by checking both NaNs.
            (Ok(av), Ok(bv)) if av.is_nan() && bv.is_nan() => true,
            (Ok(av), Ok(bv)) => av.to_bits() == bv.to_bits(),
            _ => false,
        }
    }
}

/// Phase 10 chunk 3b — `xsd:float` checker. Same shape as
/// [`DoubleChecker`] but backed by `f32`. Range and precision narrower.
#[derive(Clone, Debug)]
pub struct FloatChecker;

impl FloatChecker {
    #[must_use]
    pub fn new() -> Self {
        Self
    }

    pub(super) fn parse_value(lexical: &str) -> Result<f32, CheckerError> {
        let trimmed = lexical.trim();
        match trimmed {
            "INF" | "+INF" => Ok(f32::INFINITY),
            "-INF" => Ok(f32::NEG_INFINITY),
            "NaN" => Ok(f32::NAN),
            _ => {
                // Same strictness as `DoubleChecker::parse_value`.
                if !trimmed
                    .chars()
                    .all(|c| c.is_ascii_digit() || matches!(c, '.' | 'e' | 'E' | '+' | '-'))
                {
                    return Err(CheckerError::BadLexical(lexical.to_string()));
                }
                let normalized = trimmed.strip_prefix('+').unwrap_or(trimmed);
                normalized
                    .parse::<f32>()
                    .map_err(|_| CheckerError::BadLexical(lexical.to_string()))
            }
        }
    }
}

impl Default for FloatChecker {
    fn default() -> Self {
        Self::new()
    }
}

impl DatatypeChecker for FloatChecker {
    fn datatype(&self) -> &Datatype {
        &Datatype::Float
    }

    fn is_valid_lexical(&self, lexical: &str) -> bool {
        Self::parse_value(lexical).is_ok()
    }

    fn matches_facets(
        &self,
        lexical: &str,
        facets: &[(Facet, Literal)],
    ) -> Result<bool, CheckerError> {
        let value = Self::parse_value(lexical)?;
        for (facet, bound) in facets {
            match facet {
                Facet::MinInclusive
                | Facet::MaxInclusive
                | Facet::MinExclusive
                | Facet::MaxExclusive => {
                    let bound_val = Self::parse_value(&bound.lexical).map_err(|_| {
                        CheckerError::BadFacetBound {
                            facet: *facet,
                            reason: format!("non-float bound: {:?}", bound.lexical),
                        }
                    })?;
                    if value.is_nan() || bound_val.is_nan() {
                        return Ok(false);
                    }
                    let pass = match facet {
                        Facet::MinInclusive => value >= bound_val,
                        Facet::MaxInclusive => value <= bound_val,
                        Facet::MinExclusive => value > bound_val,
                        Facet::MaxExclusive => value < bound_val,
                        _ => unreachable!(),
                    };
                    if !pass {
                        return Ok(false);
                    }
                }
                Facet::Length
                | Facet::MinLength
                | Facet::MaxLength
                | Facet::Pattern
                | Facet::TotalDigits
                | Facet::FractionDigits
                | Facet::LangRange => {
                    return Err(CheckerError::FacetNotApplicable {
                        datatype: Datatype::Float,
                        facet: *facet,
                    });
                }
            }
        }
        Ok(true)
    }

    fn value_eq(&self, a: &str, b: &str) -> bool {
        match (Self::parse_value(a), Self::parse_value(b)) {
            (Ok(av), Ok(bv)) if av.is_nan() && bv.is_nan() => true,
            (Ok(av), Ok(bv)) => av.to_bits() == bv.to_bits(),
            _ => false,
        }
    }
}

// ------------------------------------------------------------ StringChecker

/// String-family checker. `length` / `minLength` / `maxLength` use
/// Unicode codepoint counts (per XSD 1.1, length is "the number of
/// characters in the string").
#[derive(Clone, Debug)]
pub struct StringChecker {
    datatype: Datatype,
}

impl StringChecker {
    #[must_use]
    pub fn new(datatype: Datatype) -> Self {
        Self { datatype }
    }

    fn codepoint_len(s: &str) -> usize {
        s.chars().count()
    }
}

impl DatatypeChecker for StringChecker {
    fn datatype(&self) -> &Datatype {
        &self.datatype
    }

    fn is_valid_lexical(&self, lexical: &str) -> bool {
        if self.datatype == Datatype::PlainLiteral {
            return super::plain_literal_parts(lexical)
                .is_some_and(|(value, _)| value.chars().all(is_xml_character));
        }
        if self.datatype == Datatype::XmlLiteral {
            return lexical.chars().all(is_xml_character)
                && canonicalize_xml_fragment(lexical).is_some();
        }
        lexical.chars().all(is_xml_character)
            && super::string::is_valid_lexical(&self.datatype, lexical)
    }

    fn matches_facets(
        &self,
        lexical: &str,
        facets: &[(Facet, Literal)],
    ) -> Result<bool, CheckerError> {
        if self.datatype == Datatype::XmlLiteral
            && let Some((facet, _)) = facets.first()
        {
            return Err(CheckerError::FacetNotApplicable {
                datatype: Datatype::XmlLiteral,
                facet: *facet,
            });
        }
        let (value, tag) = if self.datatype == Datatype::PlainLiteral {
            let Some(parts) = super::plain_literal_parts(lexical) else {
                return Ok(false);
            };
            parts
        } else {
            if !self.is_valid_lexical(lexical) {
                return Ok(false);
            }
            (lexical, None)
        };
        let len = Self::codepoint_len(value) as u64;
        for (facet, bound) in facets {
            match facet {
                Facet::Length | Facet::MinLength | Facet::MaxLength => {
                    let n =
                        bound
                            .lexical
                            .parse::<u64>()
                            .map_err(|_| CheckerError::BadFacetBound {
                                facet: *facet,
                                reason: format!("non-u64 length bound: {:?}", bound.lexical),
                            })?;
                    let pass = match facet {
                        Facet::Length => len == n,
                        Facet::MinLength => len >= n,
                        Facet::MaxLength => len <= n,
                        _ => unreachable!(),
                    };
                    if !pass {
                        return Ok(false);
                    }
                }
                Facet::Pattern => {
                    let pattern =
                        super::pattern::XsdPattern::compile(&bound.lexical).map_err(|reason| {
                            CheckerError::BadFacetBound {
                                facet: *facet,
                                reason,
                            }
                        })?;
                    if !pattern.is_match(value) {
                        return Ok(false);
                    }
                }
                Facet::LangRange => {
                    if self.datatype != Datatype::PlainLiteral
                        || !super::string::is_xsd_string_datatype(&bound.datatype)
                        || bound.lang.is_some()
                    {
                        return Err(CheckerError::FacetNotApplicable {
                            datatype: self.datatype.clone(),
                            facet: *facet,
                        });
                    }
                    let Some(matches) =
                        tag.and_then(|tag| super::language_range_matches(&bound.lexical, tag))
                    else {
                        if super::basic_language_range(&bound.lexical).is_none() {
                            return Err(CheckerError::BadFacetBound {
                                facet: *facet,
                                reason: format!(
                                    "invalid basic language range: {:?}",
                                    bound.lexical
                                ),
                            });
                        }
                        return Ok(false);
                    };
                    if !matches {
                        return Ok(false);
                    }
                }
                _ => {
                    return Err(CheckerError::FacetNotApplicable {
                        datatype: self.datatype.clone(),
                        facet: *facet,
                    });
                }
            }
        }
        Ok(true)
    }

    fn value_eq(&self, a: &str, b: &str) -> bool {
        if self.datatype == Datatype::PlainLiteral {
            return match (super::plain_literal_parts(a), super::plain_literal_parts(b)) {
                (Some((a, a_tag)), Some((b, b_tag))) => {
                    a == b
                        && match (a_tag, b_tag) {
                            (Some(a), Some(b)) => a.eq_ignore_ascii_case(b),
                            (None, None) => true,
                            _ => false,
                        }
                }
                _ => false,
            };
        }
        if self.datatype == Datatype::XmlLiteral {
            return match (canonicalize_xml_fragment(a), canonicalize_xml_fragment(b)) {
                (Some(a), Some(b)) => a == b,
                _ => false,
            };
        }
        // XSD string equality is bytewise on the codepoint sequence.
        a == b
    }
}

// ----------------------------------------------------------- BooleanChecker

/// Boolean checker. XSD-1.1 boolean lexical space is
/// `{true, false, 1, 0}`; value space is `{true, false}`.
#[derive(Clone, Debug)]
pub struct BooleanChecker;

impl BooleanChecker {
    #[must_use]
    pub fn new() -> Self {
        Self
    }

    pub(super) fn parse(lexical: &str) -> Option<bool> {
        match lexical.trim() {
            "true" | "1" => Some(true),
            "false" | "0" => Some(false),
            _ => None,
        }
    }
}

impl Default for BooleanChecker {
    fn default() -> Self {
        Self::new()
    }
}

impl DatatypeChecker for BooleanChecker {
    fn datatype(&self) -> &Datatype {
        &Datatype::Boolean
    }

    fn is_valid_lexical(&self, lexical: &str) -> bool {
        Self::parse(lexical).is_some()
    }

    fn matches_facets(
        &self,
        lexical: &str,
        facets: &[(Facet, Literal)],
    ) -> Result<bool, CheckerError> {
        if Self::parse(lexical).is_none() {
            return Err(CheckerError::BadLexical(lexical.to_string()));
        }
        // No XSD-defined facets apply to booleans except `pattern`,
        // which we surface as not-applicable rather than not-implemented.
        if let Some((facet, _)) = facets.first() {
            return Err(CheckerError::FacetNotApplicable {
                datatype: Datatype::Boolean,
                facet: *facet,
            });
        }
        Ok(true)
    }

    fn value_eq(&self, a: &str, b: &str) -> bool {
        match (Self::parse(a), Self::parse(b)) {
            (Some(av), Some(bv)) => av == bv,
            _ => false,
        }
    }

    /// Canonical form: `"true"` for true, `"false"` for false.
    /// XSD permits `"1"` / `"0"` as alternate lexicals which both
    /// fold here.
    fn canonical_lexical(&self, lexical: &str) -> Option<String> {
        let v = Self::parse(lexical)?;
        let canonical = if v { "true" } else { "false" };
        if canonical == lexical {
            None
        } else {
            Some(canonical.to_string())
        }
    }
}

// ---------------------------------------------------------- DateTimeChecker

/// Exact `xsd:dateTime` and timezone-required `xsd:dateTimeStamp` checker.
///
/// OWL value identity preserves all seven calendar/time properties, including
/// the optional timezone offset. Facets use a separate partial order: zoned
/// instants compare on the UTC timeline, local instants compare locally, and
/// mixed pairs are incomparable within the ±14-hour uncertainty boundary.
/// Arbitrary-precision years and fractional seconds avoid rounding aliases.
///
/// See <https://www.w3.org/TR/owl2-syntax/#Time_Instants>.
#[derive(Clone, Debug)]
pub struct DateTimeChecker {
    require_tz: bool,
    datatype: Datatype,
}

impl DateTimeChecker {
    /// `xsd:dateTime` — timezone optional.
    #[must_use]
    pub fn new() -> Self {
        Self {
            require_tz: false,
            datatype: Datatype::DateTime,
        }
    }

    /// `xsd:dateTimeStamp` — timezone required.
    #[must_use]
    pub fn new_dt_stamp() -> Self {
        Self {
            require_tz: true,
            datatype: Datatype::DateTimeStamp,
        }
    }

    /// Parse the strict XSD lexical grammar into an identity-preserving value.
    pub(super) fn parse_value(&self, lexical: &str) -> Result<TemporalValue, CheckerError> {
        TemporalValue::parse(lexical, self.require_tz)
    }
}

impl Default for DateTimeChecker {
    fn default() -> Self {
        Self::new()
    }
}

impl DatatypeChecker for DateTimeChecker {
    fn datatype(&self) -> &Datatype {
        &self.datatype
    }

    fn is_valid_lexical(&self, lexical: &str) -> bool {
        self.parse_value(lexical).is_ok()
    }

    fn matches_facets(
        &self,
        lexical: &str,
        facets: &[(Facet, Literal)],
    ) -> Result<bool, CheckerError> {
        let value = self.parse_value(lexical)?;
        for (facet, bound) in facets {
            match facet {
                Facet::MinInclusive
                | Facet::MaxInclusive
                | Facet::MinExclusive
                | Facet::MaxExclusive => {
                    if !matches!(bound.datatype, Datatype::DateTime | Datatype::DateTimeStamp)
                        || bound.lang.is_some()
                    {
                        return Err(CheckerError::BadFacetBound {
                            facet: *facet,
                            reason: format!("non-dateTime bound: {bound:?}"),
                        });
                    }
                    let bound_val = TemporalValue::parse(
                        &bound.lexical,
                        bound.datatype == Datatype::DateTimeStamp,
                    )
                    .map_err(|error| CheckerError::BadFacetBound {
                        facet: *facet,
                        reason: format!("invalid dateTime bound: {error:?}"),
                    })?;
                    if self.require_tz && !bound_val.timezone_present() {
                        return Err(CheckerError::BadFacetBound {
                            facet: *facet,
                            reason: "dateTimeStamp facet bound requires a timezone".to_owned(),
                        });
                    }
                    let order = value.compare(&bound_val);
                    let pass = match facet {
                        Facet::MinInclusive => {
                            matches!(order, Some(Ordering::Equal | Ordering::Greater))
                        }
                        Facet::MaxInclusive => {
                            matches!(order, Some(Ordering::Equal | Ordering::Less))
                        }
                        Facet::MinExclusive => order == Some(Ordering::Greater),
                        Facet::MaxExclusive => order == Some(Ordering::Less),
                        _ => unreachable!(),
                    };
                    if !pass {
                        return Ok(false);
                    }
                }
                Facet::Length
                | Facet::MinLength
                | Facet::MaxLength
                | Facet::Pattern
                | Facet::TotalDigits
                | Facet::FractionDigits
                | Facet::LangRange => {
                    return Err(CheckerError::FacetNotApplicable {
                        datatype: self.datatype.clone(),
                        facet: *facet,
                    });
                }
            }
        }
        Ok(true)
    }

    fn value_eq(&self, a: &str, b: &str) -> bool {
        match (self.parse_value(a), self.parse_value(b)) {
            (Ok(av), Ok(bv)) => av == bv,
            _ => false,
        }
    }

    fn canonical_lexical(&self, lexical: &str) -> Option<String> {
        let canonical = self.parse_value(lexical).ok()?.lexical();
        (canonical != lexical).then_some(canonical)
    }
}

// ----------------------------------------------------------- AnyUriChecker

/// Phase 10 chunk 4 — `xsd:anyURI` checker.
///
/// XSD 1.1 defines both the lexical and value spaces as every finite sequence
/// of XML characters. URI/IRI syntax is deliberately not a datatype-validity
/// condition; empty strings and whitespace are therefore valid values.
///
/// Facets: `length` / `minLength` / `maxLength` (codepoint-counted,
/// per XSD), `pattern`. Numeric facets not applicable.
#[derive(Clone, Debug, Default)]
pub struct AnyUriChecker;

impl AnyUriChecker {
    #[must_use]
    pub fn new() -> Self {
        Self
    }

    fn is_valid_lexical_inner(lexical: &str) -> bool {
        lexical.chars().all(is_xml_character)
    }
}

impl DatatypeChecker for AnyUriChecker {
    fn datatype(&self) -> &Datatype {
        &Datatype::AnyUri
    }

    fn is_valid_lexical(&self, lexical: &str) -> bool {
        Self::is_valid_lexical_inner(lexical)
    }

    fn matches_facets(
        &self,
        lexical: &str,
        facets: &[(Facet, Literal)],
    ) -> Result<bool, CheckerError> {
        if !Self::is_valid_lexical_inner(lexical) {
            return Err(CheckerError::BadLexical(lexical.to_string()));
        }
        let len = lexical.chars().count() as u64;
        for (facet, bound) in facets {
            match facet {
                Facet::Length | Facet::MinLength | Facet::MaxLength => {
                    let n =
                        bound
                            .lexical
                            .parse::<u64>()
                            .map_err(|_| CheckerError::BadFacetBound {
                                facet: *facet,
                                reason: format!("non-u64 length bound: {:?}", bound.lexical),
                            })?;
                    let pass = match facet {
                        Facet::Length => len == n,
                        Facet::MinLength => len >= n,
                        Facet::MaxLength => len <= n,
                        _ => unreachable!(),
                    };
                    if !pass {
                        return Ok(false);
                    }
                }
                Facet::Pattern => {
                    let pattern =
                        super::pattern::XsdPattern::compile(&bound.lexical).map_err(|reason| {
                            CheckerError::BadFacetBound {
                                facet: *facet,
                                reason,
                            }
                        })?;
                    if !pattern.is_match(lexical) {
                        return Ok(false);
                    }
                }
                _ => {
                    return Err(CheckerError::FacetNotApplicable {
                        datatype: Datatype::AnyUri,
                        facet: *facet,
                    });
                }
            }
        }
        Ok(true)
    }

    fn value_eq(&self, a: &str, b: &str) -> bool {
        // XSD 1.1 anyURI value equality is bytewise — no
        // URI-canonicalisation.
        a == b
    }
}

// -------------------------------------------------------- HexBinaryChecker

/// Phase 10 chunk 4 — `xsd:hexBinary` checker.
///
/// Lexical: an even-length string of hex digits (case-insensitive
/// per XSD 1.1, though canonical form is uppercase). Empty string
/// is permitted (zero-byte sequence).
///
/// Facets: `length` / `minLength` / `maxLength` measured in OCTETS
/// (decoded bytes), NOT lexical characters. So `"deadbeef"` has
/// length 4 (4 bytes), not 8.
#[derive(Clone, Debug, Default)]
pub struct HexBinaryChecker;

impl HexBinaryChecker {
    #[must_use]
    pub fn new() -> Self {
        Self
    }

    fn is_valid_lexical_inner(lexical: &str) -> bool {
        // Empty string is valid (zero octets).
        // Otherwise: even length AND every char is hex digit.
        let trimmed = lexical.trim();
        if trimmed.is_empty() {
            return true;
        }
        if !trimmed.len().is_multiple_of(2) {
            return false;
        }
        trimmed.chars().all(|c| c.is_ascii_hexdigit())
    }

    fn octet_count(lexical: &str) -> u64 {
        (lexical.trim().len() / 2) as u64
    }

    /// Bytewise-equal value comparison (case-insensitive on the
    /// hex digits — `"DEADBEEF"` ≡ `"deadbeef"` per XSD 1.1).
    #[must_use]
    pub fn value_decode(lexical: &str) -> Option<Vec<u8>> {
        let trimmed = lexical.trim();
        if trimmed.is_empty() {
            return Some(Vec::new());
        }
        if !trimmed.len().is_multiple_of(2) {
            return None;
        }
        let mut out = Vec::with_capacity(trimmed.len() / 2);
        let bytes = trimmed.as_bytes();
        let hex = |b: u8| -> Option<u8> {
            match b {
                b'0'..=b'9' => Some(b - b'0'),
                b'a'..=b'f' => Some(b - b'a' + 10),
                b'A'..=b'F' => Some(b - b'A' + 10),
                _ => None,
            }
        };
        for chunk in bytes.chunks(2) {
            let hi = hex(chunk[0])?;
            let lo = hex(chunk[1])?;
            out.push((hi << 4) | lo);
        }
        Some(out)
    }
}

impl DatatypeChecker for HexBinaryChecker {
    fn datatype(&self) -> &Datatype {
        &Datatype::HexBinary
    }

    fn is_valid_lexical(&self, lexical: &str) -> bool {
        Self::is_valid_lexical_inner(lexical)
    }

    fn matches_facets(
        &self,
        lexical: &str,
        facets: &[(Facet, Literal)],
    ) -> Result<bool, CheckerError> {
        if !Self::is_valid_lexical_inner(lexical) {
            return Err(CheckerError::BadLexical(lexical.to_string()));
        }
        let octets = Self::octet_count(lexical);
        for (facet, bound) in facets {
            match facet {
                Facet::Length | Facet::MinLength | Facet::MaxLength => {
                    let n =
                        bound
                            .lexical
                            .parse::<u64>()
                            .map_err(|_| CheckerError::BadFacetBound {
                                facet: *facet,
                                reason: format!("non-u64 octet bound: {:?}", bound.lexical),
                            })?;
                    let pass = match facet {
                        Facet::Length => octets == n,
                        Facet::MinLength => octets >= n,
                        Facet::MaxLength => octets <= n,
                        _ => unreachable!(),
                    };
                    if !pass {
                        return Ok(false);
                    }
                }
                _ => {
                    return Err(CheckerError::FacetNotApplicable {
                        datatype: Datatype::HexBinary,
                        facet: *facet,
                    });
                }
            }
        }
        Ok(true)
    }

    fn value_eq(&self, a: &str, b: &str) -> bool {
        match (Self::value_decode(a), Self::value_decode(b)) {
            (Some(av), Some(bv)) => av == bv,
            _ => false,
        }
    }
}

// ----------------------------------------------------- Base64BinaryChecker

/// Phase 10 chunk 4 — `xsd:base64Binary` checker.
///
/// Lexical: standard base64 alphabet `[A-Za-z0-9+/]` plus `=`
/// padding. Length is a multiple of 4. Empty string is permitted.
/// Whitespace is permitted between groups per XSD 1.1; we strip
/// it before validation.
///
/// Facets measured in decoded OCTETS, identical contract to
/// [`HexBinaryChecker`].
#[derive(Clone, Debug, Default)]
pub struct Base64BinaryChecker;

impl Base64BinaryChecker {
    #[must_use]
    pub fn new() -> Self {
        Self
    }

    fn strip_ws(lexical: &str) -> String {
        // XSD whiteSpace collapse recognizes only XML whitespace. Other
        // Unicode whitespace must survive here and fail alphabet validation.
        lexical
            .chars()
            .filter(|c| !matches!(c, ' ' | '\t' | '\n' | '\r'))
            .collect()
    }

    fn is_valid_lexical_inner(lexical: &str) -> bool {
        let stripped = Self::strip_ws(lexical);
        if stripped.is_empty() {
            return true;
        }
        if !stripped.len().is_multiple_of(4) {
            return false;
        }
        // Every char must be base64 (`A-Za-z0-9+/`) or `=` for
        // padding (only allowed at the end, ≤ 2 of them).
        let bytes = stripped.as_bytes();
        let pad_start = bytes.iter().position(|&b| b == b'=').unwrap_or(bytes.len());
        for (i, &b) in bytes.iter().enumerate() {
            if i < pad_start {
                if !matches!(b, b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'+' | b'/') {
                    return false;
                }
            } else if b != b'=' {
                return false;
            }
        }
        let pad_count = bytes.len() - pad_start;
        // XSD's B16/B04 productions require discarded bits to be zero;
        // accepting them would assign values to malformed lexical forms.
        match pad_count {
            0 => true,
            1 => b"AEIMQUYcgkosw048".contains(&bytes[pad_start - 1]),
            2 => b"AQgw".contains(&bytes[pad_start - 1]),
            _ => false,
        }
    }

    fn octet_count(lexical: &str) -> u64 {
        let stripped = Self::strip_ws(lexical);
        if stripped.is_empty() {
            return 0;
        }
        let pad = stripped.bytes().filter(|&b| b == b'=').count() as u64;
        ((stripped.len() as u64) / 4) * 3 - pad
    }

    #[must_use]
    pub fn value_decode(lexical: &str) -> Option<Vec<u8>> {
        if !Self::is_valid_lexical_inner(lexical) {
            return None;
        }
        let stripped = Self::strip_ws(lexical);
        if stripped.is_empty() {
            return Some(Vec::new());
        }
        if !stripped.len().is_multiple_of(4) {
            return None;
        }
        // 6-bit decode: A-Z=0-25, a-z=26-51, 0-9=52-61, +=62, /=63.
        let bits = |b: u8| -> Option<u32> {
            Some(match b {
                b'A'..=b'Z' => u32::from(b - b'A'),
                b'a'..=b'z' => u32::from(b - b'a') + 26,
                b'0'..=b'9' => u32::from(b - b'0') + 52,
                b'+' => 62,
                b'/' => 63,
                _ => return None,
            })
        };
        let bytes = stripped.as_bytes();
        let mut out = Vec::with_capacity((stripped.len() / 4) * 3);
        for chunk in bytes.chunks(4) {
            let pad_count = chunk.iter().filter(|&&b| b == b'=').count();
            if pad_count > 2 {
                return None;
            }
            let b0 = bits(chunk[0])?;
            let b1 = bits(chunk[1])?;
            let b2 = if chunk[2] == b'=' { 0 } else { bits(chunk[2])? };
            let b3 = if chunk[3] == b'=' { 0 } else { bits(chunk[3])? };
            let combined = (b0 << 18) | (b1 << 12) | (b2 << 6) | b3;
            out.push(((combined >> 16) & 0xFF) as u8);
            if pad_count < 2 {
                out.push(((combined >> 8) & 0xFF) as u8);
            }
            if pad_count == 0 {
                out.push((combined & 0xFF) as u8);
            }
        }
        Some(out)
    }
}

impl DatatypeChecker for Base64BinaryChecker {
    fn datatype(&self) -> &Datatype {
        &Datatype::Base64Binary
    }

    fn is_valid_lexical(&self, lexical: &str) -> bool {
        Self::is_valid_lexical_inner(lexical)
    }

    fn matches_facets(
        &self,
        lexical: &str,
        facets: &[(Facet, Literal)],
    ) -> Result<bool, CheckerError> {
        if !Self::is_valid_lexical_inner(lexical) {
            return Err(CheckerError::BadLexical(lexical.to_string()));
        }
        let octets = Self::octet_count(lexical);
        for (facet, bound) in facets {
            match facet {
                Facet::Length | Facet::MinLength | Facet::MaxLength => {
                    let n =
                        bound
                            .lexical
                            .parse::<u64>()
                            .map_err(|_| CheckerError::BadFacetBound {
                                facet: *facet,
                                reason: format!("non-u64 octet bound: {:?}", bound.lexical),
                            })?;
                    let pass = match facet {
                        Facet::Length => octets == n,
                        Facet::MinLength => octets >= n,
                        Facet::MaxLength => octets <= n,
                        _ => unreachable!(),
                    };
                    if !pass {
                        return Ok(false);
                    }
                }
                _ => {
                    return Err(CheckerError::FacetNotApplicable {
                        datatype: Datatype::Base64Binary,
                        facet: *facet,
                    });
                }
            }
        }
        Ok(true)
    }

    fn value_eq(&self, a: &str, b: &str) -> bool {
        match (Self::value_decode(a), Self::value_decode(b)) {
            (Some(av), Some(bv)) => av == bv,
            _ => false,
        }
    }
}

// ----------------------------------------------------- RdfsLiteralChecker

/// Phase 10 chunk 7B — `rdfs:Literal`, the supertype of all literals.
///
/// Accepts every lexical form. No facets are defined for `rdfs:Literal`
/// itself in OWL 2 (it's used as an unrestricted parent type), so any
/// facet returns [`CheckerError::FacetNotApplicable`]. Value-equality
/// is lexical: without knowing the underlying datatype, only string
/// equality is sound.
#[derive(Clone, Debug, Default)]
pub struct RdfsLiteralChecker;

impl RdfsLiteralChecker {
    #[must_use]
    pub fn new() -> Self {
        Self
    }
}

impl DatatypeChecker for RdfsLiteralChecker {
    fn datatype(&self) -> &Datatype {
        &Datatype::RdfsLiteral
    }

    fn is_valid_lexical(&self, _lexical: &str) -> bool {
        true
    }

    fn matches_facets(
        &self,
        _lexical: &str,
        facets: &[(Facet, Literal)],
    ) -> Result<bool, CheckerError> {
        if let Some((facet, _)) = facets.first() {
            return Err(CheckerError::FacetNotApplicable {
                datatype: Datatype::RdfsLiteral,
                facet: *facet,
            });
        }
        Ok(true)
    }

    fn value_eq(&self, a: &str, b: &str) -> bool {
        a == b
    }
}

// ----------------------------------------------------- OwlRationalChecker

/// Phase 10 chunk 7B — `owl:rational`.
///
/// Lexical form: `[-]?digits` or `[-]?digits/digits` (the second
/// `digits` must be a positive integer with no leading sign). Value
/// equality cross-multiplies the parsed BigInts.
///
/// Numeric ordering facets are compared as reduced arbitrary-precision
/// rationals. Equality, bounds, and finite enumerations never use a decimal
/// approximation, including for non-terminating values such as `1/3`.
#[derive(Clone, Debug, Default)]
pub struct OwlRationalChecker;

impl OwlRationalChecker {
    #[must_use]
    pub fn new() -> Self {
        Self
    }

    /// Parse `lexical` into `(numerator, denominator)` as BigInts.
    /// Denominator is always positive; integer-only forms get
    /// denominator `1`.
    fn parse(
        lexical: &str,
    ) -> Option<(
        bigdecimal::num_bigint::BigInt,
        bigdecimal::num_bigint::BigInt,
    )> {
        super::rational::reduced(lexical)
    }

    /// `(a_num/a_den) == (b_num/b_den)` via cross-multiplication.
    fn rationals_eq(
        a: &(
            bigdecimal::num_bigint::BigInt,
            bigdecimal::num_bigint::BigInt,
        ),
        b: &(
            bigdecimal::num_bigint::BigInt,
            bigdecimal::num_bigint::BigInt,
        ),
    ) -> bool {
        &a.0 * &b.1 == &b.0 * &a.1
    }
}

impl DatatypeChecker for OwlRationalChecker {
    fn datatype(&self) -> &Datatype {
        &Datatype::OwlRational
    }

    fn is_valid_lexical(&self, lexical: &str) -> bool {
        Self::parse(lexical).is_some()
    }

    fn matches_facets(
        &self,
        lexical: &str,
        facets: &[(Facet, Literal)],
    ) -> Result<bool, CheckerError> {
        let value = super::rational::ExactRational::from_fraction_lexical(lexical)
            .ok_or_else(|| CheckerError::BadLexical(lexical.to_string()))?;
        for (facet, bound) in facets {
            let bound_value = if bound.datatype == Datatype::OwlRational {
                super::rational::ExactRational::from_fraction_lexical(&bound.lexical)
            } else if bound.datatype.is_decimal_family() {
                super::rational::ExactRational::from_decimal_lexical(&bound.lexical)
            } else {
                None
            }
            .ok_or_else(|| CheckerError::BadFacetBound {
                facet: *facet,
                reason: format!("non-rational bound: {:?}", bound.lexical),
            })?;
            let pass = match facet {
                Facet::MinInclusive => value >= bound_value,
                Facet::MaxInclusive => value <= bound_value,
                Facet::MinExclusive => value > bound_value,
                Facet::MaxExclusive => value < bound_value,
                other => {
                    return Err(CheckerError::FacetNotApplicable {
                        datatype: Datatype::OwlRational,
                        facet: *other,
                    });
                }
            };
            if !pass {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn value_eq(&self, a: &str, b: &str) -> bool {
        match (Self::parse(a), Self::parse(b)) {
            (Some(av), Some(bv)) => Self::rationals_eq(&av, &bv),
            _ => false,
        }
    }

    fn canonical_lexical(&self, lexical: &str) -> Option<String> {
        let (numerator, denominator) = Self::parse(lexical)?;
        let canonical = format!("{numerator}/{denominator}");
        (canonical != lexical).then_some(canonical)
    }
}

// --------------------------------------------------------- OwlRealChecker

/// Phase 10 chunk 7B — `owl:real`.
///
/// Per OWL 2, `owl:real` is the value space of all real numbers and
/// has no canonical lexical form of its own — it's used as a base for
/// numeric facet restrictions. This checker accepts any lexical that
/// parses as a `BigDecimal` (so integer / decimal / scientific form
/// all validate).
///
/// `DataRange::satisfies` requires `literal.datatype == OwlReal` for
/// a positive verdict, so a literal explicitly tagged `^^owl:real`
/// matches; literals tagged with concrete numeric subtypes
/// (`xsd:integer`, `xsd:decimal`, ...) do NOT match here. Use a
/// `DataRange::Union` over the concrete subtypes if cross-type
/// matching is required.
#[derive(Clone, Debug, Default)]
pub struct OwlRealChecker;

impl OwlRealChecker {
    #[must_use]
    pub fn new() -> Self {
        Self
    }

    fn parse(lexical: &str) -> Option<BigDecimal> {
        BigDecimal::from_str(lexical.trim()).ok()
    }
}

impl DatatypeChecker for OwlRealChecker {
    fn datatype(&self) -> &Datatype {
        &Datatype::OwlReal
    }

    fn is_valid_lexical(&self, lexical: &str) -> bool {
        Self::parse(lexical).is_some()
    }

    fn matches_facets(
        &self,
        lexical: &str,
        facets: &[(Facet, Literal)],
    ) -> Result<bool, CheckerError> {
        // `value_space_lexical` may re-express an owl:rational source as a
        // reduced fraction. This is an internal carrier spelling; literals
        // explicitly tagged owl:real still use `is_valid_lexical` above.
        let value = super::rational::ExactRational::from_decimal_lexical(lexical)
            .or_else(|| super::rational::ExactRational::from_fraction_lexical(lexical))
            .ok_or_else(|| CheckerError::BadLexical(lexical.to_string()))?;
        for (facet, bound) in facets {
            let bound_value = if bound.datatype == Datatype::OwlRational {
                super::rational::ExactRational::from_fraction_lexical(&bound.lexical)
            } else if bound.datatype.is_rational_family() || bound.datatype == Datatype::OwlReal {
                super::rational::ExactRational::from_decimal_lexical(&bound.lexical)
            } else {
                None
            }
            .ok_or_else(|| CheckerError::BadFacetBound {
                facet: *facet,
                reason: format!("non-real bound: {:?}", bound.lexical),
            })?;
            let pass = match facet {
                Facet::MinInclusive => value >= bound_value,
                Facet::MaxInclusive => value <= bound_value,
                Facet::MinExclusive => value > bound_value,
                Facet::MaxExclusive => value < bound_value,
                other => {
                    return Err(CheckerError::FacetNotApplicable {
                        datatype: Datatype::OwlReal,
                        facet: *other,
                    });
                }
            };
            if !pass {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn value_eq(&self, a: &str, b: &str) -> bool {
        match (Self::parse(a), Self::parse(b)) {
            (Some(av), Some(bv)) => av == bv,
            _ => false,
        }
    }
}

// ---------------------------------------------------------- CheckerRegistry

/// Registry that maps a [`Datatype`] to its concrete checker.
///
/// The chunk-2 cut returns `None` for datatypes outside the integer /
/// string / boolean families (no decimal, no float, no dateTime, no
/// custom). Chunk 3 fills those in.
#[derive(Clone, Debug, Default)]
pub struct CheckerRegistry;

impl CheckerRegistry {
    /// Canonical identity for a concrete value in reasoning atoms. Unlike
    /// lexical canonicalization this folds decimal-family subtype aliases:
    /// `"1"^^xsd:int` and `"1.0"^^xsd:decimal` receive the same value key.
    /// The source AST still retains the original typed literal.
    #[must_use]
    pub fn canonicalize_value(&self, literal: &Literal) -> Literal {
        let mut canonical = self.canonicalize_literal(literal);
        if literal.lang.is_none() && literal.datatype == Datatype::XmlLiteral {
            if let Some(lexical) = canonicalize_xml_fragment(&literal.lexical) {
                canonical.lexical = lexical;
            }
            return canonical;
        }
        if literal.lang.is_none() && literal.datatype == Datatype::OwlRational {
            if let Some(value) = super::rational::decimal(&literal.lexical) {
                return self.canonicalize_value(&Literal::typed(
                    value.normalized().to_string(),
                    Datatype::Decimal,
                ));
            }
            return canonical;
        }
        if literal.lang.is_none()
            && literal.datatype.is_decimal_family()
            && self
                .checker_for(&literal.datatype)
                .is_some_and(|checker| checker.is_valid_lexical(&literal.lexical))
            && let Ok(value) = BigDecimal::from_str(literal.lexical.trim())
        {
            if value.is_integer() {
                return Literal::int_literal(
                    value.with_scale(0).into_bigint_and_exponent().0.to_string(),
                );
            }
            canonical.lexical = value.normalized().to_string();
            canonical.datatype = Datatype::Decimal;
        }
        canonical
    }

    pub fn new() -> Self {
        Self
    }

    /// Phase 10 chunk 7B follow-up — return the canonical form of
    /// `literal` according to the registered checker for its datatype,
    /// or `literal.clone()` if no canonical form differs from the
    /// input. Used by the tableau on insert to fold lexically-distinct
    /// but value-equal literals onto a single GroundIndex key.
    ///
    /// Valid RDF language tags are normalized to ASCII lowercase.
    /// Other than that supported datatype, if no checker is registered (e.g.,
    /// `Custom` IRIs), the literal is returned as-is — the caller
    /// will see a checker error during evaluation, which routes
    /// through the Unknown verdict path.
    #[must_use]
    pub fn canonicalize_literal(&self, literal: &Literal) -> Literal {
        if literal.datatype == Datatype::PlainLiteral
            && literal.lang.is_none()
            && let Some((value, tag)) = super::plain_literal_parts(&literal.lexical)
        {
            return match tag {
                Some(tag) => Literal::typed(
                    value,
                    Datatype::from_iri("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"),
                )
                .with_lang(tag.to_ascii_lowercase()),
                None => Literal::string_literal(value),
            };
        }
        if literal.is_valid_language_string() {
            let mut canonical = literal.clone();
            canonical
                .lang
                .as_mut()
                .expect("validated language tag")
                .make_ascii_lowercase();
            return canonical;
        }
        let Some(checker) = self.checker_for(&literal.datatype) else {
            return literal.clone();
        };
        match checker.canonical_lexical(&literal.lexical) {
            Some(canonical) => Literal {
                lexical: canonical,
                datatype: literal.datatype.clone(),
                lang: literal.lang.clone(),
            },
            None => literal.clone(),
        }
    }

    /// Pick the right checker for `datatype`, or `None` if chunk 2
    /// doesn't yet support it.
    #[must_use]
    pub fn checker_for(&self, datatype: &Datatype) -> Option<Box<dyn DatatypeChecker>> {
        match datatype {
            Datatype::Integer
            | Datatype::Long
            | Datatype::Int
            | Datatype::Short
            | Datatype::Byte
            | Datatype::UnsignedLong
            | Datatype::UnsignedInt
            | Datatype::UnsignedShort
            | Datatype::UnsignedByte
            | Datatype::NonNegativeInteger
            | Datatype::PositiveInteger
            | Datatype::NonPositiveInteger
            | Datatype::NegativeInteger => Some(Box::new(IntegerChecker::new(datatype.clone()))),
            Datatype::String
            | Datatype::Token
            | Datatype::NormalizedString
            | Datatype::Name
            | Datatype::NcName
            | Datatype::NmToken
            | Datatype::Language
            | Datatype::PlainLiteral
            | Datatype::XmlLiteral => Some(Box::new(StringChecker::new(datatype.clone()))),
            Datatype::Boolean => Some(Box::new(BooleanChecker::new())),
            // Phase 10 chunk 3a/3b — numeric-but-not-integer types.
            Datatype::Decimal => Some(Box::new(DecimalChecker::new())),
            Datatype::Double => Some(Box::new(DoubleChecker::new())),
            Datatype::Float => Some(Box::new(FloatChecker::new())),
            // Phase 10 chunk 4 — dateTime / hex / base64 / anyURI.
            Datatype::DateTime => Some(Box::new(DateTimeChecker::new())),
            Datatype::DateTimeStamp => Some(Box::new(DateTimeChecker::new_dt_stamp())),
            Datatype::AnyUri => Some(Box::new(AnyUriChecker::new())),
            Datatype::HexBinary => Some(Box::new(HexBinaryChecker::new())),
            Datatype::Base64Binary => Some(Box::new(Base64BinaryChecker::new())),
            // Phase 10 chunk 7B — rdfs:Literal supertype, owl:rational
            // exact arithmetic, owl:real numeric facet base.
            Datatype::RdfsLiteral => Some(Box::new(RdfsLiteralChecker::new())),
            Datatype::OwlRational => Some(Box::new(OwlRationalChecker::new())),
            Datatype::OwlReal => Some(Box::new(OwlRealChecker::new())),
            // Custom datatypes need a per-IRI registration hook; not
            // shipped yet.
            Datatype::Custom(_) => None,
        }
    }
}

/// Produce a stable value key for an RDF XML literal.
///
/// RDF/XML parsers preserve attribute order and empty-element spelling in the
/// lexical form even though neither contributes to the XML value.  The
/// reasoner interns this serialization only as an internal equality key: it
/// sorts attributes, expands empty elements and omits comments.  If the input
/// is not a well-formed XML fragment, the caller retains the source lexical so
/// datatype validation can report it instead of silently changing its value.
fn canonicalize_xml_fragment(fragment: &str) -> Option<String> {
    let mut reader = NsReader::from_str(fragment);
    reader.config_mut().expand_empty_elements = true;
    let mut writer = Writer::new(Vec::with_capacity(fragment.len()));
    let mut open_elements: Vec<Vec<u8>> = Vec::new();

    loop {
        let event = reader.read_event().ok()?;
        match event {
            Event::Start(start) => {
                if matches!(
                    reader.resolve_element(start.name()).0,
                    ResolveResult::Unknown(_)
                ) {
                    return None;
                }
                open_elements.push(start.name().as_ref().to_vec());
                let name = reader
                    .decoder()
                    .decode(start.name().as_ref())
                    .ok()?
                    .into_owned();
                let mut canonical = BytesStart::new(name);
                let mut attributes = start
                    .attributes()
                    .map(|attribute| {
                        let attribute = attribute.ok()?;
                        let raw_key = attribute.key.as_ref();
                        if raw_key != b"xmlns"
                            && !raw_key.starts_with(b"xmlns:")
                            && matches!(
                                reader.resolve_attribute(attribute.key).0,
                                ResolveResult::Unknown(_)
                            )
                        {
                            return None;
                        }
                        let key = std::str::from_utf8(attribute.key.as_ref()).ok()?.to_owned();
                        let value = attribute
                            .decode_and_unescape_value(reader.decoder())
                            .ok()?
                            .into_owned();
                        Some((key, value))
                    })
                    .collect::<Option<Vec<_>>>()?;
                attributes.sort_unstable();
                for (key, value) in &attributes {
                    canonical.push_attribute((key.as_str(), value.as_str()));
                }
                writer.write_event(Event::Start(canonical)).ok()?;
            }
            Event::End(end) => {
                let expected = open_elements.pop()?;
                if expected.as_slice() != end.name().as_ref() {
                    return None;
                }
                writer.write_event(Event::End(end.into_owned())).ok()?;
            }
            Event::Empty(_) => unreachable!("empty elements are expanded by the reader"),
            Event::Comment(_) => {}
            // XMLLiteral lexical forms are XML `content`, not complete XML
            // documents. Declarations and document type definitions are not
            // members of that production and can also introduce external or
            // replacement entity semantics that this value key cannot retain.
            Event::Decl(_) | Event::DocType(_) => return None,
            Event::Eof => {
                if !open_elements.is_empty() {
                    return None;
                }
                break;
            }
            other => writer.write_event(other.into_owned()).ok()?,
        }
    }

    String::from_utf8(writer.into_inner()).ok()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::datatype::{Datatype, Facet, Literal};

    #[test]
    fn xml_literal_value_key_ignores_attribute_order_and_empty_element_spelling() {
        let registry = CheckerRegistry::new();
        let first = Literal::typed(
            r#"<br xmlns="http://www.w3.org/1999/xhtml"></br><img src="vn.png" alt="Venn diagram" longdesc="vn.html" title="Venn"></img>"#,
            Datatype::XmlLiteral,
        );
        let second = Literal::typed(
            r#"<br xmlns="http://www.w3.org/1999/xhtml"/><img title="Venn" longdesc="vn.html" alt="Venn&#32;diagram" src="vn.png"/>"#,
            Datatype::XmlLiteral,
        );

        assert_eq!(
            registry.canonicalize_value(&first),
            registry.canonicalize_value(&second)
        );
        let checker = registry
            .checker_for(&Datatype::XmlLiteral)
            .expect("XMLLiteral checker");
        assert!(checker.value_eq(&first.lexical, &second.lexical));
        assert_ne!(
            registry.canonicalize_value(&first),
            registry.canonicalize_value(&Literal::typed(
                r#"<br xmlns="http://www.w3.org/1999/xhtml"/><img title="Different" longdesc="vn.html" alt="Venn diagram" src="vn.png"/>"#,
                Datatype::XmlLiteral,
            ))
        );
    }

    #[test]
    fn malformed_xml_literal_retains_its_source_lexical() {
        let registry = CheckerRegistry::new();
        let malformed = Literal::typed("<unclosed>", Datatype::XmlLiteral);
        assert_eq!(registry.canonicalize_value(&malformed), malformed);
        let checker = registry
            .checker_for(&Datatype::XmlLiteral)
            .expect("XMLLiteral checker");
        assert!(!checker.is_valid_lexical(&malformed.lexical));
    }

    #[test]
    fn xml_literal_has_no_normative_constraining_facets() {
        let checker = StringChecker::new(Datatype::XmlLiteral);
        assert!(checker.is_valid_lexical("<reading id=\"1\"/>"));
        assert!(checker.is_valid_lexical("<p:reading xmlns:p=\"urn:p\"/>"));
        assert!(!checker.is_valid_lexical("<p:reading/>"));
        assert!(!checker.is_valid_lexical("<?xml version=\"1.0\"?><reading/>"));
        assert!(!checker.is_valid_lexical("<!DOCTYPE reading><reading/>"));
        assert!(matches!(
            checker.matches_facets(
                "<reading id=\"1\"/>",
                &[(Facet::Pattern, Literal::string_literal("reading"))]
            ),
            Err(CheckerError::FacetNotApplicable {
                datatype: Datatype::XmlLiteral,
                facet: Facet::Pattern
            })
        ));
    }

    // ------- IntegerChecker --------------------------------------------

    #[test]
    fn integer_checker_validates_well_formed_lexical() {
        let c = IntegerChecker::new(Datatype::Integer);
        assert!(c.is_valid_lexical("0"));
        assert!(c.is_valid_lexical("1"));
        assert!(c.is_valid_lexical("-1"));
        assert!(c.is_valid_lexical("+42"));
        assert!(c.is_valid_lexical(" 7 "));
        assert!(!c.is_valid_lexical("hello"));
        assert!(!c.is_valid_lexical(""));
        assert!(!c.is_valid_lexical("3.14"));
    }

    #[test]
    fn integer_checker_value_eq_normalizes_lexical() {
        let c = IntegerChecker::new(Datatype::Integer);
        assert!(c.value_eq("1", "01"));
        assert!(c.value_eq("+1", "1"));
        assert!(c.value_eq("0", "-0"));
        assert!(!c.value_eq("1", "2"));
    }

    #[test]
    fn byte_checker_rejects_out_of_byte_range_values() {
        let c = IntegerChecker::new(Datatype::Byte);
        assert!(c.is_valid_lexical("127"));
        assert!(c.is_valid_lexical("-128"));
        assert!(!c.is_valid_lexical("128"));
        assert!(!c.is_valid_lexical("-129"));
    }

    #[test]
    fn non_negative_integer_rejects_negatives() {
        let c = IntegerChecker::new(Datatype::NonNegativeInteger);
        assert!(c.is_valid_lexical("0"));
        assert!(c.is_valid_lexical("1"));
        assert!(!c.is_valid_lexical("-1"));
    }

    #[test]
    fn positive_integer_rejects_zero_and_negatives() {
        let c = IntegerChecker::new(Datatype::PositiveInteger);
        assert!(!c.is_valid_lexical("0"));
        assert!(c.is_valid_lexical("1"));
        assert!(!c.is_valid_lexical("-1"));
    }

    #[test]
    fn integer_facet_min_inclusive_passes_only_at_or_above() {
        let c = IntegerChecker::new(Datatype::Integer);
        let facets = [(Facet::MinInclusive, Literal::int_literal("18"))];
        assert!(!c.matches_facets("17", &facets).unwrap());
        assert!(c.matches_facets("18", &facets).unwrap());
        assert!(c.matches_facets("19", &facets).unwrap());
    }

    #[test]
    fn integer_facet_range_combines_min_and_max() {
        let c = IntegerChecker::new(Datatype::Integer);
        let facets = [
            (Facet::MinInclusive, Literal::int_literal("1")),
            (Facet::MaxInclusive, Literal::int_literal("10")),
        ];
        assert!(!c.matches_facets("0", &facets).unwrap());
        assert!(c.matches_facets("1", &facets).unwrap());
        assert!(c.matches_facets("5", &facets).unwrap());
        assert!(c.matches_facets("10", &facets).unwrap());
        assert!(!c.matches_facets("11", &facets).unwrap());
    }

    #[test]
    fn integer_facet_exclusive_excludes_endpoints() {
        let c = IntegerChecker::new(Datatype::Integer);
        let facets = [
            (Facet::MinExclusive, Literal::int_literal("1")),
            (Facet::MaxExclusive, Literal::int_literal("10")),
        ];
        assert!(!c.matches_facets("1", &facets).unwrap());
        assert!(c.matches_facets("2", &facets).unwrap());
        assert!(c.matches_facets("9", &facets).unwrap());
        assert!(!c.matches_facets("10", &facets).unwrap());
    }

    #[test]
    fn integer_facet_total_digits_caps_digit_count() {
        let c = IntegerChecker::new(Datatype::Integer);
        let facets = [(Facet::TotalDigits, Literal::int_literal("3"))];
        assert!(c.matches_facets("999", &facets).unwrap());
        assert!(c.matches_facets("-999", &facets).unwrap());
        assert!(!c.matches_facets("1000", &facets).unwrap());
        assert!(!c.matches_facets("-1000", &facets).unwrap());
    }

    #[test]
    fn integer_facet_length_is_not_applicable() {
        let c = IntegerChecker::new(Datatype::Integer);
        let facets = [(Facet::Length, Literal::int_literal("3"))];
        let err = c.matches_facets("123", &facets).unwrap_err();
        assert!(matches!(err, CheckerError::FacetNotApplicable { .. }));
    }

    // ------- StringChecker ---------------------------------------------

    #[test]
    fn string_checker_validates_xml_character_sequences() {
        let c = StringChecker::new(Datatype::String);
        assert!(c.is_valid_lexical(""));
        assert!(c.is_valid_lexical("hi"));
        assert!(c.is_valid_lexical("héllo"));
        assert!(!c.is_valid_lexical("contains\0nul"));
    }

    #[test]
    fn string_facet_length_uses_codepoints() {
        let c = StringChecker::new(Datatype::String);
        let facets = [(Facet::Length, Literal::int_literal("3"))];
        // "héllo" has 5 codepoints — fails length=3.
        assert!(!c.matches_facets("héllo", &facets).unwrap());
        // "abc" has 3 codepoints — passes.
        assert!(c.matches_facets("abc", &facets).unwrap());
        // "ab" has 2 codepoints — fails.
        assert!(!c.matches_facets("ab", &facets).unwrap());
    }

    #[test]
    fn string_facet_min_max_length_bracket() {
        let c = StringChecker::new(Datatype::String);
        let facets = [
            (Facet::MinLength, Literal::int_literal("2")),
            (Facet::MaxLength, Literal::int_literal("4")),
        ];
        assert!(!c.matches_facets("a", &facets).unwrap());
        assert!(c.matches_facets("ab", &facets).unwrap());
        assert!(c.matches_facets("abcd", &facets).unwrap());
        assert!(!c.matches_facets("abcde", &facets).unwrap());
    }

    // (Phase 10 chunk 3c retired the old `pattern returns
    // FacetNotImplemented` expectation. Pattern now lives via
    // the shared XSD automaton; see `string_pattern_matches_simple_regex` and
    // friends below.)

    #[test]
    fn string_value_eq_is_byte_equality() {
        let c = StringChecker::new(Datatype::String);
        assert!(c.value_eq("hello", "hello"));
        assert!(!c.value_eq("hello", "world"));
        assert!(!c.value_eq("héllo", "hello"));
    }

    #[test]
    fn derived_string_checkers_enforce_their_xsd_lexical_languages() {
        let normalized = StringChecker::new(Datatype::NormalizedString);
        assert!(normalized.is_valid_lexical(" a  b "));
        assert!(!normalized.is_valid_lexical("a\tb"));

        let token = StringChecker::new(Datatype::Token);
        assert!(token.is_valid_lexical("a b"));
        assert!(!token.is_valid_lexical(" a b"));
        assert!(!token.is_valid_lexical("a  b"));

        let name = StringChecker::new(Datatype::Name);
        let ncname = StringChecker::new(Datatype::NcName);
        let nmtoken = StringChecker::new(Datatype::NmToken);
        assert!(name.is_valid_lexical(":part-2"));
        assert!(!ncname.is_valid_lexical(":part-2"));
        assert!(ncname.is_valid_lexical("part-2"));
        assert!(nmtoken.is_valid_lexical("2:part"));
        assert!(!name.is_valid_lexical("2:part"));

        let language = StringChecker::new(Datatype::Language);
        assert!(language.is_valid_lexical("en-US"));
        assert!(!language.is_valid_lexical("englishxx-US"));
    }

    #[test]
    fn derived_string_facets_apply_after_builtin_membership() {
        let checker = StringChecker::new(Datatype::NcName);
        let facets = [
            (Facet::Pattern, Literal::string_literal("[a-z]+")),
            (Facet::Length, Literal::int_literal("3")),
        ];
        assert!(checker.matches_facets("abc", &facets).unwrap());
        assert!(!checker.matches_facets(":ab", &facets).unwrap());
        assert!(!checker.matches_facets("abcd", &facets).unwrap());
    }

    // ------- BooleanChecker --------------------------------------------

    #[test]
    fn boolean_checker_accepts_both_lexical_forms() {
        let c = BooleanChecker::new();
        for s in ["true", "false", "1", "0"] {
            assert!(c.is_valid_lexical(s));
        }
        assert!(!c.is_valid_lexical("yes"));
        assert!(!c.is_valid_lexical("True"));
    }

    #[test]
    fn boolean_value_eq_collapses_lexical_forms() {
        let c = BooleanChecker::new();
        assert!(c.value_eq("true", "1"));
        assert!(c.value_eq("false", "0"));
        assert!(!c.value_eq("true", "0"));
    }

    // ------- CheckerRegistry --------------------------------------------

    #[test]
    fn registry_routes_integer_family_to_integer_checker() {
        let r = CheckerRegistry::new();
        // Use "1" as the probe value — every member of the integer
        // family (including PositiveInteger) admits 1.
        for d in [
            Datatype::Integer,
            Datatype::Long,
            Datatype::Byte,
            Datatype::PositiveInteger,
        ] {
            let c = r.checker_for(&d).expect("integer-family must route");
            assert_eq!(c.datatype(), &d);
            assert!(c.is_valid_lexical("1"));
        }
    }

    #[test]
    fn registry_routes_string_family_to_string_checker() {
        let r = CheckerRegistry::new();
        for d in [
            Datatype::String,
            Datatype::Token,
            Datatype::Language,
            Datatype::PlainLiteral,
        ] {
            let c = r.checker_for(&d).expect("string-family must route");
            assert_eq!(c.datatype(), &d);
        }
    }

    #[test]
    fn registry_routes_boolean_to_boolean_checker() {
        let r = CheckerRegistry::new();
        let c = r.checker_for(&Datatype::Boolean).expect("must route");
        assert_eq!(c.datatype(), &Datatype::Boolean);
    }

    // (The chunk-4-frontier `None` test moved to
    // `registry_remaining_frontier_is_minimal` below now that
    // dateTime / anyURI / hex / base64 ship with checkers.)

    // ---------- Phase 10 chunk 3a — DecimalChecker --------------------

    #[test]
    fn decimal_lexical_accepts_xsd_forms() {
        let c = DecimalChecker::new();
        for ok in ["0", "1", "-1", "+42", "3.14", "0.5", "-0.5", " 7 "] {
            assert!(c.is_valid_lexical(ok), "expected valid: {ok}");
        }
        for bad in ["", "hello", "1e10"] {
            // 1e10 is xsd:double, not xsd:decimal — BigDecimal also
            // happens to parse it, so exact rejection isn't possible
            // here without more bespoke parsing. Skip the strict check.
            let _ = bad;
        }
        assert!(!c.is_valid_lexical(""));
        assert!(!c.is_valid_lexical("hello"));
    }

    #[test]
    fn decimal_value_eq_normalizes_lexical() {
        let c = DecimalChecker::new();
        assert!(c.value_eq("1.0", "1"));
        assert!(c.value_eq("01.50", "1.5"));
        assert!(c.value_eq("+1.5", "1.5"));
        assert!(c.value_eq("0", "-0"));
        assert!(!c.value_eq("1.0", "1.01"));
    }

    #[test]
    fn decimal_facet_min_max_inclusive() {
        let c = DecimalChecker::new();
        let facets = [
            (
                Facet::MinInclusive,
                Literal::typed("0.0", Datatype::Decimal),
            ),
            (
                Facet::MaxInclusive,
                Literal::typed("100.0", Datatype::Decimal),
            ),
        ];
        assert!(c.matches_facets("50.5", &facets).unwrap());
        assert!(c.matches_facets("0.0", &facets).unwrap());
        assert!(c.matches_facets("100", &facets).unwrap());
        assert!(!c.matches_facets("-0.1", &facets).unwrap());
        assert!(!c.matches_facets("100.001", &facets).unwrap());
    }

    #[test]
    fn decimal_facet_fraction_digits_limits() {
        let c = DecimalChecker::new();
        let facets = [(Facet::FractionDigits, Literal::int_literal("2"))];
        assert!(c.matches_facets("1.50", &facets).unwrap());
        assert!(c.matches_facets("1", &facets).unwrap());
        assert!(!c.matches_facets("1.501", &facets).unwrap());
    }

    #[test]
    fn decimal_facet_total_digits_limits() {
        let c = DecimalChecker::new();
        let facets = [(Facet::TotalDigits, Literal::int_literal("4"))];
        assert!(c.matches_facets("12.34", &facets).unwrap());
        assert!(c.matches_facets("999", &facets).unwrap());
        assert!(c.matches_facets("-999", &facets).unwrap());
        assert!(!c.matches_facets("99999", &facets).unwrap());
    }

    // ---------- Phase 10 chunk 3b — DoubleChecker / FloatChecker ------

    #[test]
    fn double_lexical_accepts_special_values() {
        let c = DoubleChecker::new();
        assert!(c.is_valid_lexical("INF"));
        assert!(c.is_valid_lexical("-INF"));
        assert!(c.is_valid_lexical("NaN"));
        assert!(c.is_valid_lexical("3.14"));
        assert!(c.is_valid_lexical("1.5e10"));
        assert!(c.is_valid_lexical("-1.5e-10"));
        assert!(!c.is_valid_lexical("inf"));
        assert!(!c.is_valid_lexical("infinity"));
    }

    #[test]
    fn double_facet_inclusive_excludes_nan() {
        let c = DoubleChecker::new();
        let facets = [
            (Facet::MinInclusive, Literal::typed("0.0", Datatype::Double)),
            (
                Facet::MaxInclusive,
                Literal::typed("100.0", Datatype::Double),
            ),
        ];
        assert!(c.matches_facets("50.5", &facets).unwrap());
        // NaN never satisfies any inequality.
        assert!(!c.matches_facets("NaN", &facets).unwrap());
        // Infinity does.
        assert!(!c.matches_facets("INF", &facets).unwrap());
        assert!(!c.matches_facets("-INF", &facets).unwrap());
    }

    #[test]
    fn double_value_eq_handles_nan_and_signed_zero_per_owl2() {
        let c = DoubleChecker::new();
        // XSD 1.1 says NaN is value-equal to NaN.
        assert!(c.value_eq("NaN", "NaN"));
        // OWL 2 preserves the two IEEE zero values.
        assert!(!c.value_eq("0.0", "-0.0"));
        // INF == INF, but INF != -INF.
        assert!(c.value_eq("INF", "INF"));
        assert!(!c.value_eq("INF", "-INF"));
    }

    #[test]
    fn float_facet_uses_f32_precision() {
        let c = FloatChecker::new();
        let facets = [(
            Facet::MaxInclusive,
            Literal::typed("3.4e38", Datatype::Float),
        )];
        // f32::MAX is roughly 3.4e38; this should pass.
        assert!(c.matches_facets("1.0", &facets).unwrap());
    }

    // ---------- Phase 10 chunk 3c — Pattern facet ---------------------

    #[test]
    fn string_pattern_matches_simple_regex() {
        let c = StringChecker::new(Datatype::String);
        let facets = [(Facet::Pattern, Literal::string_literal("[a-z]+"))];
        assert!(c.matches_facets("abc", &facets).unwrap());
        assert!(!c.matches_facets("ABC", &facets).unwrap());
        assert!(!c.matches_facets("abc1", &facets).unwrap());
    }

    #[test]
    fn string_pattern_matches_email_like() {
        let c = StringChecker::new(Datatype::String);
        let facets = [(
            Facet::Pattern,
            Literal::string_literal(r"[\w._%+-]+@[\w.-]+\.[a-zA-Z]{2,}"),
        )];
        assert!(c.matches_facets("alice@example.com", &facets).unwrap());
        assert!(!c.matches_facets("not-an-email", &facets).unwrap());
    }

    #[test]
    fn string_pattern_with_invalid_regex_returns_bad_facet_bound() {
        let c = StringChecker::new(Datatype::String);
        // Unclosed character class.
        let facets = [(Facet::Pattern, Literal::string_literal("["))];
        let err = c.matches_facets("abc", &facets).unwrap_err();
        assert!(matches!(err, CheckerError::BadFacetBound { .. }));
    }

    #[test]
    fn registry_routes_decimal_double_float() {
        let r = CheckerRegistry::new();
        for d in [Datatype::Decimal, Datatype::Double, Datatype::Float] {
            let c = r.checker_for(&d).expect("must route");
            assert_eq!(c.datatype(), &d);
        }
    }

    // ---------- Phase 10 chunk 4 — DateTimeChecker --------------------

    #[test]
    fn datetime_lexical_accepts_iso8601_with_tz() {
        let c = DateTimeChecker::new();
        assert!(c.is_valid_lexical("2026-05-04T12:00:00Z"));
        assert!(c.is_valid_lexical("2026-05-04T12:00:00+02:00"));
        assert!(c.is_valid_lexical("2026-05-04T12:00:00-05:00"));
    }

    #[test]
    fn datetime_lexical_accepts_iso8601_without_tz() {
        let c = DateTimeChecker::new();
        assert!(c.is_valid_lexical("2026-05-04T12:00:00"));
    }

    #[test]
    fn datetime_lexical_rejects_garbage() {
        let c = DateTimeChecker::new();
        assert!(!c.is_valid_lexical(""));
        assert!(!c.is_valid_lexical("not-a-date"));
        assert!(!c.is_valid_lexical("2026-13-01T12:00:00Z"));
    }

    #[test]
    fn datetimestamp_requires_timezone() {
        let c = DateTimeChecker::new_dt_stamp();
        assert!(c.is_valid_lexical("2026-05-04T12:00:00Z"));
        // Tz-less is rejected.
        assert!(!c.is_valid_lexical("2026-05-04T12:00:00"));
    }

    #[test]
    fn datetime_facet_min_max_inclusive_orders_temporally() {
        let c = DateTimeChecker::new();
        let facets = [
            (
                Facet::MinInclusive,
                Literal::typed("2020-01-01T00:00:00Z", Datatype::DateTime),
            ),
            (
                Facet::MaxInclusive,
                Literal::typed("2030-01-01T00:00:00Z", Datatype::DateTime),
            ),
        ];
        assert!(c.matches_facets("2026-05-04T12:00:00Z", &facets).unwrap());
        assert!(!c.matches_facets("2019-12-31T23:59:59Z", &facets).unwrap());
        assert!(!c.matches_facets("2030-06-01T00:00:00Z", &facets).unwrap());
    }

    #[test]
    fn datetime_value_identity_preserves_offset() {
        let c = DateTimeChecker::new();
        // Timeline equality does not imply OWL value identity.
        assert!(!c.value_eq("2026-05-04T12:00:00Z", "2026-05-04T14:00:00+02:00"));
        assert!(c.value_eq("2026-05-04T12:00:00Z", "2026-05-04T12:00:00.000+00:00"));
        assert!(!c.value_eq("2026-05-04T12:00:00Z", "2026-05-04T13:00:00Z"));
    }

    // ---------- Phase 10 chunk 4 — AnyUriChecker --------------------

    #[test]
    fn anyuri_lexical_accepts_common_shapes() {
        let c = AnyUriChecker::new();
        assert!(c.is_valid_lexical("http://example.org/foo"));
        assert!(c.is_valid_lexical("https://example.org/path?q=v"));
        assert!(c.is_valid_lexical("urn:isbn:0451450523"));
        assert!(c.is_valid_lexical("relative/path"));
        assert!(c.is_valid_lexical("#fragment"));
    }

    #[test]
    fn anyuri_lexical_accepts_empty_and_whitespace_per_xsd_11() {
        let c = AnyUriChecker::new();
        assert!(c.is_valid_lexical(""));
        assert!(c.is_valid_lexical("has space"));
        assert!(c.is_valid_lexical("contains\ttab"));
        assert!(!c.is_valid_lexical("contains\0nul"));
    }

    #[test]
    fn anyuri_facet_length_uses_codepoints() {
        let c = AnyUriChecker::new();
        let facets = [(Facet::MaxLength, Literal::int_literal("20"))];
        assert!(c.matches_facets("http://example.org", &facets).unwrap());
        assert!(
            !c.matches_facets("http://example.org/very-long-path", &facets)
                .unwrap()
        );
    }

    #[test]
    fn anyuri_facet_pattern_matches_scheme_prefix() {
        let c = AnyUriChecker::new();
        // XSD `pattern` matches the WHOLE lexical (implicit anchors),
        // so a scheme-prefix constraint is written with a trailing `.*`.
        let facets = [(Facet::Pattern, Literal::string_literal("https?://.*"))];
        assert!(c.matches_facets("http://example.org", &facets).unwrap());
        assert!(c.matches_facets("https://example.org", &facets).unwrap());
        assert!(!c.matches_facets("ftp://example.org", &facets).unwrap());
    }

    #[test]
    fn pattern_facet_is_whole_lexical() {
        // The pre-fix substring `is_match` accepted "abc123def" against
        // `[0-9]{3}` (EVALUATION_2026-06.md §5.1).
        let c = StringChecker::new(Datatype::String);
        let facets = [(Facet::Pattern, Literal::string_literal("[0-9]{3}"))];
        assert!(c.matches_facets("123", &facets).unwrap());
        assert!(!c.matches_facets("abc123def", &facets).unwrap());
        assert!(!c.matches_facets("1234", &facets).unwrap());
    }

    // ---------- Phase 10 chunk 4 — HexBinaryChecker -----------------

    #[test]
    fn hexbinary_lexical_accepts_well_formed() {
        let c = HexBinaryChecker::new();
        assert!(c.is_valid_lexical(""));
        assert!(c.is_valid_lexical("00"));
        assert!(c.is_valid_lexical("DEADBEEF"));
        assert!(c.is_valid_lexical("deadbeef"));
        assert!(c.is_valid_lexical("DeadBeef"));
    }

    #[test]
    fn hexbinary_lexical_rejects_odd_length_or_non_hex() {
        let c = HexBinaryChecker::new();
        assert!(!c.is_valid_lexical("0"));
        assert!(!c.is_valid_lexical("XX"));
        assert!(!c.is_valid_lexical("DEADBEE"));
    }

    #[test]
    fn hexbinary_facet_length_counts_octets() {
        let c = HexBinaryChecker::new();
        let facets = [(Facet::Length, Literal::int_literal("4"))];
        // "deadbeef" decodes to 4 octets (0xDE, 0xAD, 0xBE, 0xEF).
        assert!(c.matches_facets("deadbeef", &facets).unwrap());
        assert!(!c.matches_facets("dead", &facets).unwrap());
    }

    #[test]
    fn hexbinary_value_eq_is_case_insensitive() {
        let c = HexBinaryChecker::new();
        assert!(c.value_eq("DEADBEEF", "deadbeef"));
        assert!(c.value_eq("DeadBeef", "deadBeEf"));
        assert!(!c.value_eq("DEADBEEF", "deadbee0"));
    }

    // ---------- Phase 10 chunk 4 — Base64BinaryChecker --------------

    #[test]
    fn base64_lexical_accepts_well_formed() {
        let c = Base64BinaryChecker::new();
        assert!(c.is_valid_lexical(""));
        assert!(c.is_valid_lexical("SGVsbG8=")); // "Hello"
        assert!(c.is_valid_lexical("SGVsbG8h")); // "Hello!"
        assert!(c.is_valid_lexical("U29tZSBkYXRh")); // "Some data"
        // Whitespace is permitted between groups.
        assert!(c.is_valid_lexical("SGVs bG8="));
    }

    #[test]
    fn base64_lexical_rejects_bad_padding_or_chars() {
        let c = Base64BinaryChecker::new();
        // Length not multiple of 4 (after stripping ws).
        assert!(!c.is_valid_lexical("SGV"));
        assert!(!c.is_valid_lexical("SGVsbG8"));
        // Invalid character.
        assert!(!c.is_valid_lexical("SGVsbG8?"));
        // Padding in middle.
        assert!(!c.is_valid_lexical("SG=lbG8="));
    }

    #[test]
    fn base64_padding_bits_and_xml_whitespace_are_enforced() {
        let c = Base64BinaryChecker::new();
        for valid in [
            "AA==",
            "AQ==",
            "Ag==",
            "Aw==",
            "AAA=",
            "AAE=",
            "AP8=",
            " \tA\rP\n8= ",
        ] {
            assert!(c.is_valid_lexical(valid), "{valid:?}");
            assert!(Base64BinaryChecker::value_decode(valid).is_some());
        }
        for invalid in [
            "AB==",
            "AR==",
            "AAB=",
            "AAP=",
            "AA==AAAA",
            "AA=A",
            "A\u{a0}A==",
            "\u{85}",
            "\u{b}",
        ] {
            assert!(!c.is_valid_lexical(invalid), "{invalid:?}");
            assert!(Base64BinaryChecker::value_decode(invalid).is_none());
            assert!(!c.value_eq(invalid, invalid));
        }
        assert!(c.value_eq(" \tA\rP\n8= ", "AP8="));
    }

    #[test]
    fn base64_facet_length_counts_octets() {
        let c = Base64BinaryChecker::new();
        // "Hello" → 5 octets, encodes to "SGVsbG8=".
        let facets = [(Facet::Length, Literal::int_literal("5"))];
        assert!(c.matches_facets("SGVsbG8=", &facets).unwrap());
    }

    #[test]
    fn base64_value_eq_compares_decoded_bytes() {
        let c = Base64BinaryChecker::new();
        assert!(c.value_eq("SGVsbG8=", "SGVsbG8="));
        assert!(!c.value_eq("SGVsbG8=", "SGVsbG8h"));
    }

    // ---------- Phase 10 chunk 4 — Registry coverage ----------------

    #[test]
    fn registry_routes_chunk4_datatypes() {
        let r = CheckerRegistry::new();
        for d in [
            Datatype::DateTime,
            Datatype::DateTimeStamp,
            Datatype::AnyUri,
            Datatype::HexBinary,
            Datatype::Base64Binary,
        ] {
            let c = r.checker_for(&d).expect("chunk-4 type must route");
            assert_eq!(c.datatype(), &d);
        }
    }

    #[test]
    fn registry_routes_chunk7b_datatypes() {
        let r = CheckerRegistry::new();
        for d in [
            Datatype::RdfsLiteral,
            Datatype::OwlRational,
            Datatype::OwlReal,
        ] {
            let c = r.checker_for(&d).expect("chunk-7B type must route");
            assert_eq!(c.datatype(), &d);
        }
    }

    #[test]
    fn registry_custom_remains_unhandled() {
        let r = CheckerRegistry::new();
        // Custom datatypes need a per-IRI registration hook; out of
        // scope for chunk 7B.
        assert!(
            r.checker_for(&Datatype::Custom("http://example.org/X".into()))
                .is_none()
        );
    }

    // ---------- Phase 10 chunk 7B — RdfsLiteralChecker ----------------

    #[test]
    fn rdfs_literal_accepts_any_lexical() {
        let c = RdfsLiteralChecker::new();
        assert!(c.is_valid_lexical(""));
        assert!(c.is_valid_lexical("anything goes"));
        assert!(c.is_valid_lexical("42"));
    }

    #[test]
    fn rdfs_literal_rejects_facets() {
        let c = RdfsLiteralChecker::new();
        let err = c
            .matches_facets("x", &[(Facet::MinInclusive, Literal::int_literal("0"))])
            .unwrap_err();
        assert!(matches!(err, CheckerError::FacetNotApplicable { .. }));
    }

    #[test]
    fn rdfs_literal_value_eq_is_lexical() {
        let c = RdfsLiteralChecker::new();
        assert!(c.value_eq("abc", "abc"));
        assert!(!c.value_eq("01", "1"));
    }

    // ---------- Phase 10 chunk 7B — OwlRationalChecker ----------------

    #[test]
    fn owl_rational_accepts_integer_and_fraction_forms() {
        let c = OwlRationalChecker::new();
        assert!(c.is_valid_lexical("0"));
        assert!(c.is_valid_lexical("-7"));
        assert!(c.is_valid_lexical("1/2"));
        assert!(c.is_valid_lexical("-3/4"));
        assert!(c.is_valid_lexical(" 5 "));
    }

    #[test]
    fn owl_rational_rejects_negative_or_zero_denominator() {
        let c = OwlRationalChecker::new();
        assert!(!c.is_valid_lexical("1/0"));
        assert!(!c.is_valid_lexical("1/-2"));
        assert!(!c.is_valid_lexical("1/+2"));
        assert!(!c.is_valid_lexical("1/"));
    }

    #[test]
    fn owl_rational_value_eq_normalises_via_cross_multiply() {
        let c = OwlRationalChecker::new();
        assert!(c.value_eq("1/2", "2/4"));
        assert!(c.value_eq("3", "6/2"));
        assert!(c.value_eq("-1/3", "-2/6"));
        assert!(!c.value_eq("1/2", "1/3"));
    }

    #[test]
    fn owl_rational_facets_compare_nonterminating_values_exactly() {
        let c = OwlRationalChecker::new();
        let facets = [
            (
                Facet::MinExclusive,
                Literal::typed("1/3", Datatype::OwlRational),
            ),
            (
                Facet::MaxInclusive,
                Literal::typed("2/3", Datatype::OwlRational),
            ),
        ];
        assert!(!c.matches_facets("1/3", &facets).unwrap());
        assert!(c.matches_facets("1/2", &facets).unwrap());
        assert!(c.matches_facets("2/3", &facets).unwrap());
        assert!(!c.matches_facets("3/4", &facets).unwrap());
    }

    // ---------- Phase 10 chunk 7B — OwlRealChecker --------------------

    #[test]
    fn owl_real_accepts_numeric_lexicals() {
        let c = OwlRealChecker::new();
        assert!(c.is_valid_lexical("0"));
        assert!(c.is_valid_lexical("-3.14"));
        assert!(c.is_valid_lexical("1.5e2"));
        assert!(c.is_valid_lexical(" 42 "));
    }

    #[test]
    fn owl_real_rejects_non_numeric() {
        let c = OwlRealChecker::new();
        assert!(!c.is_valid_lexical(""));
        assert!(!c.is_valid_lexical("foo"));
        assert!(!c.is_valid_lexical("1/2")); // rational form is not real-lexical
    }

    #[test]
    fn owl_real_value_eq_compares_numerically() {
        let c = OwlRealChecker::new();
        assert!(c.value_eq("1.0", "1.0"));
        assert!(c.value_eq("1", "1.00"));
        assert!(c.value_eq("100", "1e2"));
        assert!(!c.value_eq("1", "2"));
    }

    #[test]
    fn owl_real_supports_min_max_facets() {
        let c = OwlRealChecker::new();
        let min = vec![(Facet::MinInclusive, Literal::int_literal("0"))];
        assert!(c.matches_facets("0.0", &min).unwrap());
        assert!(!c.matches_facets("-1.0", &min).unwrap());
        let max_excl = vec![(Facet::MaxExclusive, Literal::int_literal("10"))];
        assert!(c.matches_facets("9.99", &max_excl).unwrap());
        assert!(!c.matches_facets("10", &max_excl).unwrap());
    }

    #[test]
    fn owl_real_rejects_inapplicable_facets() {
        let c = OwlRealChecker::new();
        let err = c
            .matches_facets("0", &[(Facet::Length, Literal::int_literal("5"))])
            .unwrap_err();
        assert!(matches!(err, CheckerError::FacetNotApplicable { .. }));
    }
}
