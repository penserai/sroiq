//! Phase 10 chunk 1 — Datatype kernel.
//!
//! [PLAN.md §10](../../../docs/design/sroiq-reasoner/PLAN.md) sets the
//! goal: replace the v1 "reject ontologies with non-trivial datatype
//! facets" stance with full XSD datatype support. Chunk 1 ships the
//! AST kernel — [`Datatype`], [`Literal`], [`DataRange`], [`Facet`],
//! plus a [`DataPropertyName`] interner newtype — without yet wiring
//! them into [`crate::concept::Concept`] or [`crate::axiom::Axiom`].
//! That way the 200+ exhaustive match sites across the workspace
//! aren't disturbed by the kernel landing alone, and chunks 2–3 can
//! layer the integration on top.
//!
//! # Design choices
//!
//! - **`Datatype` is an enum**, not a `String`-keyed handle. The W3C
//!   OWL 2 datatype map is finite and well-known, so an enum is
//!   exhaustive at the match-arm level and pays no per-axiom interner
//!   cost. A `Custom(IriId)` variant stays open for user-defined
//!   datatypes (Phase 10 chunk follow-up).
//! - **`Literal` is `(lexical: String, datatype: Datatype, lang: Option<String>)`**.
//!   The lexical form is stored verbatim — value normalization
//!   (e.g. `"01"` ↔ `"1"`) is the [`crate::name`] interner's problem
//!   only if we fold `Literal`s through an interner; for now we keep
//!   them owned. `lang` is only valid for `xsd:string`-shaped
//!   datatypes; the kernel doesn't enforce that constraint (the
//!   per-checker logic in chunk 2 does).
//! - **`Facet` covers the W3C XSD 1.1 set** that OWL 2 admits:
//!   `minInclusive`, `maxInclusive`, `minExclusive`, `maxExclusive`,
//!   `length`, `minLength`, `maxLength`, `pattern`, `totalDigits`,
//!   `fractionDigits`, `langRange`. Each carries a `Literal`-typed
//!   bound or a string pattern. Per-datatype validity (e.g. `length`
//!   on `xsd:integer` is meaningless) lives in chunk 2's checker.
//! - **`DataRange` is the `Concept` analogue for the data side**.
//!   `Datatype(Datatype)` is the elementary range; `Restriction(Datatype, Vec<(Facet, Literal)>)`
//!   is the facet-restricted range; `OneOf(Vec<Literal>)` is the
//!   enumerated range; `Intersection`/`Union`/`Complement` mirror
//!   `And`/`Or`/`Not`.
//! - **`DataPropertyName` joins `ConceptName` / `RoleName` /
//!   `IndividualName`** as a fourth disjoint id space. The
//!   interner upgrade is local — see [`crate::intern::Interner`].
//!
//! No tableau / clausifier integration is attempted for the standalone
//! `DataRestriction` / `DataAxiom` AST in this chunk. The
//! [`symbolic::SymbolicDataNetwork`] adapter is intentionally smaller: it
//! gives the tableau a reversible exact numeric constraint component
//! without making the syntax crate depend on search or proof state.

use std::fmt;

use crate::name::DataPropertyName;

pub mod checker;
pub mod constraints;
pub mod definitions;
pub mod dense;
mod foreign;
pub mod ieee;
pub mod integer;
pub mod joint;
mod pattern;
mod rational;
mod string;
pub mod symbolic;
mod temporal;
mod temporal_domain;
pub use checker::{
    AnyUriChecker, Base64BinaryChecker, BooleanChecker, CheckerError, CheckerRegistry,
    DatatypeChecker, DateTimeChecker, DecimalChecker, DoubleChecker, FloatChecker,
    HexBinaryChecker, IntegerChecker, StringChecker,
};
pub use definitions::{DatatypeDefinitionError, ResolvedDataRange, resolve_user_datatypes_checked};
pub use ieee::parse_ieee_order_rank;
pub use pattern::{CompiledPatternDfa, compile_xsd_pattern_dfa};
pub use rational::ExactRational;
pub use string::is_xsd_string_datatype;
pub use temporal::{parse_datetime_nanos_with_tz, parse_zoned_datetime_nanos};
pub use symbolic::{
    DataVarId, SymbolicAssignment, SymbolicComponentId, SymbolicConstraintId, SymbolicDataConflict,
    SymbolicDataError, SymbolicDataModel, SymbolicDataNetwork, SymbolicDataOutcome,
    SymbolicDataUnknown, SymbolicReasonId,
};

/// XSD datatype identifier. Closed enum over the OWL 2 datatype map
/// plus a `Custom(IRI-string)` escape hatch for user-defined types.
///
/// The W3C list this enum covers is at
/// <https://www.w3.org/TR/owl2-syntax/#Datatype_Maps>; the variants
/// follow the IRI fragment names (e.g. `xsd:integer` → [`Self::Integer`]).
///
/// # Examples
///
/// ```
/// use sroiq_syntax::datatype::Datatype;
/// assert_eq!(Datatype::Integer.iri(), "http://www.w3.org/2001/XMLSchema#integer");
/// assert_eq!(Datatype::String.iri(), "http://www.w3.org/2001/XMLSchema#string");
/// ```
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum Datatype {
    /// `xsd:string`.
    String,
    /// `xsd:boolean`.
    Boolean,
    /// `xsd:integer` — unbounded BigInt.
    Integer,
    /// `xsd:long` — signed 64-bit.
    Long,
    /// `xsd:int` — signed 32-bit.
    Int,
    /// `xsd:short` — signed 16-bit.
    Short,
    /// `xsd:byte` — signed 8-bit.
    Byte,
    /// `xsd:unsignedLong` — unsigned 64-bit.
    UnsignedLong,
    /// `xsd:unsignedInt` — unsigned 32-bit.
    UnsignedInt,
    /// `xsd:unsignedShort` — unsigned 16-bit.
    UnsignedShort,
    /// `xsd:unsignedByte` — unsigned 8-bit.
    UnsignedByte,
    /// `xsd:nonNegativeInteger`.
    NonNegativeInteger,
    /// `xsd:positiveInteger`.
    PositiveInteger,
    /// `xsd:nonPositiveInteger`.
    NonPositiveInteger,
    /// `xsd:negativeInteger`.
    NegativeInteger,
    /// `xsd:decimal` — arbitrary-precision decimal.
    Decimal,
    /// `xsd:double` — IEEE 754 double precision.
    Double,
    /// `xsd:float` — IEEE 754 single precision.
    Float,
    /// `xsd:dateTime`.
    DateTime,
    /// `xsd:dateTimeStamp` — `xsd:dateTime` restricted to require a timezone.
    DateTimeStamp,
    /// `xsd:anyURI`.
    AnyUri,
    /// `xsd:hexBinary`.
    HexBinary,
    /// `xsd:base64Binary`.
    Base64Binary,
    /// `xsd:normalizedString`.
    NormalizedString,
    /// `xsd:token`.
    Token,
    /// `xsd:Name`.
    Name,
    /// `xsd:NCName`.
    NcName,
    /// `xsd:NMTOKEN`.
    NmToken,
    /// `xsd:language`.
    Language,
    /// `rdf:PlainLiteral`.
    PlainLiteral,
    /// `rdf:XMLLiteral`.
    XmlLiteral,
    /// `rdfs:Literal` — supertype of all literals.
    RdfsLiteral,
    /// `owl:rational`.
    OwlRational,
    /// `owl:real`.
    OwlReal,
    /// User-defined datatype identified by IRI. Reserved for OWL 2
    /// `DatatypeDefinition` axioms and externally-defined facet maps;
    /// the chunk-1 kernel doesn't yet validate the IRI.
    Custom(String),
}

impl Datatype {
    /// Whether this is the RDF language-tagged string datatype.
    #[must_use]
    pub fn is_language_string(&self) -> bool {
        matches!(self, Self::Custom(iri) if iri == "http://www.w3.org/1999/02/22-rdf-syntax-ns#langString")
    }

    /// Integer branch of the numeric family (value space ⊆ ℤ).
    #[must_use]
    pub fn is_integer_family(&self) -> bool {
        matches!(
            self,
            Self::Integer
                | Self::Long
                | Self::Int
                | Self::Short
                | Self::Byte
                | Self::UnsignedLong
                | Self::UnsignedInt
                | Self::UnsignedShort
                | Self::UnsignedByte
                | Self::NonNegativeInteger
                | Self::PositiveInteger
                | Self::NonPositiveInteger
                | Self::NegativeInteger
        )
    }

    /// The decimal branch of the numeric family: integer family plus
    /// `xsd:decimal`. These share one value space (OWL 2: the value of
    /// `"1"^^xsd:int`, `"1"^^xsd:integer`, and `"1.0"^^xsd:decimal` is
    /// the same number). `xsd:float`/`xsd:double` are deliberately
    /// excluded — their value spaces are IEEE bit-patterns, distinct
    /// from decimal per XSD 1.1 / OWL 2.
    #[must_use]
    pub fn is_decimal_family(&self) -> bool {
        self.is_integer_family() || matches!(self, Self::Decimal)
    }

    /// Exact rational numbers: decimal-family values and owl:rational.
    /// IEEE floating-point values belong to separate OWL value spaces.
    #[must_use]
    pub fn is_rational_family(&self) -> bool {
        self.is_decimal_family() || matches!(self, Self::OwlRational)
    }

    /// Resolve to the datatype's full IRI. For [`Self::Custom`], the
    /// stored string IS the IRI.
    #[must_use]
    pub fn iri(&self) -> &str {
        match self {
            Self::String => "http://www.w3.org/2001/XMLSchema#string",
            Self::Boolean => "http://www.w3.org/2001/XMLSchema#boolean",
            Self::Integer => "http://www.w3.org/2001/XMLSchema#integer",
            Self::Long => "http://www.w3.org/2001/XMLSchema#long",
            Self::Int => "http://www.w3.org/2001/XMLSchema#int",
            Self::Short => "http://www.w3.org/2001/XMLSchema#short",
            Self::Byte => "http://www.w3.org/2001/XMLSchema#byte",
            Self::UnsignedLong => "http://www.w3.org/2001/XMLSchema#unsignedLong",
            Self::UnsignedInt => "http://www.w3.org/2001/XMLSchema#unsignedInt",
            Self::UnsignedShort => "http://www.w3.org/2001/XMLSchema#unsignedShort",
            Self::UnsignedByte => "http://www.w3.org/2001/XMLSchema#unsignedByte",
            Self::NonNegativeInteger => "http://www.w3.org/2001/XMLSchema#nonNegativeInteger",
            Self::PositiveInteger => "http://www.w3.org/2001/XMLSchema#positiveInteger",
            Self::NonPositiveInteger => "http://www.w3.org/2001/XMLSchema#nonPositiveInteger",
            Self::NegativeInteger => "http://www.w3.org/2001/XMLSchema#negativeInteger",
            Self::Decimal => "http://www.w3.org/2001/XMLSchema#decimal",
            Self::Double => "http://www.w3.org/2001/XMLSchema#double",
            Self::Float => "http://www.w3.org/2001/XMLSchema#float",
            Self::DateTime => "http://www.w3.org/2001/XMLSchema#dateTime",
            Self::DateTimeStamp => "http://www.w3.org/2001/XMLSchema#dateTimeStamp",
            Self::AnyUri => "http://www.w3.org/2001/XMLSchema#anyURI",
            Self::HexBinary => "http://www.w3.org/2001/XMLSchema#hexBinary",
            Self::Base64Binary => "http://www.w3.org/2001/XMLSchema#base64Binary",
            Self::NormalizedString => "http://www.w3.org/2001/XMLSchema#normalizedString",
            Self::Token => "http://www.w3.org/2001/XMLSchema#token",
            Self::Name => "http://www.w3.org/2001/XMLSchema#Name",
            Self::NcName => "http://www.w3.org/2001/XMLSchema#NCName",
            Self::NmToken => "http://www.w3.org/2001/XMLSchema#NMTOKEN",
            Self::Language => "http://www.w3.org/2001/XMLSchema#language",
            Self::PlainLiteral => "http://www.w3.org/1999/02/22-rdf-syntax-ns#PlainLiteral",
            Self::XmlLiteral => "http://www.w3.org/1999/02/22-rdf-syntax-ns#XMLLiteral",
            Self::RdfsLiteral => "http://www.w3.org/2000/01/rdf-schema#Literal",
            Self::OwlRational => "http://www.w3.org/2002/07/owl#rational",
            Self::OwlReal => "http://www.w3.org/2002/07/owl#real",
            Self::Custom(iri) => iri.as_str(),
        }
    }

    /// Inverse of [`Self::iri`] — recognise a known XSD / RDF / OWL
    /// IRI and return its `Datatype`. Unknown IRIs are wrapped in
    /// [`Self::Custom`] so callers always get a `Datatype` value.
    /// Used by the OFN parser to bridge `^^<iri>` typed-literal
    /// suffixes to the typed-literal model.
    #[must_use]
    pub fn from_iri(iri: &str) -> Self {
        match iri {
            "http://www.w3.org/2001/XMLSchema#string" => Self::String,
            "http://www.w3.org/2001/XMLSchema#boolean" => Self::Boolean,
            "http://www.w3.org/2001/XMLSchema#integer" => Self::Integer,
            "http://www.w3.org/2001/XMLSchema#long" => Self::Long,
            "http://www.w3.org/2001/XMLSchema#int" => Self::Int,
            "http://www.w3.org/2001/XMLSchema#short" => Self::Short,
            "http://www.w3.org/2001/XMLSchema#byte" => Self::Byte,
            "http://www.w3.org/2001/XMLSchema#unsignedLong" => Self::UnsignedLong,
            "http://www.w3.org/2001/XMLSchema#unsignedInt" => Self::UnsignedInt,
            "http://www.w3.org/2001/XMLSchema#unsignedShort" => Self::UnsignedShort,
            "http://www.w3.org/2001/XMLSchema#unsignedByte" => Self::UnsignedByte,
            "http://www.w3.org/2001/XMLSchema#nonNegativeInteger" => Self::NonNegativeInteger,
            "http://www.w3.org/2001/XMLSchema#positiveInteger" => Self::PositiveInteger,
            "http://www.w3.org/2001/XMLSchema#nonPositiveInteger" => Self::NonPositiveInteger,
            "http://www.w3.org/2001/XMLSchema#negativeInteger" => Self::NegativeInteger,
            "http://www.w3.org/2001/XMLSchema#decimal" => Self::Decimal,
            "http://www.w3.org/2001/XMLSchema#double" => Self::Double,
            "http://www.w3.org/2001/XMLSchema#float" => Self::Float,
            "http://www.w3.org/2001/XMLSchema#dateTime" => Self::DateTime,
            "http://www.w3.org/2001/XMLSchema#dateTimeStamp" => Self::DateTimeStamp,
            "http://www.w3.org/2001/XMLSchema#anyURI" => Self::AnyUri,
            "http://www.w3.org/2001/XMLSchema#hexBinary" => Self::HexBinary,
            "http://www.w3.org/2001/XMLSchema#base64Binary" => Self::Base64Binary,
            "http://www.w3.org/2001/XMLSchema#normalizedString" => Self::NormalizedString,
            "http://www.w3.org/2001/XMLSchema#token" => Self::Token,
            "http://www.w3.org/2001/XMLSchema#Name" => Self::Name,
            "http://www.w3.org/2001/XMLSchema#NCName" => Self::NcName,
            "http://www.w3.org/2001/XMLSchema#NMTOKEN" => Self::NmToken,
            "http://www.w3.org/2001/XMLSchema#language" => Self::Language,
            "http://www.w3.org/1999/02/22-rdf-syntax-ns#PlainLiteral" => Self::PlainLiteral,
            "http://www.w3.org/1999/02/22-rdf-syntax-ns#XMLLiteral" => Self::XmlLiteral,
            "http://www.w3.org/2000/01/rdf-schema#Literal" => Self::RdfsLiteral,
            "http://www.w3.org/2002/07/owl#rational" => Self::OwlRational,
            "http://www.w3.org/2002/07/owl#real" => Self::OwlReal,
            other => Self::Custom(other.to_string()),
        }
    }

    /// True iff this datatype is in the numeric family (integer, long,
    /// decimal, double, ...). The chunk-2 checker consults this before
    /// applying numeric facets.
    #[must_use]
    pub fn is_numeric(&self) -> bool {
        matches!(
            self,
            Self::Integer
                | Self::Long
                | Self::Int
                | Self::Short
                | Self::Byte
                | Self::UnsignedLong
                | Self::UnsignedInt
                | Self::UnsignedShort
                | Self::UnsignedByte
                | Self::NonNegativeInteger
                | Self::PositiveInteger
                | Self::NonPositiveInteger
                | Self::NegativeInteger
                | Self::Decimal
                | Self::Double
                | Self::Float
                | Self::OwlRational
                | Self::OwlReal
        )
    }

    /// True iff this datatype is in the string family (string, token,
    /// language, ...). The chunk-2 checker consults this before
    /// applying length / pattern facets.
    #[must_use]
    pub fn is_stringlike(&self) -> bool {
        matches!(
            self,
            Self::String
                | Self::NormalizedString
                | Self::Token
                | Self::Name
                | Self::NcName
                | Self::NmToken
                | Self::Language
                | Self::PlainLiteral
                | Self::XmlLiteral
        )
    }
}

impl fmt::Display for Datatype {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.iri())
    }
}

/// A literal value: lexical form + datatype + optional language tag.
///
/// `lang` is meaningful only for RDF 1.1 language-tagged literals. Explicit
/// [`Datatype::PlainLiteral`] values encode the tag after their final `@`.
///
/// # Determinism
///
/// `Literal` derives `Hash`/`Eq` over the lexical-form string, the
/// datatype, and the language tag — value-equality (e.g.
/// `"1"` ≡ `"01"` for `xsd:integer`) is the per-checker's problem,
/// NOT the kernel's. Two literals with different lexical forms hash
/// distinctly even if they denote the same value.
///
/// # Examples
///
/// ```
/// use sroiq_syntax::datatype::{Datatype, Literal};
/// let one = Literal::int_literal("1");
/// assert_eq!(one.lexical, "1");
/// assert_eq!(one.datatype, Datatype::Integer);
/// assert!(one.lang.is_none());
/// ```
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct Literal {
    /// Lexical form, stored verbatim. Per-datatype value
    /// normalization is the chunk-2 checker's job.
    pub lexical: String,
    /// Asserted datatype. Required: typed-literal everywhere; the
    /// chunk-2 checker validates lexical-vs-datatype compatibility.
    pub datatype: Datatype,
    /// Language tag, if any. Only meaningful for `xsd:string` /
    /// `rdf:PlainLiteral` and friends.
    pub lang: Option<String>,
}

impl Literal {
    /// True iff `self` is a well-formed `rdf:langString` literal with XML
    /// characters and a valid BCP 47 language tag.
    #[must_use]
    pub fn is_valid_language_string(&self) -> bool {
        self.datatype.is_language_string()
            && self.lexical.chars().all(checker::is_xml_character)
            && self
                .lang
                .as_deref()
                .is_some_and(|tag| oxilangtag::LanguageTag::parse(tag).is_ok())
    }

    /// Convenience: build an `xsd:integer`-typed literal.
    #[must_use]
    pub fn int_literal(lexical: impl Into<String>) -> Self {
        Self {
            lexical: lexical.into(),
            datatype: Datatype::Integer,
            lang: None,
        }
    }

    /// Convenience: build an `xsd:string`-typed literal.
    #[must_use]
    pub fn string_literal(lexical: impl Into<String>) -> Self {
        Self {
            lexical: lexical.into(),
            datatype: Datatype::String,
            lang: None,
        }
    }

    /// Convenience: build a typed literal with an explicit datatype.
    #[must_use]
    pub fn typed(lexical: impl Into<String>, datatype: Datatype) -> Self {
        Self {
            lexical: lexical.into(),
            datatype,
            lang: None,
        }
    }

    /// Builder: attach a language tag.
    #[must_use]
    pub fn with_lang(mut self, lang: impl Into<String>) -> Self {
        self.lang = Some(lang.into());
        self
    }

    /// Return a new [`Literal`] in canonical lexical form for its
    /// datatype, or `self` if no canonical form is defined (or the
    /// checker reports an error).
    #[must_use]
    pub fn canonicalize(&self, registry: &CheckerRegistry) -> Self {
        registry.canonicalize_literal(self)
    }
}

/// Decode the lexical mapping of `rdf:PlainLiteral`. The final `@` separates
/// the Unicode string from an optional BCP 47 language tag; an empty suffix
/// denotes the ordinary string value.
#[must_use]
pub fn plain_literal_parts(lexical: &str) -> Option<(&str, Option<&str>)> {
    let (value, tag) = lexical.rsplit_once('@')?;
    if !value.chars().all(checker::is_xml_character) {
        return None;
    }
    if tag.is_empty() {
        Some((value, None))
    } else {
        oxilangtag::LanguageTag::parse(tag)
            .is_ok()
            .then_some((value, Some(tag)))
    }
}

/// Normalize an OWL 2 basic language range. Basic range syntax admits `*` or a
/// primary alphabetic subtag followed by alphanumeric subtags, each at most
/// eight characters. The PlainLiteral facet uses extended filtering even
/// though OWL limits its input to basic ranges.
#[must_use]
pub fn basic_language_range(value: &str) -> Option<String> {
    if value == "*" {
        return Some(value.to_owned());
    }
    let mut subtags = value.split('-');
    let primary = subtags.next()?;
    if primary.is_empty()
        || primary.len() > 8
        || !primary.bytes().all(|byte| byte.is_ascii_alphabetic())
    {
        return None;
    }
    if !subtags.all(|subtag| {
        !subtag.is_empty()
            && subtag.len() <= 8
            && subtag.bytes().all(|byte| byte.is_ascii_alphanumeric())
    }) {
        return None;
    }
    Some(value.to_ascii_lowercase())
}

/// True iff `source` compiles as a well-formed XML Schema 1.1 regular
/// expression within the bounded NFA limits.
#[must_use]
pub fn is_valid_xsd_pattern(source: &str) -> bool {
    pattern::XsdPattern::compile(source).is_ok()
}

/// True iff `value` matches the implicitly-anchored XML Schema 1.1 regular
/// expression `source`.
pub fn xsd_pattern_matches(source: &str, value: &str) -> Result<bool, String> {
    Ok(pattern::XsdPattern::compile(source)?.is_match(value))
}

/// True iff `value` matches the XPath / SPARQL / SHACL regular expression
/// `source` with optional flags (`"i"`, `"s"`, `"m"`, `"x"`).
pub fn regex_matches(source: &str, value: &str, flags: Option<&str>) -> Result<bool, String> {
    pattern::regex_matches_with_flags(source, value, flags)
}

/// Maximum timezone offset magnitude in seconds (`±14:00` = `50_400s`) separating
/// zoned and timezone-absent `xsd:dateTime` comparability in XSD 1.1.
pub const TIMEZONE_UNCERTAINTY_SECONDS: i64 = 50_400;

/// Exact proleptic-Gregorian timeline coordinate in arbitrary-precision seconds
/// (UTC seconds for zoned instants; local seconds for timezone-absent instants).
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct TemporalCoordinate(bigdecimal::BigDecimal);

impl TemporalCoordinate {
    /// Shift this coordinate by an exact signed integer number of seconds.
    #[must_use]
    pub fn add_seconds(&self, seconds: i64) -> Self {
        Self((&self.0 + seconds).normalized())
    }

    /// Conservative heap + struct byte footprint for proof-verifier budgets.
    #[must_use]
    pub fn estimated_bytes(&self) -> usize {
        let (digits, _) = self.0.as_bigint_and_exponent();
        let limb_bytes = usize::try_from(digits.bits().div_ceil(8)).unwrap_or(usize::MAX);
        std::mem::size_of::<Self>().saturating_add(limb_bytes)
    }
}

/// Parse an `xsd:dateTime` / `xsd:dateTimeStamp` bound into its exact timeline
/// coordinate and timezone-presence flag.
#[must_use]
pub fn parse_temporal_bound(
    lexical: &str,
    require_timezone: bool,
) -> Option<(TemporalCoordinate, bool)> {
    if lexical.len() > 65_536 {
        return None;
    }
    let value = temporal::TemporalValue::parse(lexical, require_timezone).ok()?;
    Some((
        TemporalCoordinate(value.coordinate().normalized()),
        value.timezone_present(),
    ))
}

pub(crate) fn language_range_matches(range: &str, tag: &str) -> Option<bool> {
    let range = basic_language_range(range)?;
    if range == "*" {
        return Some(true);
    }
    let mut range_subtags = range.split('-');
    let mut tag_subtags = tag.split('-');
    if !tag_subtags
        .next()?
        .eq_ignore_ascii_case(range_subtags.next()?)
    {
        return Some(false);
    }
    // RFC 4647 section 3.3.2: unmatched non-singleton subtags may be skipped,
    // but extension/private-use singletons cannot be crossed. A matching
    // singleton can itself be consumed when it occurs in the range.
    for expected in range_subtags {
        loop {
            let Some(actual) = tag_subtags.next() else {
                return Some(false);
            };
            if actual.eq_ignore_ascii_case(expected) {
                break;
            }
            if actual.len() == 1 {
                return Some(false);
            }
        }
    }
    Some(true)
}

/// Constraining facet on a datatype.
///
/// W3C OWL 2 admits the eleven facets enumerated below. Per-datatype
/// validity (e.g. `pattern` on `xsd:integer` is meaningless) is the
/// chunk-2 checker's responsibility — the kernel just stores the
/// facet-name → bound mapping.
///
/// # Examples
///
/// ```
/// use sroiq_syntax::datatype::Facet;
/// assert_eq!(Facet::MinInclusive.iri(), "http://www.w3.org/2001/XMLSchema#minInclusive");
/// ```
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Facet {
    MinInclusive,
    MaxInclusive,
    MinExclusive,
    MaxExclusive,
    Length,
    MinLength,
    MaxLength,
    Pattern,
    TotalDigits,
    FractionDigits,
    LangRange,
}

impl Facet {
    /// Inverse of [`Self::iri`] — recognise a known facet IRI and
    /// return its `Facet`. Unknown IRIs return `None`. Used by the
    /// OFN parser to bridge `FacetRestriction` IRIs to the typed
    /// facet model.
    #[must_use]
    pub fn from_iri(iri: &str) -> Option<Self> {
        match iri {
            "http://www.w3.org/2001/XMLSchema#minInclusive" => Some(Self::MinInclusive),
            "http://www.w3.org/2001/XMLSchema#maxInclusive" => Some(Self::MaxInclusive),
            "http://www.w3.org/2001/XMLSchema#minExclusive" => Some(Self::MinExclusive),
            "http://www.w3.org/2001/XMLSchema#maxExclusive" => Some(Self::MaxExclusive),
            "http://www.w3.org/2001/XMLSchema#length" => Some(Self::Length),
            "http://www.w3.org/2001/XMLSchema#minLength" => Some(Self::MinLength),
            "http://www.w3.org/2001/XMLSchema#maxLength" => Some(Self::MaxLength),
            "http://www.w3.org/2001/XMLSchema#pattern" => Some(Self::Pattern),
            "http://www.w3.org/2001/XMLSchema#totalDigits" => Some(Self::TotalDigits),
            "http://www.w3.org/2001/XMLSchema#fractionDigits" => Some(Self::FractionDigits),
            "http://www.w3.org/1999/02/22-rdf-syntax-ns#langRange" => Some(Self::LangRange),
            _ => None,
        }
    }

    /// Resolve to the facet's full IRI.
    #[must_use]
    pub fn iri(&self) -> &'static str {
        match self {
            Self::MinInclusive => "http://www.w3.org/2001/XMLSchema#minInclusive",
            Self::MaxInclusive => "http://www.w3.org/2001/XMLSchema#maxInclusive",
            Self::MinExclusive => "http://www.w3.org/2001/XMLSchema#minExclusive",
            Self::MaxExclusive => "http://www.w3.org/2001/XMLSchema#maxExclusive",
            Self::Length => "http://www.w3.org/2001/XMLSchema#length",
            Self::MinLength => "http://www.w3.org/2001/XMLSchema#minLength",
            Self::MaxLength => "http://www.w3.org/2001/XMLSchema#maxLength",
            Self::Pattern => "http://www.w3.org/2001/XMLSchema#pattern",
            Self::TotalDigits => "http://www.w3.org/2001/XMLSchema#totalDigits",
            Self::FractionDigits => "http://www.w3.org/2001/XMLSchema#fractionDigits",
            Self::LangRange => "http://www.w3.org/1999/02/22-rdf-syntax-ns#langRange",
        }
    }
}

impl fmt::Display for Facet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.iri())
    }
}

/// A data-side range expression: the `Concept` analogue for literals.
///
/// `Datatype(Datatype)` is the bare datatype range; `Restriction` adds
/// facets; `OneOf` enumerates literal values; `Intersection` /
/// `Union` / `Complement` mirror `And` / `Or` / `Not`.
///
/// # Examples
///
/// ```
/// use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
///
/// // Numeric range [1..10] over xsd:integer.
/// let bounded = DataRange::Restriction {
///     base: Datatype::Integer,
///     facets: vec![
///         (Facet::MinInclusive, Literal::int_literal("1")),
///         (Facet::MaxInclusive, Literal::int_literal("10")),
///     ],
/// };
/// drop(bounded);
///
/// // Enumerated range {"red", "green", "blue"}.
/// let palette = DataRange::OneOf(vec![
///     Literal::string_literal("red"),
///     Literal::string_literal("green"),
///     Literal::string_literal("blue"),
/// ]);
/// drop(palette);
/// ```
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum DataRange {
    /// Bare datatype, no facets. Equivalent to `Restriction { base, facets: [] }`.
    Datatype(Datatype),
    /// Facet-restricted datatype: `base [f₁→v₁, f₂→v₂, …]`.
    Restriction {
        base: Datatype,
        facets: Vec<(Facet, Literal)>,
    },
    /// Enumerated set `{l₁, l₂, …}`.
    OneOf(Vec<Literal>),
    /// Intersection `D₁ ⊓ D₂ ⊓ …`.
    Intersection(Vec<DataRange>),
    /// Union `D₁ ⊔ D₂ ⊔ …`.
    Union(Vec<DataRange>),
    /// Complement `¬D`.
    Complement(Box<DataRange>),
}

impl DataRange {
    /// Builder: bare datatype.
    #[must_use]
    pub fn datatype(d: Datatype) -> Self {
        Self::Datatype(d)
    }

    /// Builder: facet-restricted datatype.
    #[must_use]
    pub fn restriction(base: Datatype, facets: impl IntoIterator<Item = (Facet, Literal)>) -> Self {
        Self::Restriction {
            base,
            facets: facets.into_iter().collect(),
        }
    }

    /// Builder: enumerated literal set.
    #[must_use]
    pub fn one_of(literals: impl IntoIterator<Item = Literal>) -> Self {
        Self::OneOf(literals.into_iter().collect())
    }

    /// Builder: intersection.
    #[must_use]
    pub fn intersection(it: impl IntoIterator<Item = DataRange>) -> Self {
        Self::Intersection(it.into_iter().collect())
    }

    /// Builder: union.
    #[must_use]
    pub fn union(it: impl IntoIterator<Item = DataRange>) -> Self {
        Self::Union(it.into_iter().collect())
    }

    /// Builder: complement.
    #[must_use]
    pub fn complement(d: DataRange) -> Self {
        Self::Complement(Box::new(d))
    }

    /// Recursively rewrite this range, substituting any user-defined
    /// datatype reference (`Datatype::Custom(iri)`) found in `defs`
    /// with its registered definition. Unknown custom datatypes are
    /// left unchanged so the caller can decide how to surface the
    /// error. Definitions are resolved transitively (`A = B`, `B = R`
    /// where R is built-in → `A` resolves to `R`); a guard limits
    /// recursion to 32 levels to short-circuit malformed cycles.
    #[must_use]
    pub fn resolve_user_datatypes(&self, defs: &crate::FxMap<String, DataRange>) -> DataRange {
        self.resolve_user_datatypes_with_depth(defs, 0)
    }

    fn resolve_user_datatypes_with_depth(
        &self,
        defs: &crate::FxMap<String, DataRange>,
        depth: u32,
    ) -> DataRange {
        if depth > 32 {
            return self.clone();
        }
        match self {
            Self::Datatype(Datatype::Custom(iri)) => match defs.get(iri) {
                Some(definition) => definition.resolve_user_datatypes_with_depth(defs, depth + 1),
                None => self.clone(),
            },
            Self::Datatype(_) => self.clone(),
            // OWL 2 defined datatypes have no facet space and therefore
            // cannot occur as the base of DatatypeRestriction. Keep the
            // expression unresolved so legacy callers fail closed instead of
            // interpreting an illegal restriction as an intersection.
            Self::Restriction { .. } => self.clone(),
            Self::OneOf(_) => self.clone(),
            Self::Intersection(parts) => Self::Intersection(
                parts
                    .iter()
                    .map(|p| p.resolve_user_datatypes_with_depth(defs, depth + 1))
                    .collect(),
            ),
            Self::Union(parts) => Self::Union(
                parts
                    .iter()
                    .map(|p| p.resolve_user_datatypes_with_depth(defs, depth + 1))
                    .collect(),
            ),
            Self::Complement(inner) => Self::Complement(Box::new(
                inner.resolve_user_datatypes_with_depth(defs, depth + 1),
            )),
        }
    }

    /// True iff `literal` satisfies this data range under the semantics
    /// defined by the `registry`'s checkers.
    ///
    /// # Errors
    ///
    /// Returns `Err` if a checker reports a malformed lexical form or
    /// an inapplicable facet during evaluation.
    pub fn satisfies(
        &self,
        literal: &Literal,
        registry: &CheckerRegistry,
    ) -> Result<bool, CheckerError> {
        match self {
            Self::Datatype(d) => {
                // `rdfs:Literal` is the most general datatype: every
                // typed literal is its instance regardless of the
                // declared datatype. The value-space check below
                // would otherwise reject "30"^^xsd:integer against
                // rdfs:Literal because their datatype IRIs differ.
                if matches!(d, Datatype::RdfsLiteral) {
                    return Ok(true);
                }
                Ok(value_space_lexical(literal, d, registry)?.is_some())
            }
            Self::Restriction { base, facets } => {
                let checker = registry.checker_for(base).ok_or_else(|| {
                    CheckerError::BadLexical(format!("unsupported base datatype: {base:?}"))
                })?;
                // Value-space membership in the base, with the value
                // re-expressed in a lexical the base checker parses
                // (e.g. "5"^^xsd:int against xsd:integer[≥3]).
                let Some(canonical) = value_space_lexical(literal, base, registry)? else {
                    return Ok(false);
                };
                checker.matches_facets(&canonical, facets)
            }
            Self::OneOf(literals) => {
                // OWL 2 value-equality: a literal in the set matches if it
                // denotes the same value — including ACROSS sibling
                // datatypes of one value space ("1"^^xsd:int =
                // "1"^^xsd:integer, and hex/base64 encodings of the same
                // octets). The certified identity is also the one used by
                // joint equality, maxima and keys, so membership cannot
                // disagree with relational reasoning about aliases.
                for candidate in literals {
                    match constraints::finite_value_eq(candidate, literal, registry) {
                        Ok(true) => return Ok(true),
                        Ok(false) => continue,
                        Err(error)
                            if candidate.lang.is_some()
                                || literal.lang.is_some()
                                || candidate.datatype.is_language_string()
                                || literal.datatype.is_language_string() =>
                        {
                            return Err(CheckerError::BadLexical(format!(
                                "undecided tagged-value comparison: {error:?}"
                            )));
                        }
                        // Preserve the legacy checker fallback for custom and
                        // otherwise uncertified literal families.
                        Err(_) => {}
                    }
                    if candidate.datatype == literal.datatype {
                        let checker = registry.checker_for(&candidate.datatype);
                        if let Some(c) = checker {
                            if c.value_eq(&candidate.lexical, &literal.lexical) {
                                return Ok(true);
                            }
                        } else if candidate.lexical == literal.lexical {
                            return Ok(true);
                        }
                    } else if cross_type_value_eq(candidate, literal) == Some(true) {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Self::Intersection(ranges) => {
                for r in ranges {
                    if !r.satisfies(literal, registry)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Self::Union(ranges) => {
                for r in ranges {
                    if r.satisfies(literal, registry)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Self::Complement(inner) => Ok(!inner.satisfies(literal, registry)?),
        }
    }
}

/// Data-side restriction in concept-expression position.
///
/// Mirrors the four object-property restriction shapes
/// (`SomeValuesFrom`, `AllValuesFrom`, `HasValue`, cardinality)
/// applied to a [`DataPropertyName`] and a [`DataRange`]. Phase 10
/// chunk 3 will integrate these into [`crate::concept::Concept`] —
/// chunk 1 keeps them as a standalone enum so the workspace's 200+
/// exhaustive matches over `Concept` aren't disturbed yet.
///
/// # Examples
///
/// ```
/// use sroiq_syntax::DataPropertyName;
/// use sroiq_syntax::datatype::{DataRange, DataRestriction, Datatype, Literal, Facet};
///
/// let age = DataPropertyName::from_raw(0);
/// let adult_age_range = DataRange::Restriction {
///     base: Datatype::Integer,
///     facets: vec![(Facet::MinInclusive, Literal::int_literal("18"))],
/// };
/// // ∃age.[xsd:integer minInclusive 18].
/// let adult = DataRestriction::Some {
///     property: age,
///     range: adult_age_range,
/// };
/// drop(adult);
/// ```
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum DataRestriction {
    /// `∃property.range` — at least one literal value satisfying `range`.
    Some {
        property: DataPropertyName,
        range: DataRange,
    },
    /// `∀property.range` — every literal value satisfies `range`.
    All {
        property: DataPropertyName,
        range: DataRange,
    },
    /// `property hasValue literal` — the property carries `literal`.
    HasValue {
        property: DataPropertyName,
        value: Literal,
    },
    /// `≥n property.range`.
    MinCardinality {
        n: u32,
        property: DataPropertyName,
        range: DataRange,
    },
    /// `≤n property.range`.
    MaxCardinality {
        n: u32,
        property: DataPropertyName,
        range: DataRange,
    },
    /// `=n property.range`.
    ExactCardinality {
        n: u32,
        property: DataPropertyName,
        range: DataRange,
    },
}

/// Data-side axioms. Phase 10 chunk 3 will fold these into
/// [`crate::axiom::Axiom`]; for chunk 1 they stand on their own.
///
/// # Examples
///
/// ```
/// use sroiq_syntax::{DataPropertyName, IndividualName};
/// use sroiq_syntax::datatype::{DataAxiom, Literal};
///
/// let alice = IndividualName::from_raw(0);
/// let age = DataPropertyName::from_raw(0);
/// let assertion = DataAxiom::DataPropertyAssertion {
///     property: age,
///     subject: alice,
///     value: Literal::int_literal("42"),
/// };
/// drop(assertion);
/// ```
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum DataAxiom {
    /// `(propertyAssertion property subject value)` —
    /// `property(subject, value)`.
    DataPropertyAssertion {
        property: DataPropertyName,
        subject: crate::name::IndividualName,
        value: Literal,
    },
    /// Negative variant.
    NegativeDataPropertyAssertion {
        property: DataPropertyName,
        subject: crate::name::IndividualName,
        value: Literal,
    },
    /// `domain(property) ⊑ class`.
    DataPropertyDomain {
        property: DataPropertyName,
        domain: crate::concept::Concept,
    },
    /// `range(property) ⊑ datarange`.
    DataPropertyRange {
        property: DataPropertyName,
        range: DataRange,
    },
    /// Property is functional: every subject has at most one value.
    FunctionalDataProperty(DataPropertyName),
    /// `propertyA ⊑ propertyB`.
    SubDataPropertyOf {
        sub: DataPropertyName,
        sup: DataPropertyName,
    },
    /// `propertyA ≡ propertyB ≡ …`.
    EquivalentDataProperties(Vec<DataPropertyName>),
    /// All listed properties are pairwise disjoint.
    DisjointDataProperties(Vec<DataPropertyName>),
    /// Datatype definition: `datatypeName ≡ datarange`.
    DatatypeDefinition {
        datatype: Datatype,
        definition: DataRange,
    },
}

impl DataRange {
    /// Conservative **upper bound** on the number of distinct values in
    /// this range: `Some(n)` guarantees the value space has at most `n`
    /// members (`Some(0)` ⇒ provably empty); `None` = unknown /
    /// effectively unbounded. Used by the data ∃/≥ rules to turn
    /// "witness picker failed" into a real clash when the range is
    /// provably too small — previously an unsatisfiable range like
    /// `xsd:integer[≥5 ≤3]` produced *no witness and no clash*, so an
    /// inconsistent ontology was reported consistent
    /// (EVALUATION_2026-06.md §5.2).
    ///
    /// Sound directions only: every `Some(n)` is a true upper bound
    /// (length/pattern/totalDigits facets are ignored — they can only
    /// shrink the space further).
    #[must_use]
    pub fn known_max_cardinality(&self) -> Option<u128> {
        // Symbolic integer algebra computes the final range before counting,
        // including complements, disconnected intervals and arbitrary endpoints.
        if let Ok(domain) = integer::solve_integer_range(
            self,
            &CheckerRegistry::new(),
            integer::DEFAULT_INTEGER_INTERVAL_LIMIT,
        ) {
            use bigdecimal::ToPrimitive;
            return domain.cardinality()?.to_u128();
        }
        // Dense interval algebra can prove empty and singleton rational,
        // decimal, and real ranges without sampling or rounding open bounds.
        if let Ok(domain) = dense::solve_dense_range(
            self,
            &CheckerRegistry::new(),
            dense::DEFAULT_DENSE_INTERVAL_LIMIT,
        ) && let Some(cardinality) = domain.finite_cardinality()
        {
            return Some(cardinality);
        }
        // The temporal algebra counts offset identities, not only timeline
        // coordinates: a zoned point has 1,681 values; an unzoned point one.
        // IEEE intervals likewise count both zeros and the single NaN identity.
        // Reuse the joint projection so Boolean ranges and identity holes have
        // the same meaning here and during retained witness construction.
        if let Some(cardinality) = joint::ordered_foreign_max_cardinality(self) {
            return Some(cardinality);
        }
        match self {
            Self::Datatype(d) => datatype_max_cardinality(d),
            Self::Restriction { base, facets } => {
                if !base.is_integer_family() {
                    return datatype_max_cardinality(base);
                }
                let (mut lo, mut hi) = implicit_integer_bounds(base);
                for (facet, bound) in facets {
                    let v = parse_integer_facet_bound(&bound.lexical, facet)?;
                    match facet {
                        Facet::MinInclusive | Facet::MinExclusive => {
                            lo = Some(lo.map_or(v, |m| m.max(v)));
                        }
                        Facet::MaxInclusive | Facet::MaxExclusive => {
                            hi = Some(hi.map_or(v, |m| m.min(v)));
                        }
                        // Shrinking-only facets — ignoring them keeps
                        // the bound an upper bound.
                        _ => {}
                    }
                }
                match (lo, hi) {
                    (Some(lo), Some(hi)) if lo > hi => Some(0),
                    // The full i128 interval has 2^128 values, which
                    // cannot be represented by this upper-bound API.
                    (Some(lo), Some(hi)) => hi.abs_diff(lo).checked_add(1),
                    _ => None,
                }
            }
            Self::OneOf(literals) => Some(literals.len() as u128),
            Self::Intersection(ranges) => {
                // Flatten conjunctions so D ∩ ¬D is recognized even when
                // it came from separate existential and universal axioms.
                fn flatten<'a>(range: &'a DataRange, out: &mut Vec<&'a DataRange>) {
                    if let DataRange::Intersection(parts) = range {
                        for part in parts {
                            flatten(part, out);
                        }
                    } else {
                        out.push(range);
                    }
                }
                let mut parts = Vec::new();
                for range in ranges {
                    flatten(range, &mut parts);
                }
                if parts.iter().any(|part| {
                    matches!(part,
                    Self::Complement(inner) if parts.contains(&inner.as_ref()))
                }) {
                    return Some(0);
                }
                let bases: Vec<_> = parts
                    .iter()
                    .filter_map(|part| match part {
                        Self::Datatype(base) | Self::Restriction { base, .. } => Some(base),
                        _ => None,
                    })
                    .collect();
                if bases.iter().any(|base| base.is_numeric())
                    && bases.iter().any(|base| base.is_stringlike())
                {
                    return Some(0);
                }
                parts
                    .into_iter()
                    .filter_map(Self::known_max_cardinality)
                    .min()
            }
            Self::Union(ranges) => ranges
                .iter()
                .map(Self::known_max_cardinality)
                .try_fold(0u128, |acc, n| n.map(|n| acc.saturating_add(n))),
            Self::Complement(_) => None,
        }
    }
}

/// Upper bound on a bare datatype's value-space size, where finite and
/// small enough to matter.
fn datatype_max_cardinality(d: &Datatype) -> Option<u128> {
    match d {
        Datatype::Boolean => Some(2),
        Datatype::Byte => Some(1 << 8),
        Datatype::UnsignedByte => Some(1 << 8),
        Datatype::Short => Some(1 << 16),
        Datatype::UnsignedShort => Some(1 << 16),
        Datatype::Int => Some(1 << 32),
        Datatype::UnsignedInt => Some(1 << 32),
        Datatype::Long => Some(1 << 64),
        Datatype::UnsignedLong => Some(1u128 << 64),
        _ => None,
    }
}

/// Implicit value bounds of the integer-family datatypes.
#[must_use]
pub fn implicit_integer_bounds(d: &Datatype) -> (Option<i128>, Option<i128>) {
    match d {
        Datatype::Long => (Some(i64::MIN as i128), Some(i64::MAX as i128)),
        Datatype::Int => (Some(i32::MIN as i128), Some(i32::MAX as i128)),
        Datatype::Short => (Some(i16::MIN as i128), Some(i16::MAX as i128)),
        Datatype::Byte => (Some(i8::MIN as i128), Some(i8::MAX as i128)),
        Datatype::UnsignedLong => (Some(0), Some(u64::MAX as i128)),
        Datatype::UnsignedInt => (Some(0), Some(u32::MAX as i128)),
        Datatype::UnsignedShort => (Some(0), Some(u16::MAX as i128)),
        Datatype::UnsignedByte => (Some(0), Some(u8::MAX as i128)),
        Datatype::NonNegativeInteger => (Some(0), None),
        Datatype::PositiveInteger => (Some(1), None),
        Datatype::NonPositiveInteger => (None, Some(0)),
        Datatype::NegativeInteger => (None, Some(-1)),
        _ => (None, None),
    }
}

/// Parse a min/max facet bound into the EFFECTIVE inclusive integer
/// bound for an integer-family base: exclusive bounds shift by one,
/// non-integer bounds (`minInclusive 3.5` over `xsd:integer`) round
/// toward the interior. `None` = unparseable ⇒ caller gives up
/// (`known_max_cardinality` → `None`, the sound default).
fn parse_integer_facet_bound(lexical: &str, facet: &Facet) -> Option<i128> {
    let trimmed = lexical.trim();
    let normalized = trimmed.strip_prefix('+').unwrap_or(trimmed);
    if let Ok(v) = normalized.parse::<i128>() {
        return Some(match facet {
            Facet::MinExclusive => v.checked_add(1)?,
            Facet::MaxExclusive => v.checked_sub(1)?,
            _ => v,
        });
    }
    // Non-integer numeric bound: round toward the interior of the
    // interval (min → ceil, max → floor; ex/inclusive coincide off the
    // integer grid).
    use bigdecimal::BigDecimal;
    use std::str::FromStr as _;
    let v = BigDecimal::from_str(normalized).ok()?;
    if v.is_integer() {
        let i = i128::from_str(&v.with_scale(0).to_string()).ok()?;
        return Some(match facet {
            Facet::MinExclusive => i.checked_add(1)?,
            Facet::MaxExclusive => i.checked_sub(1)?,
            _ => i,
        });
    }
    let floor = i128::from_str(
        &v.with_scale_round(0, bigdecimal::RoundingMode::Floor)
            .to_string(),
    )
    .ok()?;
    Some(match facet {
        Facet::MinInclusive | Facet::MinExclusive => floor.checked_add(1)?,
        _ => floor,
    })
}

/// If `literal`'s VALUE lies in `target`'s value space, return a lexical
/// form of that value which `target`'s checker can parse. OWL 2 datatype
/// semantics are value-based, not type-tag-based: `"5"^^xsd:int` IS in
/// `xsd:integer`'s value space (the pre-fix exact-type comparison
/// rejected it → false `ClashKind::Datatype` inconsistencies;
/// EVALUATION_2026-06.md §5.1).
///
/// Covered cross-type memberships:
/// - within the decimal family (integer types ↔ `xsd:decimal`), bounds
///   enforced by the target checker, integrality enforced for integer
///   targets;
/// - decimal family ⊆ `owl:rational` ⊆ `owl:real`;
/// - string-family derivation (`xsd:token` value ⊆ `xsd:string`, …);
/// - `xsd:dateTimeStamp` ⊆ `xsd:dateTime`.
///
/// `None` = not a member (or membership not decidable here, which
/// callers treat as non-membership — the pre-fix behaviour).
fn value_space_lexical(
    literal: &Literal,
    target: &Datatype,
    registry: &CheckerRegistry,
) -> Result<Option<String>, CheckerError> {
    if *target == Datatype::PlainLiteral {
        let key = constraints::certified_value_key(literal, registry).map_err(|error| {
            CheckerError::BadLexical(format!("uncertified plain-literal membership: {error:?}"))
        })?;
        return Ok(match key {
            constraints::CertifiedValueKey::String(value) => Some(format!("{value}@")),
            constraints::CertifiedValueKey::Language(value, tag) => Some(format!("{value}@{tag}")),
            _ => None,
        });
    }
    if literal.datatype == Datatype::PlainLiteral {
        let canonical = registry.canonicalize_literal(literal);
        if canonical.datatype == Datatype::PlainLiteral {
            return Err(CheckerError::BadLexical(literal.lexical.clone()));
        }
        return value_space_lexical(&canonical, target, registry);
    }
    if literal.lang.is_some()
        || literal.datatype.is_language_string()
        || target.is_language_string()
    {
        constraints::finite_value_eq(literal, literal, registry).map_err(|error| {
            CheckerError::BadLexical(format!("uncertified tagged-value membership: {error:?}"))
        })?;
        if target.is_language_string() {
            return Ok(literal
                .datatype
                .is_language_string()
                .then(|| literal.lexical.clone()));
        }
        if target.is_rational_family()
            || target.is_stringlike()
            || matches!(
                target,
                Datatype::OwlReal
                    | Datatype::Boolean
                    | Datatype::Float
                    | Datatype::Double
                    | Datatype::DateTime
                    | Datatype::DateTimeStamp
                    | Datatype::AnyUri
                    | Datatype::HexBinary
                    | Datatype::Base64Binary
                    | Datatype::XmlLiteral
            )
        {
            return Ok(None);
        }
        return Err(CheckerError::BadLexical(
            "unsupported tagged-value target datatype".into(),
        ));
    }
    let target_checker = registry
        .checker_for(target)
        .ok_or_else(|| CheckerError::BadLexical(format!("unsupported datatype: {target:?}")))?;

    // Same datatype: plain lexical validity (pre-fix fast path).
    if literal.datatype == *target {
        return Ok(target_checker
            .is_valid_lexical(&literal.lexical)
            .then(|| literal.lexical.clone()));
    }

    // The literal must be well-formed for its OWN datatype before any
    // value-space reasoning applies.
    let source_valid = registry
        .checker_for(&literal.datatype)
        .is_some_and(|c| c.is_valid_lexical(&literal.lexical));
    if !source_valid {
        return Ok(None);
    }

    let source = &literal.datatype;
    // Integer-family source: the integer lexical is directly parseable
    // by every decimal-family / rational / real checker; integer
    // targets enforce their bounds via is_valid_lexical.
    if source.is_integer_family()
        && (target.is_decimal_family()
            || matches!(target, Datatype::OwlRational | Datatype::OwlReal))
    {
        return Ok(target_checker
            .is_valid_lexical(&literal.lexical)
            .then(|| literal.lexical.clone()));
    }
    // Decimal source against an integer target: member iff the value is
    // integral (and in the target's bounds); re-express as an integer
    // lexical for the target checker.
    if matches!(source, Datatype::Decimal) && target.is_integer_family() {
        use bigdecimal::BigDecimal;
        use std::str::FromStr as _;
        let Ok(v) = BigDecimal::from_str(literal.lexical.trim()) else {
            return Ok(None);
        };
        if !v.is_integer() {
            return Ok(None);
        }
        let canonical = v.with_scale(0).to_string();
        return Ok(target_checker
            .is_valid_lexical(&canonical)
            .then_some(canonical));
    }
    // A rational belongs to decimal exactly when its reduced denominator
    // has only factors 2 and 5; integer targets additionally require integrality.
    if matches!(source, Datatype::OwlRational) && target.is_decimal_family() {
        let Some(value) = rational::decimal(&literal.lexical) else {
            return Ok(None);
        };
        let canonical = if target.is_integer_family() {
            if !value.is_integer() {
                return Ok(None);
            }
            value.with_scale(0).to_string()
        } else {
            value.normalized().to_string()
        };
        return Ok(target_checker
            .is_valid_lexical(&canonical)
            .then_some(canonical));
    }
    // Decimal ⊆ rational ⊆ real. The rational checker parses fraction
    // spelling, so preserve the exact value while changing its lexical form.
    if matches!(source, Datatype::Decimal) && matches!(target, Datatype::OwlRational) {
        let Some(value) = rational::ExactRational::from_decimal_lexical(&literal.lexical) else {
            return Ok(None);
        };
        return Ok(Some(value.fraction_lexical()));
    }
    if matches!(source, Datatype::Decimal) && matches!(target, Datatype::OwlReal) {
        return Ok(Some(literal.lexical.clone()));
    }
    if matches!(source, Datatype::OwlRational) && matches!(target, Datatype::OwlReal) {
        return Ok(Some(literal.lexical.clone()));
    }
    // All seven XSD string datatypes share the string carrier. Membership in
    // a derived value space depends on the value's character sequence, not
    // the datatype tag that introduced it. Thus "name"^^xsd:string belongs
    // to xsd:NCName, while ":name"^^xsd:Name does not.
    if string::is_xsd_string_datatype(source) && string::is_xsd_string_datatype(target) {
        return Ok(target_checker
            .is_valid_lexical(&literal.lexical)
            .then(|| literal.lexical.clone()));
    }
    // dateTimeStamp is dateTime-with-required-timezone.
    if matches!(source, Datatype::DateTimeStamp) && matches!(target, Datatype::DateTime) {
        return Ok(Some(literal.lexical.clone()));
    }
    // A timezone-bearing dateTime literal denotes a value in the narrower
    // dateTimeStamp space even when its source datatype is xsd:dateTime.
    if matches!(source, Datatype::DateTime) && matches!(target, Datatype::DateTimeStamp) {
        return Ok(target_checker
            .is_valid_lexical(&literal.lexical)
            .then(|| literal.lexical.clone()));
    }
    // OWL 2 assigns hexBinary and base64Binary disjoint value spaces.
    // Equal decoded octets do not establish cross-datatype membership.
    Ok(None)
}

/// Value equality across *different* datatype tags, where decidable:
/// `Some(eq)` for the exactly representable part of the real value space,
/// including decimal-family aliases, fractional `owl:rational` values, and
/// decimal `owl:real` lexicals. Fractions are reduced; no rounded decimal
/// approximation is used.
/// `None` when the pair is not comparable here (callers fall back to
/// treating them as distinct — the pre-fix behaviour). Used by `OneOf`
/// matching and the data-≤ cardinality dedup (which previously counted
/// equal values of sibling types as two — false `≤n` clashes).
#[must_use]
pub fn cross_type_value_eq(a: &Literal, b: &Literal) -> Option<bool> {
    let exact = |literal: &Literal| {
        if literal.lang.is_some() {
            return None;
        }
        match literal.datatype {
            Datatype::OwlRational => {
                rational::ExactRational::from_fraction_lexical(&literal.lexical)
            }
            Datatype::OwlReal => rational::ExactRational::from_decimal_lexical(&literal.lexical),
            _ if literal.datatype.is_decimal_family() => {
                rational::ExactRational::from_decimal_lexical(&literal.lexical)
            }
            _ => None,
        }
    };
    Some(exact(a)? == exact(b)?)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn datatype_iri_round_trips_for_known_xsd_types() {
        for d in [
            Datatype::String,
            Datatype::Integer,
            Datatype::Long,
            Datatype::Decimal,
            Datatype::DateTime,
            Datatype::Boolean,
            Datatype::AnyUri,
        ] {
            assert!(d.iri().starts_with("http://"), "{d:?}: iri = {}", d.iri());
        }
    }

    #[test]
    fn custom_datatype_roundtrips_iri_string() {
        let custom = Datatype::Custom("http://example.org/MyType".into());
        assert_eq!(custom.iri(), "http://example.org/MyType");
    }

    #[test]
    fn is_numeric_recognises_integer_family() {
        assert!(Datatype::Integer.is_numeric());
        assert!(Datatype::Long.is_numeric());
        assert!(Datatype::Decimal.is_numeric());
        assert!(Datatype::Double.is_numeric());
        assert!(!Datatype::String.is_numeric());
        assert!(!Datatype::DateTime.is_numeric());
    }

    #[test]
    fn is_stringlike_recognises_string_family() {
        assert!(Datatype::String.is_stringlike());
        assert!(Datatype::Token.is_stringlike());
        assert!(Datatype::Language.is_stringlike());
        assert!(!Datatype::Integer.is_stringlike());
    }

    #[test]
    fn literal_constructors_set_the_right_datatype() {
        assert_eq!(Literal::int_literal("1").datatype, Datatype::Integer);
        assert_eq!(Literal::string_literal("hi").datatype, Datatype::String);
        let typed = Literal::typed("v", Datatype::AnyUri);
        assert_eq!(typed.datatype, Datatype::AnyUri);
        assert!(typed.lang.is_none());
    }

    #[test]
    fn literal_with_lang_carries_lang() {
        let l = Literal::string_literal("hello").with_lang("en");
        assert_eq!(l.lang.as_deref(), Some("en"));
    }

    #[test]
    fn data_range_intersection_constructor_collects() {
        let r = DataRange::intersection([
            DataRange::datatype(Datatype::Integer),
            DataRange::restriction(
                Datatype::Integer,
                [(Facet::MinInclusive, Literal::int_literal("0"))],
            ),
        ]);
        match r {
            DataRange::Intersection(parts) => assert_eq!(parts.len(), 2),
            other => panic!("expected Intersection, got {other:?}"),
        }
    }

    #[test]
    fn facet_iri_matches_xsd_namespace() {
        for f in [
            Facet::MinInclusive,
            Facet::MaxInclusive,
            Facet::Length,
            Facet::Pattern,
        ] {
            assert!(f.iri().starts_with("http://"), "{f:?}: iri = {}", f.iri());
        }
    }

    #[test]
    fn data_axiom_assertion_roundtrips() {
        let alice = crate::name::IndividualName::from_raw(0);
        let age = DataPropertyName::from_raw(0);
        let ax = DataAxiom::DataPropertyAssertion {
            property: age,
            subject: alice,
            value: Literal::int_literal("42"),
        };
        match ax {
            DataAxiom::DataPropertyAssertion {
                property,
                subject,
                value,
            } => {
                assert_eq!(property, age);
                assert_eq!(subject, alice);
                assert_eq!(value.lexical, "42");
                assert_eq!(value.datatype, Datatype::Integer);
            }
            _ => panic!("wrong variant"),
        }
    }

    #[test]
    fn data_restriction_some_carries_property_and_range() {
        let age = DataPropertyName::from_raw(7);
        let r = DataRestriction::Some {
            property: age,
            range: DataRange::datatype(Datatype::Integer),
        };
        match r {
            DataRestriction::Some { property, range } => {
                assert_eq!(property, age);
                assert!(matches!(range, DataRange::Datatype(Datatype::Integer)));
            }
            _ => panic!("wrong variant"),
        }
    }
}
