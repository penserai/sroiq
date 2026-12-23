//! Exact finite concrete domains, kept symbolic until the tableau chooses
//! a value. An error means undecided, never an empty domain.
//!
//! The certified fragment covers exact rational/decimal enumerations, booleans,
//! the XSD string family and language-tagged values, small integer intervals,
//! and Boolean range operations with a finite cover. Integer interval algebra reduces wide
//! ranges before enumeration. Other datatypes/facets retain the
//! reasoner's conservative fallback. This is deliberately separate from
//! heuristic witness generation: only an exhaustive domain can justify
//! refuting every possible value.

use super::checker::{
    Base64BinaryChecker, BooleanChecker, DateTimeChecker, DoubleChecker, FloatChecker,
    HexBinaryChecker,
};
use super::rational::ExactRational;
use super::{CheckerError, CheckerRegistry, DataRange, Datatype, Facet, Literal};

/// Canonical identity of a value in the certified concrete-domain fragment.
///
/// This is deliberately independent of literal spelling and, where OWL value
/// spaces overlap, independent of the source datatype. It is shared by finite
/// covers and persistent relational domains so equality, disequality, keys and
/// qualified cardinalities cannot disagree about aliases.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum CertifiedValueKey {
    Numeric(ExactRational),
    Boolean(bool),
    String(String),
    Language(String, String),
    Float(u32),
    Double(u64),
    DateTime(super::temporal::TemporalValue),
    AnyUri(String),
    HexBinary(Vec<u8>),
    Base64Binary(Vec<u8>),
    XmlLiteral(String),
    RdfsLiteral(String),
}

/// Bound memory and the fan-out of one tableau choice. Larger domains are
/// undecided by this solver; the overall tableau also has work budgets.
pub const DEFAULT_FINITE_DOMAIN_LIMIT: usize = 256;
const MAX_RANGE_DEPTH: usize = 64;

/// Why this solver could not certify an exhaustive domain.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FiniteDomainUnknown {
    Unbounded,
    ValueLimit,
    DepthLimit,
    UnsupportedDatatype(Datatype),
    UnsupportedFacet(Facet),
    InvalidLiteral(Literal),
    IntegerRepresentation,
    Integer(super::integer::IntegerDomainUnknown),
    Dense(super::dense::DenseDomainUnknown),
    Checker(CheckerError),
}

/// Exactly one representative per value, with no unexamined alternatives.
/// An empty vector is a proof of emptiness, not a failed witness search.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FiniteDomain {
    values: Vec<Literal>,
}

impl FiniteDomain {
    #[must_use]
    pub fn values(&self) -> &[Literal] {
        &self.values
    }
}

std::thread_local! {
    static FINITE_RANGE_CACHE: std::cell::RefCell<
        crate::FxMap<(DataRange, usize), Result<FiniteDomain, FiniteDomainUnknown>>,
    > = std::cell::RefCell::new(crate::FxMap::default());
}

/// Solve membership and equality jointly over an exhaustive finite cover.
/// Intersections combine integer bounds even when no individual conjunct
/// is finite; unions require every operand to have a finite cover.
///
/// # Errors
/// Returns an explicit undecided reason for unsupported semantics or when
/// the cover exceeds `limit`. No partial domain is returned on exhaustion.
pub fn solve_finite_range(
    range: &DataRange,
    registry: &CheckerRegistry,
    limit: usize,
) -> Result<FiniteDomain, FiniteDomainUnknown> {
    let key = (range.clone(), limit);
    if let Some(cached) = FINITE_RANGE_CACHE.with(|cache| cache.borrow().get(&key).cloned()) {
        return cached;
    }
    let result = solve_finite_range_uncached(range, registry, limit);
    FINITE_RANGE_CACHE.with(|cache| {
        let mut map = cache.borrow_mut();
        if map.len() >= 2_048 {
            map.clear();
        }
        map.insert(key, result.clone());
    });
    result
}

fn solve_finite_range_uncached(
    range: &DataRange,
    registry: &CheckerRegistry,
    limit: usize,
) -> Result<FiniteDomain, FiniteDomainUnknown> {
    // Reduce integer ranges symbolically before applying the value budget.
    // This can enumerate a tiny difference of arbitrarily large intervals.
    if let Ok(domain) = super::integer::solve_integer_range(
        range,
        registry,
        super::integer::DEFAULT_INTEGER_INTERVAL_LIMIT,
    ) {
        return domain
            .enumerate(limit)
            .map(|values| FiniteDomain { values })
            .map_err(|error| match error {
                super::integer::IntegerDomainUnknown::Unbounded => FiniteDomainUnknown::Unbounded,
                super::integer::IntegerDomainUnknown::ValueLimit => FiniteDomainUnknown::ValueLimit,
                other => FiniteDomainUnknown::Integer(other),
            });
    }
    certify_range(range, registry, 0)?;
    let mut values = match cover(range, registry, limit) {
        Ok(values) => values,
        Err(cover_error) => {
            // Boolean combinations of dense intervals can collapse to
            // isolated points even when no operand supplies a finite cover.
            // Prefer an ordinary cover when present so OneOf retains its
            // source literal representatives.
            let Ok(domain) = super::dense::solve_dense_range(
                range,
                registry,
                super::dense::DEFAULT_DENSE_INTERVAL_LIMIT,
            ) else {
                return Err(cover_error);
            };
            if domain.finite_cardinality().is_none() {
                return Err(cover_error);
            }
            domain.enumerate(limit).map_err(|error| match error {
                super::dense::DenseDomainUnknown::ValueLimit => FiniteDomainUnknown::ValueLimit,
                super::dense::DenseDomainUnknown::InfiniteDomain => FiniteDomainUnknown::Unbounded,
                other => FiniteDomainUnknown::Dense(other),
            })?
        }
    };
    let mut retained = Vec::new();
    for value in values.drain(..) {
        if range
            .satisfies(&value, registry)
            .map_err(FiniteDomainUnknown::Checker)?
        {
            insert_value(&mut retained, value, registry, limit)?;
        }
    }
    Ok(FiniteDomain { values: retained })
}

/// Decide inclusion between two supported character-datatype restrictions by
/// asking the exact bounded regular-language algebra whether
/// `from ∩ complement(to)` has a witness.
///
/// This covers the XSD string family, `rdf:PlainLiteral`, and `xsd:anyURI`,
/// including built-in lexical languages, length facets, pattern conjunctions,
/// and language-range facets. The caller supplies the maximum bytes permitted
/// for a counterexample lexical. Product-state and lexical limits are reported
/// as undecided rather than being interpreted as inclusion.
///
/// # Errors
/// Returns an explicit unknown reason when either restriction is outside the
/// supported character carriers or the bounded product cannot finish.
pub fn character_restriction_subset(
    from_base: &Datatype,
    from_facets: &[(Facet, Literal)],
    to_base: &Datatype,
    to_facets: &[(Facet, Literal)],
    byte_budget: usize,
) -> Result<bool, FiniteDomainUnknown> {
    let supported = |datatype: &Datatype| {
        super::string::is_xsd_string_datatype(datatype)
            || matches!(datatype, Datatype::PlainLiteral | Datatype::AnyUri)
    };
    if !supported(from_base) {
        return Err(FiniteDomainUnknown::UnsupportedDatatype(from_base.clone()));
    }
    if !supported(to_base) {
        return Err(FiniteDomainUnknown::UnsupportedDatatype(to_base.clone()));
    }
    let from = super::foreign::ForeignDomain::restriction(from_base, from_facets)?
        .ok_or_else(|| FiniteDomainUnknown::UnsupportedDatatype(from_base.clone()))?;
    let to = super::foreign::ForeignDomain::restriction(to_base, to_facets)?
        .ok_or_else(|| FiniteDomainUnknown::UnsupportedDatatype(to_base.clone()))?;
    let outside = from.intersection(&to.complement()?)?;
    Ok(outside
        .candidate_values(1, byte_budget, &CheckerRegistry::new())?
        .is_empty())
}

/// Decidable value equality in the certified fragment, including integer
/// subtype/decimal/rational overlap and lexical aliases. Different supported value
/// families are disjoint. Unsupported comparability is an error, not false.
///
/// # Errors
/// Returns undecided if either literal is outside the certified fragment.
pub fn finite_value_eq(
    a: &Literal,
    b: &Literal,
    registry: &CheckerRegistry,
) -> Result<bool, FiniteDomainUnknown> {
    Ok(certified_value_key(a, registry)? == certified_value_key(b, registry)?)
}

pub(super) fn certified_value_key(
    value: &Literal,
    registry: &CheckerRegistry,
) -> Result<CertifiedValueKey, FiniteDomainUnknown> {
    certify_literal(value, registry)?;
    if value.datatype.is_language_string() {
        return Ok(CertifiedValueKey::Language(
            value.lexical.clone(),
            value
                .lang
                .as_deref()
                .expect("certified language literal has a tag")
                .to_ascii_lowercase(),
        ));
    }
    if value.datatype == Datatype::PlainLiteral {
        let (lexical, tag) = super::plain_literal_parts(&value.lexical)
            .ok_or_else(|| FiniteDomainUnknown::InvalidLiteral(value.clone()))?;
        return Ok(match tag {
            Some(tag) => CertifiedValueKey::Language(lexical.to_owned(), tag.to_ascii_lowercase()),
            None => CertifiedValueKey::String(lexical.to_owned()),
        });
    }
    if value.datatype.is_rational_family() || value.datatype == Datatype::OwlReal {
        let exact = match value.datatype {
            Datatype::OwlRational => ExactRational::from_fraction_lexical(&value.lexical),
            _ => ExactRational::from_decimal_lexical(&value.lexical),
        }
        .ok_or(FiniteDomainUnknown::IntegerRepresentation)?;
        return Ok(CertifiedValueKey::Numeric(exact));
    }
    let key = match value.datatype {
        Datatype::Boolean => CertifiedValueKey::Boolean(
            BooleanChecker::parse(&value.lexical)
                .ok_or_else(|| FiniteDomainUnknown::InvalidLiteral(value.clone()))?,
        ),
        Datatype::String
        | Datatype::NormalizedString
        | Datatype::Token
        | Datatype::Name
        | Datatype::NcName
        | Datatype::NmToken
        | Datatype::Language => CertifiedValueKey::String(value.lexical.clone()),
        Datatype::Float => {
            let parsed = FloatChecker::parse_value(&value.lexical)
                .map_err(|_| FiniteDomainUnknown::InvalidLiteral(value.clone()))?;
            let bits = if parsed.is_nan() {
                f32::NAN.to_bits()
            } else {
                parsed.to_bits()
            };
            CertifiedValueKey::Float(bits)
        }
        Datatype::Double => {
            let parsed = DoubleChecker::parse_value(&value.lexical)
                .map_err(|_| FiniteDomainUnknown::InvalidLiteral(value.clone()))?;
            let bits = if parsed.is_nan() {
                f64::NAN.to_bits()
            } else {
                parsed.to_bits()
            };
            CertifiedValueKey::Double(bits)
        }
        Datatype::DateTime => CertifiedValueKey::DateTime(
            DateTimeChecker::new()
                .parse_value(&value.lexical)
                .map_err(|_| FiniteDomainUnknown::InvalidLiteral(value.clone()))?,
        ),
        Datatype::DateTimeStamp => CertifiedValueKey::DateTime(
            DateTimeChecker::new_dt_stamp()
                .parse_value(&value.lexical)
                .map_err(|_| FiniteDomainUnknown::InvalidLiteral(value.clone()))?,
        ),
        Datatype::AnyUri => CertifiedValueKey::AnyUri(value.lexical.clone()),
        Datatype::HexBinary => CertifiedValueKey::HexBinary(
            HexBinaryChecker::value_decode(&value.lexical)
                .ok_or_else(|| FiniteDomainUnknown::InvalidLiteral(value.clone()))?,
        ),
        Datatype::Base64Binary => CertifiedValueKey::Base64Binary(
            Base64BinaryChecker::value_decode(&value.lexical)
                .ok_or_else(|| FiniteDomainUnknown::InvalidLiteral(value.clone()))?,
        ),
        Datatype::XmlLiteral => {
            CertifiedValueKey::XmlLiteral(registry.canonicalize_value(value).lexical)
        }
        Datatype::RdfsLiteral => CertifiedValueKey::RdfsLiteral(value.lexical.clone()),
        _ => {
            return Err(FiniteDomainUnknown::UnsupportedDatatype(
                value.datatype.clone(),
            ));
        }
    };
    Ok(key)
}

fn certify_literal(value: &Literal, registry: &CheckerRegistry) -> Result<(), FiniteDomainUnknown> {
    if value.datatype.is_language_string() {
        return if value.is_valid_language_string() {
            Ok(())
        } else {
            Err(FiniteDomainUnknown::InvalidLiteral(value.clone()))
        };
    }
    if value.datatype == Datatype::PlainLiteral {
        return if value.lang.is_none() && super::plain_literal_parts(&value.lexical).is_some() {
            Ok(())
        } else {
            Err(FiniteDomainUnknown::InvalidLiteral(value.clone()))
        };
    }
    let datatype = &value.datatype;
    if !(datatype.is_rational_family()
        || matches!(datatype, Datatype::OwlReal)
        || (datatype.is_stringlike() && *datatype != Datatype::PlainLiteral)
        || matches!(
            datatype,
            Datatype::Boolean
                | Datatype::Float
                | Datatype::Double
                | Datatype::DateTime
                | Datatype::DateTimeStamp
                | Datatype::AnyUri
                | Datatype::HexBinary
                | Datatype::Base64Binary
                | Datatype::XmlLiteral
                | Datatype::RdfsLiteral
        ))
    {
        return Err(FiniteDomainUnknown::UnsupportedDatatype(datatype.clone()));
    }
    if value.lang.is_some()
        || !registry
            .checker_for(datatype)
            .is_some_and(|checker| checker.is_valid_lexical(&value.lexical))
    {
        return Err(FiniteDomainUnknown::InvalidLiteral(value.clone()));
    }
    Ok(())
}

fn certify_datatype(datatype: &Datatype) -> Result<(), FiniteDomainUnknown> {
    if datatype.is_rational_family()
        || matches!(datatype, Datatype::OwlReal)
        || datatype.is_language_string()
        || matches!(datatype, Datatype::PlainLiteral)
        || (datatype.is_stringlike() && *datatype != Datatype::PlainLiteral)
        || matches!(
            datatype,
            Datatype::Boolean
                | Datatype::RdfsLiteral
                | Datatype::Float
                | Datatype::Double
                | Datatype::DateTime
                | Datatype::DateTimeStamp
                | Datatype::AnyUri
                | Datatype::HexBinary
                | Datatype::Base64Binary
        )
    {
        Ok(())
    } else {
        Err(FiniteDomainUnknown::UnsupportedDatatype(datatype.clone()))
    }
}

fn certify_range(
    range: &DataRange,
    registry: &CheckerRegistry,
    depth: usize,
) -> Result<(), FiniteDomainUnknown> {
    if depth > MAX_RANGE_DEPTH {
        return Err(FiniteDomainUnknown::DepthLimit);
    }
    match range {
        DataRange::Datatype(datatype) => certify_datatype(datatype),
        DataRange::Restriction { base, facets } => {
            if matches!(base, Datatype::DateTime | Datatype::DateTimeStamp) {
                return super::temporal_domain::TemporalDomain::restriction(base, facets)
                    .map(|_| ());
            }
            certify_datatype(base)?;
            for (facet, bound) in facets {
                certify_literal(bound, registry)?;
                let supported = match facet {
                    Facet::MinInclusive
                    | Facet::MinExclusive
                    | Facet::MaxInclusive
                    | Facet::MaxExclusive => {
                        (base.is_integer_family() && bound.datatype.is_integer_family())
                            || (*base == Datatype::Decimal && bound.datatype.is_decimal_family())
                            || (*base == Datatype::OwlRational
                                && bound.datatype.is_rational_family())
                            || (*base == Datatype::OwlReal
                                && (bound.datatype.is_rational_family()
                                    || bound.datatype == Datatype::OwlReal))
                    }
                    Facet::Length | Facet::MinLength | Facet::MaxLength => {
                        (super::string::is_xsd_string_datatype(base)
                            || *base == Datatype::PlainLiteral)
                            && bound.datatype.is_integer_family()
                            && bound.lexical.parse::<u64>().is_ok()
                    }
                    Facet::Pattern => {
                        (super::string::is_xsd_string_datatype(base)
                            || *base == Datatype::PlainLiteral)
                            && super::string::is_xsd_string_datatype(&bound.datatype)
                    }
                    Facet::LangRange => {
                        *base == Datatype::PlainLiteral
                            && super::string::is_xsd_string_datatype(&bound.datatype)
                            && super::basic_language_range(&bound.lexical).is_some()
                    }
                    _ => false,
                };
                if !supported {
                    return Err(FiniteDomainUnknown::UnsupportedFacet(*facet));
                }
            }
            Ok(())
        }
        DataRange::OneOf(values) => {
            for value in values {
                certify_literal(value, registry)?;
            }
            Ok(())
        }
        DataRange::Intersection(parts) | DataRange::Union(parts) => {
            for part in parts {
                certify_range(part, registry, depth + 1)?;
            }
            Ok(())
        }
        DataRange::Complement(inner) => certify_range(inner, registry, depth + 1),
    }
}

fn insert_value(
    values: &mut Vec<Literal>,
    value: Literal,
    registry: &CheckerRegistry,
    limit: usize,
) -> Result<(), FiniteDomainUnknown> {
    for existing in values.iter() {
        if finite_value_eq(existing, &value, registry)? {
            return Ok(());
        }
    }
    if values.len() >= limit {
        return Err(FiniteDomainUnknown::ValueLimit);
    }
    values.push(registry.canonicalize_literal(&value));
    Ok(())
}

fn cover(
    range: &DataRange,
    registry: &CheckerRegistry,
    limit: usize,
) -> Result<Vec<Literal>, FiniteDomainUnknown> {
    match range {
        DataRange::OneOf(values) => {
            let mut out = Vec::new();
            for value in values {
                insert_value(&mut out, value.clone(), registry, limit)?;
            }
            Ok(out)
        }
        DataRange::Datatype(Datatype::Boolean)
        | DataRange::Restriction {
            base: Datatype::Boolean,
            ..
        } => {
            if limit < 2 {
                return Err(FiniteDomainUnknown::ValueLimit);
            }
            Ok(vec![
                Literal::typed("false", Datatype::Boolean),
                Literal::typed("true", Datatype::Boolean),
            ])
        }
        DataRange::Intersection(parts) => {
            let mut smallest: Option<Vec<Literal>> = None;
            let mut unknown = FiniteDomainUnknown::Unbounded;
            for part in parts {
                match cover(part, registry, limit) {
                    Ok(values) if smallest.as_ref().is_none_or(|old| values.len() < old.len()) => {
                        smallest = Some(values);
                    }
                    Ok(_) => {}
                    Err(error) => unknown = error,
                }
            }
            match integer_cover(range, limit) {
                Ok(values) if smallest.as_ref().is_none_or(|old| values.len() < old.len()) => {
                    smallest = Some(values);
                }
                Ok(_) => {}
                Err(error) if smallest.is_none() => unknown = error,
                Err(_) => {}
            }
            smallest.ok_or(unknown)
        }
        DataRange::Union(parts) => {
            let mut out = Vec::new();
            for part in parts {
                // Filter each operand before union so a small result does
                // not exceed the limit just because covers overlap.
                for value in cover(part, registry, limit)? {
                    if part
                        .satisfies(&value, registry)
                        .map_err(FiniteDomainUnknown::Checker)?
                    {
                        insert_value(&mut out, value, registry, limit)?;
                    }
                }
            }
            Ok(out)
        }
        DataRange::Complement(inner) => match inner.as_ref() {
            DataRange::Complement(positive) => cover(positive, registry, limit),
            _ => Err(FiniteDomainUnknown::Unbounded),
        },
        _ => integer_cover(range, limit),
    }
}

fn integer_cover(range: &DataRange, limit: usize) -> Result<Vec<Literal>, FiniteDomainUnknown> {
    let mut bounds = (None, None);
    collect_integer_bounds(range, &mut bounds)?;
    let (Some(lo), Some(hi)) = bounds else {
        return Err(FiniteDomainUnknown::Unbounded);
    };
    if lo > hi {
        return Ok(Vec::new());
    }
    let Some(size) = hi.abs_diff(lo).checked_add(1) else {
        return Err(FiniteDomainUnknown::ValueLimit);
    };
    if size > limit as u128 {
        return Err(FiniteDomainUnknown::ValueLimit);
    }
    Ok((lo..=hi)
        .map(|value| Literal::int_literal(value.to_string()))
        .collect())
}

fn collect_integer_bounds(
    range: &DataRange,
    bounds: &mut (Option<i128>, Option<i128>),
) -> Result<(), FiniteDomainUnknown> {
    let (base, facets): (&Datatype, &[(Facet, Literal)]) = match range {
        DataRange::Intersection(parts) => {
            for part in parts {
                collect_integer_bounds(part, bounds)?;
            }
            return Ok(());
        }
        DataRange::Datatype(base) if base.is_integer_family() => (base, &[]),
        DataRange::Restriction { base, facets } if base.is_integer_family() => (base, facets),
        _ => return Ok(()),
    };
    let (mut lo, mut hi) = super::implicit_integer_bounds(base);
    for (facet, value) in facets {
        let bound = super::parse_integer_facet_bound(&value.lexical, facet)
            .ok_or(FiniteDomainUnknown::IntegerRepresentation)?;
        match facet {
            Facet::MinInclusive | Facet::MinExclusive => {
                lo = Some(lo.map_or(bound, |old| old.max(bound)))
            }
            Facet::MaxInclusive | Facet::MaxExclusive => {
                hi = Some(hi.map_or(bound, |old| old.min(bound)))
            }
            _ => return Err(FiniteDomainUnknown::UnsupportedFacet(*facet)),
        }
    }
    if let Some(lo) = lo {
        bounds.0 = Some(bounds.0.map_or(lo, |old| old.max(lo)));
    }
    if let Some(hi) = hi {
        bounds.1 = Some(bounds.1.map_or(hi, |old| old.min(hi)));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finite_one_of_filters_float_infinity_out_of_owl_real() {
        let range = DataRange::Intersection(vec![
            DataRange::OneOf(vec![
                Literal::typed("-INF", Datatype::Float),
                Literal::typed("-0", Datatype::Integer),
            ]),
            DataRange::Datatype(Datatype::OwlReal),
        ]);
        let domain = solve_finite_range(&range, &CheckerRegistry::new(), 16).unwrap();
        assert_eq!(domain.values(), &[Literal::typed("0", Datatype::Integer)]);
    }

    #[test]
    fn plain_literal_lexicals_share_string_and_language_value_identity() {
        let registry = CheckerRegistry::new();
        let language = Datatype::from_iri("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString");
        assert_eq!(
            finite_value_eq(
                &Literal::typed("hello@", Datatype::PlainLiteral),
                &Literal::string_literal("hello"),
                &registry,
            ),
            Ok(true)
        );
        assert_eq!(
            finite_value_eq(
                &Literal::typed("hello@EN", Datatype::PlainLiteral),
                &Literal::typed("hello", language).with_lang("en"),
                &registry,
            ),
            Ok(true)
        );
        assert!(
            finite_value_eq(
                &Literal::typed("hello", Datatype::PlainLiteral),
                &Literal::string_literal("hello"),
                &registry,
            )
            .is_err()
        );
    }

    #[test]
    fn lang_range_uses_extended_filtering_and_excludes_untagged_strings() {
        let registry = CheckerRegistry::new();
        let range = DataRange::restriction(
            Datatype::PlainLiteral,
            [(Facet::LangRange, Literal::string_literal("de-DE"))],
        );
        let tagged = |tag: &str| {
            Literal::typed(
                "abc",
                Datatype::from_iri("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"),
            )
            .with_lang(tag)
        };
        for tag in ["de-DE", "de-de-1996", "de-latn-de", "de-Latn-DE-1996"] {
            assert!(range.satisfies(&tagged(tag), &registry).unwrap(), "{tag}");
        }
        for tag in ["de-deva", "de-x-de", "de-a-de", "en"] {
            assert!(!range.satisfies(&tagged(tag), &registry).unwrap(), "{tag}");
        }
        assert!(
            !range
                .satisfies(&Literal::string_literal("abc"), &registry)
                .unwrap()
        );
    }

    #[test]
    fn bounded_character_restriction_inclusion_uses_language_products() {
        let pattern = |value: &str| (Facet::Pattern, Literal::string_literal(value));
        let length = |value: u64| {
            (
                Facet::Length,
                Literal::typed(value.to_string(), Datatype::NonNegativeInteger),
            )
        };
        let budget = 1024 * 1024;

        assert_eq!(
            character_restriction_subset(
                &Datatype::String,
                &[pattern("cal[0-9]{3}")],
                &Datatype::String,
                &[pattern(r"\i\c*")],
                budget,
            ),
            Ok(true)
        );
        assert_eq!(
            character_restriction_subset(
                &Datatype::String,
                &[pattern("a*"), length(3)],
                &Datatype::String,
                &[pattern("a{3}")],
                budget,
            ),
            Ok(true)
        );
        assert_eq!(
            character_restriction_subset(
                &Datatype::String,
                &[pattern("a|b")],
                &Datatype::String,
                &[pattern("a")],
                budget,
            ),
            Ok(false)
        );
        assert_eq!(
            character_restriction_subset(&Datatype::NcName, &[], &Datatype::Name, &[], budget,),
            Ok(true)
        );
        assert_eq!(
            character_restriction_subset(
                &Datatype::String,
                &[],
                &Datatype::PlainLiteral,
                &[],
                budget,
            ),
            Ok(true)
        );
        assert_eq!(
            character_restriction_subset(
                &Datatype::PlainLiteral,
                &[],
                &Datatype::String,
                &[],
                budget,
            ),
            Ok(false)
        );
        assert_eq!(
            character_restriction_subset(&Datatype::AnyUri, &[], &Datatype::String, &[], budget,),
            Ok(false)
        );
        assert_eq!(
            character_restriction_subset(
                &Datatype::String,
                &[pattern("aaa")],
                &Datatype::String,
                &[pattern("bbb")],
                2,
            ),
            Err(FiniteDomainUnknown::ValueLimit)
        );
    }
}
