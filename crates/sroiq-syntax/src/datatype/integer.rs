//! Exact integer range algebra without enumerating the value space.
//!
//! A domain is a normalized union of closed intervals with arbitrary-precision
//! endpoints and explicit infinities. Complements are evaluated relative to
//! the integers internally, but a separate abstraction tracks values outside
//! the integers. A result is certified only when none of those values remain.
//! Thus the complement of xsd:integer is never mistaken for the empty range.

use bigdecimal::ToPrimitive;
use bigdecimal::num_bigint::{BigInt, BigUint};

use super::rational::ExactRational;
use super::{CheckerRegistry, DataRange, Datatype, Facet, Literal};

pub const DEFAULT_INTEGER_INTERVAL_LIMIT: usize = 256;
const MAX_DEPTH: usize = 64;
const MAX_WORK: usize = 4096;

/// An unsupported operation or exhausted budget is undecided, not emptiness.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IntegerDomainUnknown {
    NonIntegerDomain,
    UnsupportedDatatype(Datatype),
    UnsupportedFacet(Facet),
    InvalidLiteral(Literal),
    InvalidFacetBound(Facet, Literal),
    IntervalLimit,
    WorkLimit,
    DepthLimit,
    Unbounded,
    ValueLimit,
}

/// Inclusive endpoints. An absent lower/upper endpoint denotes -/+ infinity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IntegerInterval {
    lower: Option<BigInt>,
    upper: Option<BigInt>,
}

impl IntegerInterval {
    #[must_use]
    pub fn lower(&self) -> Option<&BigInt> {
        self.lower.as_ref()
    }

    #[must_use]
    pub fn upper(&self) -> Option<&BigInt> {
        self.upper.as_ref()
    }

    fn contains(&self, value: &BigInt) -> bool {
        self.lower.as_ref().is_none_or(|lo| value >= lo)
            && self.upper.as_ref().is_none_or(|hi| value <= hi)
    }
}

/// Disjoint, sorted, nonadjacent intervals representing the entire range.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IntegerDomain {
    intervals: Vec<IntegerInterval>,
}

impl IntegerDomain {
    #[must_use]
    pub fn intervals(&self) -> &[IntegerInterval] {
        &self.intervals
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.intervals.is_empty()
    }

    #[must_use]
    pub fn contains(&self, value: &BigInt) -> bool {
        self.intervals
            .iter()
            .any(|interval| interval.contains(value))
    }

    /// Exact cardinality. None means infinite, not an arithmetic overflow.
    #[must_use]
    pub fn cardinality(&self) -> Option<BigUint> {
        let mut total = BigUint::from(0u8);
        for interval in &self.intervals {
            let width = interval.upper.as_ref()? - interval.lower.as_ref()?;
            total += width
                .to_biguint()
                .expect("normalized interval has nonnegative width")
                + 1u8;
        }
        Some(total)
    }

    /// Materialize only an exhaustive, bounded result. A large input interval
    /// can still have a tiny result after symbolic intersection or subtraction.
    ///
    /// # Errors
    /// Returns Unbounded or ValueLimit without exposing any partial values.
    pub fn enumerate(&self, limit: usize) -> Result<Vec<Literal>, IntegerDomainUnknown> {
        let size = self.cardinality().ok_or(IntegerDomainUnknown::Unbounded)?;
        if size > BigUint::from(limit) {
            return Err(IntegerDomainUnknown::ValueLimit);
        }
        let mut values = Vec::with_capacity(size.to_usize().expect("size bounded by usize limit"));
        for interval in &self.intervals {
            let mut value = interval
                .lower
                .clone()
                .expect("finite interval has a lower bound");
            let upper = interval
                .upper
                .as_ref()
                .expect("finite interval has an upper bound");
            while &value <= upper {
                values.push(Literal::int_literal(value.to_string()));
                value += 1u8;
            }
        }
        Ok(values)
    }

    /// Find a value distinct from every excluded literal, without scanning
    /// gaps or enumerating an unbounded interval. This proves local membership;
    /// callers must still account for other constraints before claiming a model.
    ///
    /// # Errors
    /// Returns undecided if an exclusion's value identity is unsupported.
    pub fn pick_value(
        &self,
        excluded: &[Literal],
        registry: &CheckerRegistry,
    ) -> Result<Option<Literal>, IntegerDomainUnknown> {
        let mut forbidden = std::collections::BTreeSet::new();
        for literal in excluded {
            if let Some(integer) = integer_value(literal, registry)? {
                forbidden.insert(integer);
            }
        }
        for interval in &self.intervals {
            // A lower-bounded interval grows upward; otherwise grow downward
            // from its upper endpoint (or zero when both ends are unbounded).
            let upward = interval.lower.is_some();
            let mut value = interval
                .lower
                .as_ref()
                .or(interval.upper.as_ref())
                .cloned()
                .unwrap_or_else(|| BigInt::from(0u8));
            while forbidden.contains(&value) {
                if upward {
                    value += 1u8;
                } else {
                    value -= 1u8;
                }
            }
            if interval.contains(&value) {
                return Ok(Some(Literal::int_literal(value.to_string())));
            }
        }
        Ok(None)
    }

    /// Stream at most `limit` distinct canonical integers in the same order as
    /// repeated `pick_value` with its earlier results excluded. This is a prefix,
    /// not an exhaustive cover of an unbounded domain. No prior values need to
    /// be reparsed or scanned when constructing a degree-bounded candidate set.
    pub(super) fn candidate_values(&self, limit: usize) -> impl Iterator<Item = Literal> + '_ {
        self.intervals
            .iter()
            .flat_map(move |interval| {
                let upward = interval.lower.is_some();
                let mut value = interval
                    .lower
                    .as_ref()
                    .or(interval.upper.as_ref())
                    .cloned()
                    .unwrap_or_else(|| BigInt::from(0u8));
                std::iter::from_fn(move || {
                    if !interval.contains(&value) {
                        return None;
                    }
                    let result = Literal::int_literal(value.to_string());
                    if upward {
                        value += 1u8;
                    } else {
                        value -= 1u8;
                    }
                    Some(result)
                })
                .take(limit)
            })
            .take(limit)
    }

    pub(super) fn empty() -> Self {
        Self {
            intervals: Vec::new(),
        }
    }

    pub(super) fn all() -> Self {
        Self {
            intervals: vec![IntegerInterval {
                lower: None,
                upper: None,
            }],
        }
    }

    fn normalized(
        mut intervals: Vec<IntegerInterval>,
        limit: usize,
    ) -> Result<Self, IntegerDomainUnknown> {
        intervals.retain(|interval| match (&interval.lower, &interval.upper) {
            (Some(lo), Some(hi)) => lo <= hi,
            _ => true,
        });
        intervals.sort_by(|a, b| a.lower.cmp(&b.lower));
        let mut out: Vec<IntegerInterval> = Vec::new();
        for interval in intervals {
            if let Some(last) = out.last_mut()
                && last
                    .upper
                    .as_ref()
                    .is_none_or(|hi| interval.lower.as_ref().is_none_or(|lo| lo <= &(hi + 1u8)))
            {
                last.upper = match (last.upper.take(), interval.upper) {
                    (Some(a), Some(b)) => Some(a.max(b)),
                    _ => None,
                };
                continue;
            }
            if out.len() >= limit {
                return Err(IntegerDomainUnknown::IntervalLimit);
            }
            out.push(interval);
        }
        Ok(Self { intervals: out })
    }

    pub(super) fn intersection(
        &self,
        other: &Self,
        limit: usize,
    ) -> Result<Self, IntegerDomainUnknown> {
        let mut intervals = Vec::new();
        let (mut i, mut j) = (0, 0);
        while i < self.intervals.len() && j < other.intervals.len() {
            let (a, b) = (&self.intervals[i], &other.intervals[j]);
            let lower = a.lower.clone().max(b.lower.clone());
            let upper = match (&a.upper, &b.upper) {
                (Some(a), Some(b)) => Some(a.min(b).clone()),
                (a, b) => a.as_ref().or(b.as_ref()).cloned(),
            };
            intervals.push(IntegerInterval { lower, upper });
            match (&a.upper, &b.upper) {
                (Some(a), Some(b)) if a < b => i += 1,
                (Some(a), Some(b)) if a > b => j += 1,
                (Some(_), None) => i += 1,
                (None, Some(_)) => j += 1,
                _ => {
                    i += 1;
                    j += 1;
                }
            }
        }
        Self::normalized(intervals, limit)
    }

    pub(super) fn union(mut self, other: Self, limit: usize) -> Result<Self, IntegerDomainUnknown> {
        self.intervals.extend(other.intervals);
        Self::normalized(self.intervals, limit)
    }

    pub(super) fn complement(&self, limit: usize) -> Result<Self, IntegerDomainUnknown> {
        let mut intervals = Vec::new();
        let mut lower = None;
        for interval in &self.intervals {
            if let Some(lo) = &interval.lower {
                intervals.push(IntegerInterval {
                    lower,
                    upper: Some(lo - 1u8),
                });
            }
            match &interval.upper {
                Some(hi) => lower = Some(hi + 1u8),
                None => return Self::normalized(intervals, limit),
            }
        }
        intervals.push(IntegerInterval { lower, upper: None });
        Self::normalized(intervals, limit)
    }
}

/// Solve an entire integer-valued range. Complements may occur at any depth;
/// a surrounding integer restriction must exclude any noninteger residue.
/// Integer and decimal bounds are exact. Valid language-tagged values have
/// an empty integer projection; floats, dates, other custom datatypes and
/// nonnumeric facets are outside this solver's certified envelope.
///
/// # Errors
/// Returns a typed undecided result for unsupported semantics or limits.
pub fn solve_integer_range(
    range: &DataRange,
    registry: &CheckerRegistry,
    interval_limit: usize,
) -> Result<IntegerDomain, IntegerDomainUnknown> {
    let mut solver = Solver {
        registry,
        limit: interval_limit,
        remaining: MAX_WORK,
    };
    let (domain, outside) = solver.project(range, 0)?;
    if outside != Outside::Empty {
        return Err(IntegerDomainUnknown::NonIntegerDomain);
    }
    Ok(domain)
}

/// Project a range onto the integer carrier. Unlike [`solve_integer_range`],
/// this accepts a range that also contains nonintegers and returns precisely
/// its integer-valued part. It is used when equality with an integer-valued
/// variable has already selected the narrower carrier.
pub(super) fn project_integer_range(
    range: &DataRange,
    registry: &CheckerRegistry,
    interval_limit: usize,
) -> Result<IntegerDomain, IntegerDomainUnknown> {
    let mut solver = Solver {
        registry,
        limit: interval_limit,
        remaining: MAX_WORK,
    };
    solver.project(range, 0).map(|(domain, _)| domain)
}

/// An abstraction of the part of a range outside the integers. Unknown may
/// include any subset; only Empty permits a certified integer-only result.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Outside {
    Empty,
    All,
    Unknown,
}

impl Outside {
    fn complement(self) -> Self {
        match self {
            Self::Empty => Self::All,
            Self::All => Self::Empty,
            Self::Unknown => Self::Unknown,
        }
    }

    fn intersection(self, other: Self) -> Self {
        match (self, other) {
            (Self::Empty, _) | (_, Self::Empty) => Self::Empty,
            (Self::All, value) | (value, Self::All) => value,
            _ => Self::Unknown,
        }
    }

    fn union(self, other: Self) -> Self {
        match (self, other) {
            (Self::All, _) | (_, Self::All) => Self::All,
            (Self::Empty, value) | (value, Self::Empty) => value,
            _ => Self::Unknown,
        }
    }
}

struct Solver<'a> {
    registry: &'a CheckerRegistry,
    limit: usize,
    remaining: usize,
}

impl Solver<'_> {
    fn charge(&mut self) -> Result<(), IntegerDomainUnknown> {
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or(IntegerDomainUnknown::WorkLimit)?;
        Ok(())
    }

    fn project(
        &mut self,
        range: &DataRange,
        depth: usize,
    ) -> Result<(IntegerDomain, Outside), IntegerDomainUnknown> {
        self.charge()?;
        if depth > MAX_DEPTH {
            return Err(IntegerDomainUnknown::DepthLimit);
        }
        let projected = match range {
            DataRange::Datatype(datatype) => self.datatype(datatype)?,
            DataRange::Restriction { base, facets } => {
                if !(base.is_decimal_family()
                    || matches!(base, Datatype::OwlRational | Datatype::OwlReal))
                {
                    return Err(IntegerDomainUnknown::UnsupportedDatatype(base.clone()));
                }
                let (mut domain, outside) = self.datatype(base)?;
                for (facet, bound) in facets {
                    self.charge()?;
                    if !matches!(
                        facet,
                        Facet::MinInclusive
                            | Facet::MinExclusive
                            | Facet::MaxInclusive
                            | Facet::MaxExclusive
                    ) {
                        return Err(IntegerDomainUnknown::UnsupportedFacet(*facet));
                    }
                    let value = numeric_value(bound, self.registry)?.ok_or_else(|| {
                        IntegerDomainUnknown::InvalidFacetBound(*facet, bound.clone())
                    })?;
                    if base.is_integer_family() && !value.is_integer() {
                        return Err(IntegerDomainUnknown::InvalidFacetBound(
                            *facet,
                            bound.clone(),
                        ));
                    }
                    let floor = value.floor();
                    let endpoint = match facet {
                        Facet::MinExclusive => &floor + 1u8,
                        Facet::MinInclusive if !value.is_integer() => &floor + 1u8,
                        Facet::MaxExclusive if value.is_integer() => &floor - 1u8,
                        _ => floor,
                    };
                    let interval = if matches!(facet, Facet::MinInclusive | Facet::MinExclusive) {
                        IntegerInterval {
                            lower: Some(endpoint),
                            upper: None,
                        }
                    } else {
                        IntegerInterval {
                            lower: None,
                            upper: Some(endpoint),
                        }
                    };
                    domain = domain.intersection(
                        &IntegerDomain {
                            intervals: vec![interval],
                        },
                        self.limit,
                    )?;
                }
                (domain, outside)
            }
            DataRange::OneOf(values) => {
                let mut intervals = Vec::new();
                let mut outside = Outside::Empty;
                for value in values {
                    self.charge()?;
                    if let Some(integer) = integer_value(value, self.registry)? {
                        intervals.push(IntegerInterval {
                            lower: Some(integer.clone()),
                            upper: Some(integer),
                        });
                    } else {
                        outside = Outside::Unknown;
                    }
                }
                (IntegerDomain::normalized(intervals, self.limit)?, outside)
            }
            DataRange::Intersection(parts) | DataRange::Union(parts) => {
                let intersection = matches!(range, DataRange::Intersection(_));
                let (mut domain, mut outside) = if intersection {
                    (IntegerDomain::all(), Outside::All)
                } else {
                    (IntegerDomain::empty(), Outside::Empty)
                };
                for part in parts {
                    // Validate every operand, including those masked by an
                    // empty intersection or universal union.
                    let (next, next_outside) = self.project(part, depth + 1)?;
                    if intersection {
                        domain = domain.intersection(&next, self.limit)?;
                        outside = outside.intersection(next_outside);
                    } else {
                        domain = domain.union(next, self.limit)?;
                        outside = outside.union(next_outside);
                    }
                }
                (domain, outside)
            }
            DataRange::Complement(inner) => {
                let (domain, outside) = self.project(inner, depth + 1)?;
                (domain.complement(self.limit)?, outside.complement())
            }
        };
        if projected.0.intervals.len() > self.limit {
            return Err(IntegerDomainUnknown::IntervalLimit);
        }
        Ok(projected)
    }

    fn datatype(
        &self,
        datatype: &Datatype,
    ) -> Result<(IntegerDomain, Outside), IntegerDomainUnknown> {
        if datatype.is_integer_family() {
            let (lo, hi) = super::implicit_integer_bounds(datatype);
            return Ok((
                IntegerDomain {
                    intervals: vec![IntegerInterval {
                        lower: lo.map(BigInt::from),
                        upper: hi.map(BigInt::from),
                    }],
                },
                Outside::Empty,
            ));
        }
        match datatype {
            Datatype::Decimal | Datatype::OwlRational | Datatype::OwlReal => {
                Ok((IntegerDomain::all(), Outside::Unknown))
            }
            Datatype::RdfsLiteral => Ok((IntegerDomain::all(), Outside::All)),
            Datatype::Boolean | Datatype::String => Ok((IntegerDomain::empty(), Outside::Unknown)),
            other if other.is_language_string() => Ok((IntegerDomain::empty(), Outside::Unknown)),
            other => Err(IntegerDomainUnknown::UnsupportedDatatype(other.clone())),
        }
    }
}

fn numeric_value(
    literal: &Literal,
    registry: &CheckerRegistry,
) -> Result<Option<ExactRational>, IntegerDomainUnknown> {
    // Language-tagged values are disjoint from numbers, but malformed tags
    // must not silently disappear under an integer intersection/complement.
    if literal.datatype.is_language_string() {
        return if literal.is_valid_language_string() {
            Ok(None)
        } else {
            Err(IntegerDomainUnknown::InvalidLiteral(literal.clone()))
        };
    }
    if !(literal.datatype.is_rational_family()
        || literal.datatype == Datatype::OwlReal
        || matches!(literal.datatype, Datatype::Boolean | Datatype::String))
    {
        return Err(IntegerDomainUnknown::UnsupportedDatatype(
            literal.datatype.clone(),
        ));
    }
    if literal.lang.is_some()
        || !registry
            .checker_for(&literal.datatype)
            .is_some_and(|checker| checker.is_valid_lexical(&literal.lexical))
    {
        return Err(IntegerDomainUnknown::InvalidLiteral(literal.clone()));
    }
    let value = match literal.datatype {
        Datatype::OwlRational => ExactRational::from_fraction_lexical(&literal.lexical),
        Datatype::OwlReal => ExactRational::from_decimal_lexical(&literal.lexical),
        _ if literal.datatype.is_decimal_family() => {
            ExactRational::from_decimal_lexical(&literal.lexical)
        }
        _ => return Ok(None),
    }
    .ok_or_else(|| IntegerDomainUnknown::InvalidLiteral(literal.clone()))?;
    Ok(Some(value))
}

fn integer_value(
    literal: &Literal,
    registry: &CheckerRegistry,
) -> Result<Option<BigInt>, IntegerDomainUnknown> {
    Ok(numeric_value(literal, registry)?
        .filter(ExactRational::is_integer)
        .map(|value| value.floor()))
}

#[cfg(test)]
mod candidate_tests;
