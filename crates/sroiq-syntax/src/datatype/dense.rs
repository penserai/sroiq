//! Exact interval algebra for homogeneous dense numeric value spaces.
//!
//! The solver handles `xsd:decimal`, `owl:rational`, or `owl:real` ranges
//! whose ordered constraints stay in one carrier.  Endpoints and excluded
//! points are arbitrary-precision rationals; open bounds are retained rather
//! than rounded onto the integer grid.  A separate outside-carrier abstraction
//! prevents complements from silently discarding strings or values from a
//! different numeric carrier.

use std::cmp::Ordering;
use std::collections::BTreeSet;

use bigdecimal::num_bigint::BigInt;

use super::rational::ExactRational;
use super::{CheckerRegistry, DataRange, Datatype, Facet, Literal};

pub const DEFAULT_DENSE_INTERVAL_LIMIT: usize = 256;
const MAX_DEPTH: usize = 64;
const MAX_WORK: usize = 4096;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DenseCarrier {
    Decimal,
    Rational,
    Real,
}

/// Disjoint dense layers in the OWL numeric value-space chain. Integer
/// values are handled by `IntegerDomain`; these layers therefore exclude
/// every value belonging to an earlier carrier.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum DenseStratum {
    DecimalNonInteger,
    RationalNonDecimal,
    RealIrrational,
}

impl DenseStratum {
    pub(super) fn carrier(self) -> DenseCarrier {
        match self {
            Self::DecimalNonInteger => DenseCarrier::Decimal,
            Self::RationalNonDecimal => DenseCarrier::Rational,
            Self::RealIrrational => DenseCarrier::Real,
        }
    }

    fn contains(self, value: &ExactRational) -> bool {
        match self {
            Self::DecimalNonInteger => !value.is_integer() && value.decimal_value().is_some(),
            Self::RationalNonDecimal => value.decimal_value().is_none(),
            // ExactRational deliberately cannot manufacture an irrational.
            Self::RealIrrational => false,
        }
    }
}

impl DenseCarrier {
    fn rank(self) -> u8 {
        match self {
            Self::Decimal => 0,
            Self::Rational => 1,
            Self::Real => 2,
        }
    }

    fn is_subset_of(self, other: Self) -> bool {
        self.rank() <= other.rank()
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DenseDomainUnknown {
    NoCarrier,
    MixedCarriers,
    OutsideCarrier,
    UnsupportedDatatype(Datatype),
    UnsupportedFacet(Facet),
    InvalidLiteral(Literal),
    InvalidFacetBound(Facet, Literal),
    IntervalLimit,
    WorkLimit,
    DepthLimit,
    InfiniteDomain,
    ValueLimit,
    UnrepresentableWitness,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Endpoint {
    value: ExactRational,
    inclusive: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct DenseInterval {
    lower: Option<Endpoint>,
    upper: Option<Endpoint>,
}

impl DenseInterval {
    fn singleton(value: ExactRational) -> Self {
        Self {
            lower: Some(Endpoint {
                value: value.clone(),
                inclusive: true,
            }),
            upper: Some(Endpoint {
                value,
                inclusive: true,
            }),
        }
    }

    fn is_empty(&self) -> bool {
        match (&self.lower, &self.upper) {
            (Some(lower), Some(upper)) => {
                lower.value > upper.value
                    || (lower.value == upper.value && !(lower.inclusive && upper.inclusive))
            }
            _ => false,
        }
    }

    fn singleton_value(&self) -> Option<&ExactRational> {
        match (&self.lower, &self.upper) {
            (Some(lower), Some(upper))
                if lower.inclusive && upper.inclusive && lower.value == upper.value =>
            {
                Some(&lower.value)
            }
            _ => None,
        }
    }

    fn contains(&self, value: &ExactRational) -> bool {
        self.lower
            .as_ref()
            .is_none_or(|lower| value > &lower.value || (lower.inclusive && value == &lower.value))
            && self.upper.as_ref().is_none_or(|upper| {
                value < &upper.value || (upper.inclusive && value == &upper.value)
            })
    }
}

/// A normalized union of exact open/closed intervals in one dense carrier.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DenseDomain {
    carrier: DenseCarrier,
    intervals: Vec<DenseInterval>,
}

impl DenseDomain {
    pub(super) fn points(
        carrier: DenseCarrier,
        values: Vec<ExactRational>,
        limit: usize,
    ) -> Result<Self, DenseDomainUnknown> {
        Self::normalized(
            carrier,
            values.into_iter().map(DenseInterval::singleton).collect(),
            limit,
        )
    }

    #[must_use]
    pub fn carrier(&self) -> DenseCarrier {
        self.carrier
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.intervals.is_empty()
    }

    /// Emptiness after interpreting the interval predicates over one proper
    /// numeric stratum. Every non-singleton interval contains members of all
    /// three dense strata; singleton membership depends on its exact value.
    pub(super) fn stratum_is_empty(&self, stratum: DenseStratum) -> bool {
        self.intervals.iter().all(|interval| {
            interval
                .singleton_value()
                .is_some_and(|value| !stratum.contains(value))
        })
    }

    pub(super) fn stratum_finite_cardinality(&self, stratum: DenseStratum) -> Option<u128> {
        self.intervals.iter().try_fold(0u128, |total, interval| {
            let value = interval.singleton_value()?;
            Some(total + u128::from(stratum.contains(value)))
        })
    }

    pub(super) fn stratum_contains(&self, stratum: DenseStratum, value: &ExactRational) -> bool {
        stratum.contains(value)
            && self
                .intervals
                .iter()
                .any(|interval| interval.contains(value))
    }

    /// A finite dense domain consists only of isolated inclusive points.
    /// Any interval containing two points has infinitely many values.
    #[must_use]
    pub fn finite_cardinality(&self) -> Option<u128> {
        self.intervals
            .iter()
            .all(|interval| interval.singleton_value().is_some())
            .then_some(self.intervals.len() as u128)
    }

    /// Materialize a complete finite dense domain. This succeeds only when
    /// every normalized interval is an isolated point, so the result is an
    /// exhaustive set of alternatives rather than a sample.
    pub fn enumerate(&self, limit: usize) -> Result<Vec<Literal>, DenseDomainUnknown> {
        let cardinality = self
            .finite_cardinality()
            .ok_or(DenseDomainUnknown::InfiniteDomain)?;
        if cardinality > limit as u128 {
            return Err(DenseDomainUnknown::ValueLimit);
        }
        self.intervals
            .iter()
            .map(|interval| {
                value_literal(
                    interval
                        .singleton_value()
                        .expect("finite dense interval is a singleton"),
                    self.carrier,
                )
                .ok_or(DenseDomainUnknown::UnrepresentableWitness)
            })
            .collect()
    }

    /// Construct one member distinct from every comparable excluded value.
    /// The result is exact and is never obtained by floating-point rounding.
    pub fn pick_value(
        &self,
        excluded: &[Literal],
        registry: &CheckerRegistry,
    ) -> Result<Option<Literal>, DenseDomainUnknown> {
        let mut forbidden = BTreeSet::new();
        for literal in excluded {
            if let Some(value) = literal_value(literal, self.carrier, registry)? {
                forbidden.insert(value);
            }
        }
        for interval in &self.intervals {
            let candidate = if self.carrier == DenseCarrier::Rational {
                pick_rational_interval_value(interval, &forbidden)
            } else {
                pick_decimal_interval_value(
                    interval,
                    &forbidden,
                    self.carrier == DenseCarrier::Real,
                )
            };
            if let Some(value) = candidate {
                return value_literal(&value, self.carrier)
                    .map(Some)
                    .ok_or(DenseDomainUnknown::UnrepresentableWitness);
            }
        }
        Ok(None)
    }

    pub(super) fn stratum_candidate_values(
        &self,
        stratum: DenseStratum,
        limit: usize,
        registry: &CheckerRegistry,
    ) -> Result<Vec<Literal>, DenseDomainUnknown> {
        let mut values = Vec::with_capacity(limit);
        let mut forbidden = BTreeSet::new();
        while values.len() < limit {
            let mut selected = None;
            for interval in &self.intervals {
                let candidate = match stratum {
                    DenseStratum::DecimalNonInteger => {
                        pick_decimal_interval_value_matching(interval, &forbidden, false, true)
                    }
                    DenseStratum::RationalNonDecimal => {
                        pick_nondecimal_rational_interval_value(interval, &forbidden)
                    }
                    DenseStratum::RealIrrational => None,
                };
                if candidate.is_some() {
                    selected = candidate;
                    break;
                }
            }
            let Some(value) = selected else {
                if stratum == DenseStratum::RealIrrational && !self.stratum_is_empty(stratum) {
                    return Err(DenseDomainUnknown::UnrepresentableWitness);
                }
                break;
            };
            let literal = value_literal(&value, stratum.carrier())
                .ok_or(DenseDomainUnknown::UnrepresentableWitness)?;
            // Keep candidate validation aligned with the ordinary dense path.
            debug_assert!(numeric_literal_value(&literal, registry)?.is_some());
            forbidden.insert(value);
            values.push(literal);
        }
        Ok(values)
    }

    pub(super) fn empty(carrier: DenseCarrier) -> Self {
        Self {
            carrier,
            intervals: Vec::new(),
        }
    }

    pub(super) fn all(carrier: DenseCarrier) -> Self {
        Self {
            carrier,
            intervals: vec![DenseInterval {
                lower: None,
                upper: None,
            }],
        }
    }

    fn normalized(
        carrier: DenseCarrier,
        mut intervals: Vec<DenseInterval>,
        limit: usize,
    ) -> Result<Self, DenseDomainUnknown> {
        intervals.retain(|interval| {
            !(interval.is_empty()
                || carrier == DenseCarrier::Decimal
                    && interval
                        .singleton_value()
                        .is_some_and(|value| value.decimal_value().is_none()))
        });
        intervals.sort_by(|a, b| compare_lower(a.lower.as_ref(), b.lower.as_ref()));
        let mut result: Vec<DenseInterval> = Vec::new();
        for interval in intervals {
            if let Some(last) = result.last_mut()
                && intervals_join(last, &interval)
            {
                last.upper = max_upper(last.upper.take(), interval.upper);
                continue;
            }
            if result.len() >= limit {
                return Err(DenseDomainUnknown::IntervalLimit);
            }
            result.push(interval);
        }
        Ok(Self {
            carrier,
            intervals: result,
        })
    }

    pub(super) fn intersection(
        &self,
        other: &Self,
        limit: usize,
    ) -> Result<Self, DenseDomainUnknown> {
        debug_assert_eq!(self.carrier, other.carrier);
        let mut intervals = Vec::new();
        for left in &self.intervals {
            for right in &other.intervals {
                let interval = DenseInterval {
                    lower: max_lower(left.lower.clone(), right.lower.clone()),
                    upper: min_upper(left.upper.clone(), right.upper.clone()),
                };
                if !interval.is_empty() {
                    intervals.push(interval);
                }
            }
        }
        Self::normalized(self.carrier, intervals, limit)
    }

    pub(super) fn union(mut self, other: Self, limit: usize) -> Result<Self, DenseDomainUnknown> {
        debug_assert_eq!(self.carrier, other.carrier);
        self.intervals.extend(other.intervals);
        Self::normalized(self.carrier, self.intervals, limit)
    }

    pub(super) fn complement(&self, limit: usize) -> Result<Self, DenseDomainUnknown> {
        let mut result = Vec::new();
        let mut lower = None;
        for interval in &self.intervals {
            if let Some(endpoint) = &interval.lower {
                result.push(DenseInterval {
                    lower,
                    upper: Some(Endpoint {
                        value: endpoint.value.clone(),
                        inclusive: !endpoint.inclusive,
                    }),
                });
            }
            match &interval.upper {
                Some(endpoint) => {
                    lower = Some(Endpoint {
                        value: endpoint.value.clone(),
                        inclusive: !endpoint.inclusive,
                    });
                }
                None => return Self::normalized(self.carrier, result, limit),
            }
        }
        result.push(DenseInterval { lower, upper: None });
        Self::normalized(self.carrier, result, limit)
    }
}

/// Solve a homogeneous dense numeric range exactly.  Mixed carriers remain
/// explicit `Unknown`; in particular, decimal, rational, and real are nested
/// value spaces but are not interchangeable under complement.
pub fn solve_dense_range(
    range: &DataRange,
    registry: &CheckerRegistry,
    interval_limit: usize,
) -> Result<DenseDomain, DenseDomainUnknown> {
    let carrier = infer_carrier(range)?;
    let mut solver = Solver {
        carrier,
        registry,
        limit: interval_limit,
        remaining: MAX_WORK,
    };
    let (domain, outside) = solver.project(range, 0)?;
    if outside != Outside::Empty {
        return Err(DenseDomainUnknown::OutsideCarrier);
    }
    Ok(domain)
}

/// Project a range onto a selected dense carrier. The caller must already
/// have established that every variable value lies in this carrier. Wider
/// numeric datatypes can then be narrowed exactly without treating their
/// values outside the carrier as part of the local domain.
pub(super) fn project_dense_range(
    range: &DataRange,
    carrier: DenseCarrier,
    registry: &CheckerRegistry,
    interval_limit: usize,
) -> Result<DenseDomain, DenseDomainUnknown> {
    let mut solver = Solver {
        carrier,
        registry,
        limit: interval_limit,
        remaining: MAX_WORK,
    };
    solver.project(range, 0).map(|(domain, _)| domain)
}

fn infer_carrier(range: &DataRange) -> Result<DenseCarrier, DenseDomainUnknown> {
    fn visit(
        range: &DataRange,
        found: &mut Option<DenseCarrier>,
    ) -> Result<(), DenseDomainUnknown> {
        let datatype = match range {
            DataRange::Datatype(datatype) | DataRange::Restriction { base: datatype, .. } => {
                Some(datatype)
            }
            DataRange::OneOf(_) => None,
            DataRange::Intersection(parts) | DataRange::Union(parts) => {
                for part in parts {
                    visit(part, found)?;
                }
                None
            }
            DataRange::Complement(inner) => {
                visit(inner, found)?;
                None
            }
        };
        let carrier = match datatype {
            Some(Datatype::Decimal) => Some(DenseCarrier::Decimal),
            Some(Datatype::OwlRational) => Some(DenseCarrier::Rational),
            Some(Datatype::OwlReal) => Some(DenseCarrier::Real),
            _ => None,
        };
        if let Some(carrier) = carrier {
            if found.is_some_and(|existing| existing != carrier) {
                return Err(DenseDomainUnknown::MixedCarriers);
            }
            *found = Some(carrier);
        }
        Ok(())
    }

    let mut found = None;
    visit(range, &mut found)?;
    found.ok_or(DenseDomainUnknown::NoCarrier)
}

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
    carrier: DenseCarrier,
    registry: &'a CheckerRegistry,
    limit: usize,
    remaining: usize,
}

impl Solver<'_> {
    fn charge(&mut self) -> Result<(), DenseDomainUnknown> {
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or(DenseDomainUnknown::WorkLimit)?;
        Ok(())
    }

    fn project(
        &mut self,
        range: &DataRange,
        depth: usize,
    ) -> Result<(DenseDomain, Outside), DenseDomainUnknown> {
        self.charge()?;
        if depth > MAX_DEPTH {
            return Err(DenseDomainUnknown::DepthLimit);
        }
        match range {
            DataRange::Datatype(datatype) => self.datatype(datatype),
            DataRange::Restriction { base, facets } => self.restriction(base, facets),
            DataRange::OneOf(values) => {
                let mut intervals = Vec::new();
                let mut outside = Outside::Empty;
                for literal in values {
                    self.charge()?;
                    match literal_value(literal, self.carrier, self.registry)? {
                        Some(value) => intervals.push(DenseInterval::singleton(value)),
                        None => outside = Outside::Unknown,
                    }
                }
                Ok((
                    DenseDomain::normalized(self.carrier, intervals, self.limit)?,
                    outside,
                ))
            }
            DataRange::Intersection(parts) | DataRange::Union(parts) => {
                let intersection = matches!(range, DataRange::Intersection(_));
                let (mut domain, mut outside) = if intersection {
                    (DenseDomain::all(self.carrier), Outside::All)
                } else {
                    (DenseDomain::empty(self.carrier), Outside::Empty)
                };
                for part in parts {
                    let (next, next_outside) = self.project(part, depth + 1)?;
                    if intersection {
                        domain = domain.intersection(&next, self.limit)?;
                        outside = outside.intersection(next_outside);
                    } else {
                        domain = domain.union(next, self.limit)?;
                        outside = outside.union(next_outside);
                    }
                }
                Ok((domain, outside))
            }
            DataRange::Complement(inner) => {
                let (domain, outside) = self.project(inner, depth + 1)?;
                Ok((domain.complement(self.limit)?, outside.complement()))
            }
        }
    }

    fn datatype(&self, datatype: &Datatype) -> Result<(DenseDomain, Outside), DenseDomainUnknown> {
        let numeric_carrier = match datatype {
            Datatype::Decimal => Some(DenseCarrier::Decimal),
            Datatype::OwlRational => Some(DenseCarrier::Rational),
            Datatype::OwlReal => Some(DenseCarrier::Real),
            _ => None,
        };
        if let Some(source) = numeric_carrier {
            if self.carrier.is_subset_of(source) {
                return Ok((
                    DenseDomain::all(self.carrier),
                    if source == self.carrier {
                        Outside::Empty
                    } else {
                        Outside::Unknown
                    },
                ));
            }
            return Err(DenseDomainUnknown::UnsupportedDatatype(datatype.clone()));
        }
        if matches!(datatype, Datatype::RdfsLiteral) {
            return Ok((DenseDomain::all(self.carrier), Outside::All));
        }
        if matches!(
            datatype,
            Datatype::String | Datatype::Boolean | Datatype::PlainLiteral | Datatype::XmlLiteral
        ) || datatype.is_language_string()
            || datatype.is_stringlike()
        {
            return Ok((DenseDomain::empty(self.carrier), Outside::Unknown));
        }
        Err(DenseDomainUnknown::UnsupportedDatatype(datatype.clone()))
    }

    fn restriction(
        &mut self,
        base: &Datatype,
        facets: &[(Facet, Literal)],
    ) -> Result<(DenseDomain, Outside), DenseDomainUnknown> {
        let base_carrier = match base {
            Datatype::Decimal => DenseCarrier::Decimal,
            Datatype::OwlRational => DenseCarrier::Rational,
            Datatype::OwlReal => DenseCarrier::Real,
            _ => return Err(DenseDomainUnknown::UnsupportedDatatype(base.clone())),
        };
        if !self.carrier.is_subset_of(base_carrier) {
            return Err(DenseDomainUnknown::UnsupportedDatatype(base.clone()));
        }
        let mut interval = DenseInterval {
            lower: None,
            upper: None,
        };
        for (facet, bound) in facets {
            self.charge()?;
            let inclusive = matches!(facet, Facet::MinInclusive | Facet::MaxInclusive);
            let value = numeric_literal_value(bound, self.registry)?
                .ok_or_else(|| DenseDomainUnknown::InvalidFacetBound(*facet, bound.clone()))?;
            let endpoint = Endpoint { value, inclusive };
            match facet {
                Facet::MinInclusive | Facet::MinExclusive => {
                    interval.lower = max_lower(interval.lower.take(), Some(endpoint));
                }
                Facet::MaxInclusive | Facet::MaxExclusive => {
                    interval.upper = min_upper(interval.upper.take(), Some(endpoint));
                }
                other => return Err(DenseDomainUnknown::UnsupportedFacet(*other)),
            }
        }
        Ok((
            DenseDomain::normalized(self.carrier, vec![interval], self.limit)?,
            if base_carrier == self.carrier {
                Outside::Empty
            } else {
                Outside::Unknown
            },
        ))
    }
}

fn literal_value(
    literal: &Literal,
    carrier: DenseCarrier,
    registry: &CheckerRegistry,
) -> Result<Option<ExactRational>, DenseDomainUnknown> {
    let Some(value) = numeric_literal_value(literal, registry)? else {
        return Ok(None);
    };
    let belongs = match carrier {
        DenseCarrier::Decimal => {
            literal.datatype.is_decimal_family()
                || (literal.datatype == Datatype::OwlRational && value.decimal_value().is_some())
        }
        DenseCarrier::Rational => literal.datatype.is_rational_family(),
        DenseCarrier::Real => {
            literal.datatype.is_rational_family() || literal.datatype == Datatype::OwlReal
        }
    };
    Ok(belongs.then_some(value))
}

pub(super) fn numeric_literal_value(
    literal: &Literal,
    registry: &CheckerRegistry,
) -> Result<Option<ExactRational>, DenseDomainUnknown> {
    if literal.datatype.is_language_string() {
        return if literal.is_valid_language_string() {
            Ok(None)
        } else {
            Err(DenseDomainUnknown::InvalidLiteral(literal.clone()))
        };
    }
    if literal.lang.is_some()
        || !registry
            .checker_for(&literal.datatype)
            .is_some_and(|checker| checker.is_valid_lexical(&literal.lexical))
    {
        return Err(DenseDomainUnknown::InvalidLiteral(literal.clone()));
    }
    let value = match literal.datatype {
        Datatype::OwlRational => ExactRational::from_fraction_lexical(&literal.lexical),
        Datatype::OwlReal => ExactRational::from_decimal_lexical(&literal.lexical),
        _ if literal.datatype.is_decimal_family() => {
            ExactRational::from_decimal_lexical(&literal.lexical)
        }
        _ => return Ok(None),
    }
    .ok_or_else(|| DenseDomainUnknown::InvalidLiteral(literal.clone()))?;

    Ok(Some(value))
}

pub(super) fn value_literal(value: &ExactRational, carrier: DenseCarrier) -> Option<Literal> {
    match carrier {
        DenseCarrier::Rational => Some(Literal::typed(
            value.fraction_lexical(),
            Datatype::OwlRational,
        )),
        DenseCarrier::Decimal => Some(Literal::typed(
            value.decimal_value()?.normalized().to_string(),
            Datatype::Decimal,
        )),
        DenseCarrier::Real => match value.decimal_value() {
            Some(decimal) => Some(Literal::typed(
                decimal.normalized().to_string(),
                Datatype::OwlReal,
            )),
            None => Some(Literal::typed(
                value.fraction_lexical(),
                Datatype::OwlRational,
            )),
        },
    }
}

fn pick_rational_interval_value(
    interval: &DenseInterval,
    forbidden: &BTreeSet<ExactRational>,
) -> Option<ExactRational> {
    if let Some(value) = interval.singleton_value() {
        return (!forbidden.contains(value)).then(|| value.clone());
    }
    let mut candidate = match (&interval.lower, &interval.upper) {
        (Some(lower), Some(upper)) => {
            if lower.inclusive && !forbidden.contains(&lower.value) {
                return Some(lower.value.clone());
            }
            lower.value.midpoint(&upper.value)
        }
        (Some(lower), None) => {
            if lower.inclusive && !forbidden.contains(&lower.value) {
                return Some(lower.value.clone());
            }
            lower.value.add_integer(1)
        }
        (None, Some(upper)) => {
            if upper.inclusive && !forbidden.contains(&upper.value) {
                return Some(upper.value.clone());
            }
            upper.value.add_integer(-1)
        }
        (None, None) => ExactRational::zero(),
    };
    for _ in 0..=forbidden.len() {
        if interval.contains(&candidate) && !forbidden.contains(&candidate) {
            return Some(candidate);
        }
        candidate = match &interval.upper {
            Some(upper) => candidate.midpoint(&upper.value),
            None => candidate.add_integer(1),
        };
    }
    None
}

/// Decimal values are dense in the rationals, so every non-singleton interval
/// with rational endpoints contains a finite decimal. Search exponentially
/// finer base-10 grids; a missing grid point is inconclusive, never emptiness.
fn pick_decimal_interval_value(
    interval: &DenseInterval,
    forbidden: &BTreeSet<ExactRational>,
    allow_rational_singleton: bool,
) -> Option<ExactRational> {
    pick_decimal_interval_value_matching(interval, forbidden, allow_rational_singleton, false)
}

fn pick_decimal_interval_value_matching(
    interval: &DenseInterval,
    forbidden: &BTreeSet<ExactRational>,
    allow_rational_singleton: bool,
    require_noninteger: bool,
) -> Option<ExactRational> {
    if let Some(value) = interval.singleton_value() {
        return (allow_rational_singleton || value.decimal_value().is_some())
            .then_some(value)
            .filter(|value| !require_noninteger || !value.is_integer())
            .cloned()
            .filter(|value| !forbidden.contains(value));
    }

    let mut scale = 0u32;
    loop {
        let factor = BigInt::from(10u8).pow(scale);
        let lower = interval.lower.as_ref().map(|endpoint| {
            let floor = endpoint.value.scaled_floor(&factor);
            if endpoint.inclusive && endpoint.value.is_scaled_integer(&factor) {
                floor
            } else {
                floor + 1u8
            }
        });
        let upper = interval.upper.as_ref().map(|endpoint| {
            let floor = endpoint.value.scaled_floor(&factor);
            if !endpoint.inclusive && endpoint.value.is_scaled_integer(&factor) {
                floor - 1u8
            } else {
                floor
            }
        });
        if lower
            .as_ref()
            .zip(upper.as_ref())
            .is_none_or(|(lo, hi)| lo <= hi)
        {
            let upward = lower.is_some();
            let mut coefficient = lower
                .as_ref()
                .or(upper.as_ref())
                .cloned()
                .unwrap_or_else(|| BigInt::from(0u8));
            for _ in 0..=forbidden.len().saturating_add(1) {
                if lower.as_ref().is_none_or(|lo| &coefficient >= lo)
                    && upper.as_ref().is_none_or(|hi| &coefficient <= hi)
                {
                    let candidate =
                        ExactRational::from_scaled_integer(coefficient.clone(), factor.clone());
                    if (!require_noninteger || !candidate.is_integer())
                        && !forbidden.contains(&candidate)
                    {
                        return Some(candidate);
                    }
                }
                if upward {
                    coefficient += 1u8;
                } else {
                    coefficient -= 1u8;
                }
            }
        }

        if scale == 10_000 {
            return None;
        }
        scale = if scale == 0 {
            1
        } else {
            scale.saturating_mul(2).min(10_000)
        };
    }
}

/// Nonterminating rationals are dense. A base-3 grid guarantees that every
/// accepted noninteger grid value retains a factor of three in its reduced
/// denominator and therefore cannot be an xsd:decimal value.
fn pick_nondecimal_rational_interval_value(
    interval: &DenseInterval,
    forbidden: &BTreeSet<ExactRational>,
) -> Option<ExactRational> {
    if let Some(value) = interval.singleton_value() {
        return value
            .decimal_value()
            .is_none()
            .then(|| value.clone())
            .filter(|value| !forbidden.contains(value));
    }

    let mut scale = 1u32;
    loop {
        let factor = BigInt::from(3u8).pow(scale);
        let lower = interval.lower.as_ref().map(|endpoint| {
            let floor = endpoint.value.scaled_floor(&factor);
            if endpoint.inclusive && endpoint.value.is_scaled_integer(&factor) {
                floor
            } else {
                floor + 1u8
            }
        });
        let upper = interval.upper.as_ref().map(|endpoint| {
            let floor = endpoint.value.scaled_floor(&factor);
            if !endpoint.inclusive && endpoint.value.is_scaled_integer(&factor) {
                floor - 1u8
            } else {
                floor
            }
        });
        if lower
            .as_ref()
            .zip(upper.as_ref())
            .is_none_or(|(lo, hi)| lo <= hi)
        {
            let upward = lower.is_some();
            let mut coefficient = lower
                .as_ref()
                .or(upper.as_ref())
                .cloned()
                .unwrap_or_else(|| BigInt::from(0u8));
            for _ in 0..=forbidden.len().saturating_add(1) {
                if lower.as_ref().is_none_or(|lo| &coefficient >= lo)
                    && upper.as_ref().is_none_or(|hi| &coefficient <= hi)
                {
                    let candidate =
                        ExactRational::from_scaled_integer(coefficient.clone(), factor.clone());
                    if candidate.decimal_value().is_none() && !forbidden.contains(&candidate) {
                        return Some(candidate);
                    }
                }
                if upward {
                    coefficient += 1u8;
                } else {
                    coefficient -= 1u8;
                }
            }
        }
        if scale == 10_000 {
            return None;
        }
        scale = scale.saturating_mul(2).min(10_000);
    }
}

fn compare_lower(left: Option<&Endpoint>, right: Option<&Endpoint>) -> Ordering {
    match (left, right) {
        (None, None) => Ordering::Equal,
        (None, Some(_)) => Ordering::Less,
        (Some(_), None) => Ordering::Greater,
        (Some(left), Some(right)) => left
            .value
            .cmp(&right.value)
            .then_with(|| right.inclusive.cmp(&left.inclusive)),
    }
}

fn max_lower(left: Option<Endpoint>, right: Option<Endpoint>) -> Option<Endpoint> {
    match (left, right) {
        (None, value) | (value, None) => value,
        (Some(left), Some(right)) => match left.value.cmp(&right.value) {
            Ordering::Less => Some(right),
            Ordering::Greater => Some(left),
            Ordering::Equal => Some(Endpoint {
                value: left.value,
                inclusive: left.inclusive && right.inclusive,
            }),
        },
    }
}

fn min_upper(left: Option<Endpoint>, right: Option<Endpoint>) -> Option<Endpoint> {
    match (left, right) {
        (None, value) | (value, None) => value,
        (Some(left), Some(right)) => match left.value.cmp(&right.value) {
            Ordering::Less => Some(left),
            Ordering::Greater => Some(right),
            Ordering::Equal => Some(Endpoint {
                value: left.value,
                inclusive: left.inclusive && right.inclusive,
            }),
        },
    }
}

fn max_upper(left: Option<Endpoint>, right: Option<Endpoint>) -> Option<Endpoint> {
    match (left, right) {
        (None, _) | (_, None) => None,
        (Some(left), Some(right)) => match left.value.cmp(&right.value) {
            Ordering::Less => Some(right),
            Ordering::Greater => Some(left),
            Ordering::Equal => Some(Endpoint {
                value: left.value,
                inclusive: left.inclusive || right.inclusive,
            }),
        },
    }
}

fn intervals_join(left: &DenseInterval, right: &DenseInterval) -> bool {
    match (&left.upper, &right.lower) {
        (None, _) | (_, None) => true,
        (Some(upper), Some(lower)) => {
            upper.value > lower.value
                || (upper.value == lower.value && (upper.inclusive || lower.inclusive))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rational(value: &str) -> Literal {
        Literal::typed(value, Datatype::OwlRational)
    }

    fn restriction(facets: Vec<(Facet, Literal)>) -> DataRange {
        DataRange::Restriction {
            base: Datatype::OwlRational,
            facets,
        }
    }

    #[test]
    fn open_equal_endpoints_are_empty_but_closed_endpoints_are_singletons() {
        let registry = CheckerRegistry::new();
        let empty = restriction(vec![
            (Facet::MinExclusive, rational("1/3")),
            (Facet::MaxInclusive, rational("2/6")),
        ]);
        let domain = solve_dense_range(&empty, &registry, 16).unwrap();
        assert!(domain.is_empty());
        assert_eq!(domain.finite_cardinality(), Some(0));

        let singleton = restriction(vec![
            (Facet::MinInclusive, rational("1/3")),
            (Facet::MaxInclusive, rational("2/6")),
        ]);
        let domain = solve_dense_range(&singleton, &registry, 16).unwrap();
        assert_eq!(domain.finite_cardinality(), Some(1));
        assert_eq!(
            domain.pick_value(&[], &registry).unwrap(),
            Some(rational("1/3"))
        );
    }

    #[test]
    fn complement_preserves_open_boundaries_and_finite_point_holes() {
        let registry = CheckerRegistry::new();
        let range = DataRange::Intersection(vec![
            DataRange::Datatype(Datatype::OwlRational),
            DataRange::Complement(Box::new(restriction(vec![
                (Facet::MinExclusive, rational("0")),
                (Facet::MaxExclusive, rational("1")),
            ]))),
            DataRange::Complement(Box::new(DataRange::OneOf(vec![rational("0")]))),
        ]);
        let domain = solve_dense_range(&range, &registry, 16).unwrap();
        let witness = domain.pick_value(&[], &registry).unwrap().unwrap();
        assert!(range.satisfies(&witness, &registry).unwrap());
        assert_ne!(witness, rational("0"));
    }

    #[test]
    fn narrow_decimal_interval_yields_exact_distinct_witnesses() {
        let registry = CheckerRegistry::new();
        let range = DataRange::Restriction {
            base: Datatype::Decimal,
            facets: vec![
                (Facet::MinExclusive, Literal::typed("0", Datatype::Decimal)),
                (
                    Facet::MaxExclusive,
                    Literal::typed("0.0000000001", Datatype::Decimal),
                ),
            ],
        };
        let domain = solve_dense_range(&range, &registry, 16).unwrap();
        assert_eq!(domain.finite_cardinality(), None);
        let first = domain.pick_value(&[], &registry).unwrap().unwrap();
        let second = domain
            .pick_value(std::slice::from_ref(&first), &registry)
            .unwrap()
            .unwrap();
        assert_ne!(first, second);
        assert!(range.satisfies(&first, &registry).unwrap());
        assert!(range.satisfies(&second, &registry).unwrap());
    }

    #[test]
    fn mixed_carriers_are_not_collapsed_into_one_universe() {
        let range = DataRange::Intersection(vec![
            DataRange::Datatype(Datatype::Decimal),
            DataRange::Datatype(Datatype::OwlRational),
        ]);
        assert_eq!(
            solve_dense_range(&range, &CheckerRegistry::new(), 16),
            Err(DenseDomainUnknown::MixedCarriers)
        );
    }

    #[test]
    fn finite_union_enumerates_one_literal_per_exact_value() {
        let registry = CheckerRegistry::new();
        let point = |value: &str| {
            restriction(vec![
                (Facet::MinInclusive, rational(value)),
                (Facet::MaxInclusive, rational(value)),
            ])
        };
        let range = DataRange::Union(vec![point("1/3"), point("2/6"), point("2/3")]);
        let domain = solve_dense_range(&range, &registry, 16).unwrap();
        assert_eq!(domain.finite_cardinality(), Some(2));
        assert_eq!(domain.enumerate(16).unwrap().len(), 2);
    }

    #[test]
    fn boolean_interval_algebra_matches_independent_membership_checks() {
        let registry = CheckerRegistry::new();
        let at_least_zero = restriction(vec![(Facet::MinInclusive, rational("0"))]);
        let below_one = restriction(vec![(Facet::MaxExclusive, rational("1"))]);
        let above_third = restriction(vec![(Facet::MinExclusive, rational("1/3"))]);
        let cases = [
            DataRange::Intersection(vec![at_least_zero.clone(), below_one.clone()]),
            DataRange::Union(vec![below_one.clone(), above_third.clone()]),
            DataRange::Intersection(vec![
                DataRange::Datatype(Datatype::OwlRational),
                DataRange::Complement(Box::new(DataRange::Intersection(vec![
                    at_least_zero.clone(),
                    below_one.clone(),
                ]))),
            ]),
            DataRange::Intersection(vec![
                at_least_zero,
                below_one,
                DataRange::Complement(Box::new(DataRange::OneOf(vec![
                    rational("1/3"),
                    rational("2/3"),
                ]))),
            ]),
        ];

        for range in cases {
            let domain = solve_dense_range(&range, &registry, 32).unwrap();
            for numerator in -12..=12 {
                let literal = rational(&format!("{numerator}/6"));
                let value = ExactRational::from_fraction_lexical(&literal.lexical).unwrap();
                let actual = domain
                    .intervals
                    .iter()
                    .any(|interval| interval.contains(&value));
                assert_eq!(
                    actual,
                    range.satisfies(&literal, &registry).unwrap(),
                    "range={range:?}, value={literal:?}"
                );
            }
        }
    }
}
