//! Joint exact numeric constraints with equality, disequality and maxima.
//!
//! Equality classes intersect their symbolic domains before value selection.
//! The carrier of a merged class is the narrowest participating value space:
//! integer, decimal, rational, then real. This permits exact cross-datatype
//! equality without filling a discrete domain with values from a wider one.
//!
//! For a vertex with d disequality neighbours, retaining any d+1 domain values
//! (or the entire domain when smaller) preserves satisfiability: keep a model's
//! small-domain assignments, then greedily recolour the truncated vertices.
//! This theorem applies to both discrete and dense exact domains. The retained
//! values are not an exhaustive domain for any other rule.
//!
//! Cancellation-aware entry points accept a caller-owned callback rather than
//! depending on a runtime or service token type. Cancellation is a distinct
//! unknown cause; it can never prove satisfiability or unsatisfiability.

use super::constraints::{
    CertifiedValueKey, DEFAULT_FINITE_DOMAIN_LIMIT, FiniteDomainUnknown, certified_value_key,
    solve_finite_range,
};
use super::dense::{
    DEFAULT_DENSE_INTERVAL_LIMIT, DenseCarrier, DenseDomain, DenseDomainUnknown, DenseStratum,
    numeric_literal_value, project_dense_range, value_literal,
};
use super::foreign::ForeignDomain;
use super::integer::{
    DEFAULT_INTEGER_INTERVAL_LIMIT, IntegerDomain, IntegerDomainUnknown, project_integer_range,
};
use super::rational::ExactRational;
use super::{CheckerError, CheckerRegistry, DataRange, Datatype, Literal};
use std::collections::{BTreeMap, BTreeSet};

mod matching;
mod maxima;
pub use maxima::QualifiedIntegerMaximum;

/// Bounds preprocessing, candidate storage, and backtracking independently.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub struct JointIntegerLimits {
    /// Caller limit, additionally capped at 256 to bound recursion depth.
    pub variables: usize,
    pub relations: usize,
    pub search_steps: usize,
    /// Maximum UTF-8 bytes in the retained candidate literals.
    pub candidate_bytes: usize,
}

impl Default for JointIntegerLimits {
    fn default() -> Self {
        Self {
            variables: 64,
            relations: 4096,
            search_steps: 100_000,
            candidate_bytes: 1_048_576,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum JointIntegerUnknown {
    /// The caller's cooperative cancellation callback became terminal.
    Cancelled,
    VariableLimit,
    RelationLimit,
    InvalidVariable(usize),
    Domain(IntegerDomainUnknown),
    DenseDomain(DenseDomainUnknown),
    FiniteDomain(FiniteDomainUnknown),
    Checker(CheckerError),
    IncompatibleCarriers,
    CandidateIdentity(Literal),
    SearchLimit,
    CandidateLimit,
    BranchDepthLimit,
    /// The expression can contain values from an unsupported/custom literal
    /// space after every represented carrier has been exhausted.
    UnrepresentedLiteralSpace,
}

/// One complete assignment, in input-variable order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct JointIntegerSolution {
    pub values: Vec<Literal>,
    /// Per-variable certificate: true only for a singleton input equality domain.
    /// Branch-local narrowing or equality choices never establish forcedness.
    pub forced: Vec<bool>,
    /// False only when every merged domain is a singleton. A model choice
    /// cannot justify refuting additional constraints outside this problem.
    pub has_choices: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum JointIntegerOutcome {
    Satisfiable(JointIntegerSolution),
    Unsatisfiable,
    Unknown(JointIntegerUnknown),
}

/// Carrier-neutral names for new callers. The legacy integer names remain
/// source compatible because the solver now strictly extends their envelope.
pub type JointNumericLimits = JointIntegerLimits;
pub type JointNumericUnknown = JointIntegerUnknown;
pub type JointNumericSolution = JointIntegerSolution;
pub type JointNumericOutcome = JointIntegerOutcome;
pub type QualifiedNumericMaximum = QualifiedIntegerMaximum;

/// Carrier-neutral names for callers that include nonnumeric value spaces.
pub type JointDataLimits = JointIntegerLimits;
pub type JointDataUnknown = JointIntegerUnknown;
pub type JointDataSolution = JointIntegerSolution;
pub type JointDataOutcome = JointIntegerOutcome;
pub type QualifiedDataMaximum = QualifiedIntegerMaximum;

/// Count IEEE- or temporal-containing ranges through the same certified Boolean
/// projection used for witness construction. This lets the tableau refute a
/// large minimum before allocating a variable for every required value.
/// Unsupported/resource-limited projections and any uncounted carrier remain
/// unknown; no sampled witness count is used as an upper bound.
pub(super) fn ordered_foreign_max_cardinality(range: &DataRange) -> Option<u128> {
    let mut pending = vec![range];
    let mut visited = 0usize;
    let mut ordered = false;
    while let Some(part) = pending.pop() {
        visited += 1;
        if visited > 4096 {
            return None;
        }
        match part {
            DataRange::Datatype(datatype) | DataRange::Restriction { base: datatype, .. } => {
                ordered |= matches!(
                    datatype,
                    Datatype::DateTime
                        | Datatype::DateTimeStamp
                        | Datatype::Float
                        | Datatype::Double
                );
            }
            DataRange::OneOf(values) => {
                ordered |= values.iter().take(4096).any(|value| {
                    matches!(
                        value.datatype,
                        Datatype::DateTime
                            | Datatype::DateTimeStamp
                            | Datatype::Float
                            | Datatype::Double
                    )
                });
            }
            DataRange::Intersection(parts) | DataRange::Union(parts) => {
                if parts.len() > 4096usize.saturating_sub(visited) {
                    return None;
                }
                pending.extend(parts);
            }
            DataRange::Complement(inner) => pending.push(inner),
        }
        if ordered {
            break;
        }
    }
    if !ordered {
        return None;
    }
    let domain = DataDomain::project(range, &CheckerRegistry::new(), 0, &mut 4096).ok()?;
    if !domain.numeric.is_empty() || domain.residual != OutsideNumeric::Empty {
        return None;
    }
    domain.foreign.finite_cardinality().map(|size| size as u128)
}

#[derive(Clone, Debug)]
struct NumericDomain {
    carrier: NumericCarrier,
    integer: IntegerDomain,
    decimal_noninteger: DenseDomain,
    rational_nondecimal: DenseDomain,
    real_irrational: DenseDomain,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum NumericCarrier {
    Integer,
    Decimal,
    Rational,
    Real,
}

impl NumericCarrier {
    fn for_datatype(datatype: &Datatype) -> Option<Self> {
        if datatype.is_integer_family() {
            Some(Self::Integer)
        } else {
            match datatype {
                Datatype::Decimal => Some(Self::Decimal),
                Datatype::OwlRational => Some(Self::Rational),
                Datatype::OwlReal => Some(Self::Real),
                _ => None,
            }
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum OutsideNumeric {
    Empty,
    All,
    Unknown,
}

impl OutsideNumeric {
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

/// Product of the exact numeric strata, represented nonnumeric carriers, and
/// the residue of literal spaces outside the built-in map. The residue keeps
/// complement over `rdfs:Literal` sound: an empty represented product is a
/// contradiction only when no custom value space can remain.
#[derive(Clone, Debug)]
struct DataDomain {
    numeric: NumericDomain,
    foreign: ForeignDomain,
    residual: OutsideNumeric,
}

impl DataDomain {
    fn solve(range: &DataRange, registry: &CheckerRegistry) -> Result<Self, JointDataUnknown> {
        if let Ok(finite) = solve_finite_range(range, registry, DEFAULT_FINITE_DOMAIN_LIMIT) {
            return Self::points(finite.values(), registry);
        }
        Self::project(range, registry, 0, &mut 4096)
    }

    fn empty() -> Self {
        Self {
            numeric: NumericDomain::empty(),
            foreign: ForeignDomain::empty(),
            residual: OutsideNumeric::Empty,
        }
    }

    fn all() -> Self {
        Self {
            numeric: NumericDomain::all(),
            foreign: ForeignDomain::all(),
            residual: OutsideNumeric::All,
        }
    }

    fn project(
        range: &DataRange,
        registry: &CheckerRegistry,
        depth: usize,
        remaining: &mut usize,
    ) -> Result<Self, JointDataUnknown> {
        *remaining = remaining
            .checked_sub(1)
            .ok_or(JointIntegerUnknown::DenseDomain(
                DenseDomainUnknown::WorkLimit,
            ))?;
        if depth > 64 {
            return Err(JointIntegerUnknown::DenseDomain(
                DenseDomainUnknown::DepthLimit,
            ));
        }
        match range {
            DataRange::Datatype(datatype) => Self::datatype(datatype, registry),
            DataRange::Restriction { base, facets } => {
                if base.is_decimal_family()
                    || matches!(base, Datatype::OwlRational | Datatype::OwlReal)
                {
                    return Ok(Self {
                        numeric: NumericDomain::numeric_leaf(range, base, registry)?,
                        foreign: ForeignDomain::empty(),
                        residual: OutsideNumeric::Empty,
                    });
                }
                if facets.is_empty() {
                    return Self::datatype(base, registry);
                }
                if let Some(foreign) = ForeignDomain::restriction(base, facets)
                    .map_err(JointIntegerUnknown::FiniteDomain)?
                {
                    return Ok(Self {
                        numeric: NumericDomain::empty(),
                        foreign,
                        residual: OutsideNumeric::Empty,
                    });
                }
                Err(JointIntegerUnknown::FiniteDomain(
                    FiniteDomainUnknown::UnsupportedFacet(facets[0].0),
                ))
            }
            DataRange::OneOf(values) => Self::points(values, registry),
            DataRange::Intersection(parts) | DataRange::Union(parts) => {
                let intersection = matches!(range, DataRange::Intersection(_));
                let mut domain = if intersection {
                    Self::all()
                } else {
                    Self::empty()
                };
                for part in parts {
                    let next = Self::project(part, registry, depth + 1, remaining)?;
                    domain = if intersection {
                        domain.intersection(&next)?
                    } else {
                        domain.union(next)?
                    };
                }
                Ok(domain)
            }
            DataRange::Complement(inner) => {
                Ok(Self::project(inner, registry, depth + 1, remaining)?.complement()?)
            }
        }
    }

    fn datatype(datatype: &Datatype, registry: &CheckerRegistry) -> Result<Self, JointDataUnknown> {
        if datatype.is_decimal_family()
            || matches!(datatype, Datatype::OwlRational | Datatype::OwlReal)
        {
            let range = DataRange::Datatype(datatype.clone());
            return Ok(Self {
                numeric: NumericDomain::numeric_leaf(&range, datatype, registry)?,
                foreign: ForeignDomain::empty(),
                residual: OutsideNumeric::Empty,
            });
        }
        if *datatype == Datatype::RdfsLiteral {
            return Ok(Self::all());
        }
        let Some(foreign) = ForeignDomain::datatype(datatype) else {
            return Err(JointIntegerUnknown::FiniteDomain(
                FiniteDomainUnknown::UnsupportedDatatype(datatype.clone()),
            ));
        };
        Ok(Self {
            numeric: NumericDomain::empty(),
            foreign,
            residual: OutsideNumeric::Empty,
        })
    }

    fn points(values: &[Literal], registry: &CheckerRegistry) -> Result<Self, JointDataUnknown> {
        for value in values {
            certified_value_key(value, registry).map_err(JointIntegerUnknown::FiniteDomain)?;
        }
        let range = DataRange::OneOf(values.to_vec());
        Ok(Self {
            numeric: NumericDomain::numeric_points(&range, registry)?,
            foreign: ForeignDomain::points(values, registry)
                .map_err(JointIntegerUnknown::FiniteDomain)?,
            residual: OutsideNumeric::Empty,
        })
    }

    fn is_empty(&self) -> Result<bool, JointDataUnknown> {
        if !self.numeric.is_empty() || !self.foreign.is_empty() {
            return Ok(false);
        }
        match self.residual {
            OutsideNumeric::Empty => Ok(true),
            OutsideNumeric::All | OutsideNumeric::Unknown => {
                Err(JointIntegerUnknown::UnrepresentedLiteralSpace)
            }
        }
    }

    fn is_singleton(&self) -> bool {
        if self.residual != OutsideNumeric::Empty {
            return false;
        }
        let numeric_empty = self.numeric.is_empty();
        let foreign_size = self.foreign.finite_cardinality();
        (self.numeric.is_singleton() && foreign_size == Some(0))
            || (numeric_empty && foreign_size == Some(1))
    }

    fn has_outside_numeric(&self) -> bool {
        !self.foreign.is_empty() || self.residual != OutsideNumeric::Empty
    }

    fn intersection(&self, other: &Self) -> Result<Self, JointDataUnknown> {
        Ok(Self {
            numeric: self.numeric.intersection(&other.numeric)?,
            foreign: self
                .foreign
                .intersection(&other.foreign)
                .map_err(JointIntegerUnknown::FiniteDomain)?,
            residual: self.residual.intersection(other.residual),
        })
    }

    fn union(self, other: Self) -> Result<Self, JointDataUnknown> {
        Ok(Self {
            numeric: self.numeric.union(other.numeric)?,
            foreign: self
                .foreign
                .union(&other.foreign)
                .map_err(JointIntegerUnknown::FiniteDomain)?,
            residual: self.residual.union(other.residual),
        })
    }

    fn complement(self) -> Result<Self, JointDataUnknown> {
        Ok(Self {
            numeric: self.numeric.complement()?,
            foreign: self
                .foreign
                .complement()
                .map_err(JointIntegerUnknown::FiniteDomain)?,
            residual: self.residual.complement(),
        })
    }

    fn split(
        &self,
        range: &DataRange,
        registry: &CheckerRegistry,
    ) -> Result<(Self, Self), JointDataUnknown> {
        let qualifier = Self::solve(range, registry)?;
        let outside_qualifier = qualifier.clone().complement()?;
        Ok((
            self.intersection(&qualifier)?,
            self.intersection(&outside_qualifier)?,
        ))
    }

    fn candidate_values(
        &self,
        limit: usize,
        byte_budget: usize,
        registry: &CheckerRegistry,
    ) -> Result<Vec<DataCandidate>, JointDataUnknown> {
        let mut candidates = self
            .numeric
            .candidate_values(limit, registry)?
            .into_iter()
            .map(|candidate| DataCandidate {
                literal: candidate.literal,
                key: CertifiedValueKey::Numeric(candidate.key),
            })
            .collect::<Vec<_>>();
        let numeric_bytes = candidates
            .iter()
            .try_fold(0usize, |total, candidate| {
                total.checked_add(candidate.literal.lexical.len())
            })
            .ok_or(JointIntegerUnknown::CandidateLimit)?;
        if candidates.len() < limit {
            candidates.extend(
                self.foreign
                    .candidate_values(
                        limit - candidates.len(),
                        byte_budget.saturating_sub(numeric_bytes),
                        registry,
                    )
                    .map_err(JointIntegerUnknown::FiniteDomain)?
                    .into_iter()
                    .map(|(literal, key)| DataCandidate { literal, key }),
            );
        }
        if candidates.len() < limit && self.residual != OutsideNumeric::Empty {
            return Err(JointIntegerUnknown::UnrepresentedLiteralSpace);
        }
        Ok(candidates)
    }

    fn literal_for_candidate(
        &self,
        candidate: &DataCandidate,
        registry: &CheckerRegistry,
    ) -> Option<Literal> {
        match &candidate.key {
            CertifiedValueKey::Numeric(value) => self.numeric.literal_for_value(value),
            key => self.foreign.literal_for_key(key, registry).or_else(|| {
                self.foreign
                    .contains_key(key)
                    .then(|| candidate.literal.clone())
            }),
        }
    }
}

impl NumericDomain {
    fn empty() -> Self {
        Self {
            carrier: NumericCarrier::Integer,
            integer: IntegerDomain::empty(),
            decimal_noninteger: DenseDomain::empty(DenseCarrier::Decimal),
            rational_nondecimal: DenseDomain::empty(DenseCarrier::Rational),
            real_irrational: DenseDomain::empty(DenseCarrier::Real),
        }
    }

    fn numeric_leaf(
        range: &DataRange,
        base: &Datatype,
        registry: &CheckerRegistry,
    ) -> Result<Self, JointIntegerUnknown> {
        let integer = project_integer_range(range, registry, DEFAULT_INTEGER_INTERVAL_LIMIT)
            .map_err(JointIntegerUnknown::Domain)?;
        let decimal_noninteger = if matches!(
            base,
            Datatype::Decimal | Datatype::OwlRational | Datatype::OwlReal
        ) {
            project_dense_range(
                range,
                DenseCarrier::Decimal,
                registry,
                DEFAULT_DENSE_INTERVAL_LIMIT,
            )
            .map_err(JointIntegerUnknown::DenseDomain)?
        } else {
            DenseDomain::empty(DenseCarrier::Decimal)
        };
        let rational_nondecimal = if matches!(base, Datatype::OwlRational | Datatype::OwlReal) {
            project_dense_range(
                range,
                DenseCarrier::Rational,
                registry,
                DEFAULT_DENSE_INTERVAL_LIMIT,
            )
            .map_err(JointIntegerUnknown::DenseDomain)?
        } else {
            DenseDomain::empty(DenseCarrier::Rational)
        };
        let real_irrational = if matches!(base, Datatype::OwlReal) {
            project_dense_range(
                range,
                DenseCarrier::Real,
                registry,
                DEFAULT_DENSE_INTERVAL_LIMIT,
            )
            .map_err(JointIntegerUnknown::DenseDomain)?
        } else {
            DenseDomain::empty(DenseCarrier::Real)
        };
        Ok(Self {
            carrier: NumericCarrier::for_datatype(base).expect("numeric base has a carrier"),
            integer,
            decimal_noninteger,
            rational_nondecimal,
            real_irrational,
        })
    }

    fn numeric_points(
        range: &DataRange,
        registry: &CheckerRegistry,
    ) -> Result<Self, JointIntegerUnknown> {
        let mut values = Vec::new();
        let mut numeric_literals = Vec::new();
        let mut carrier = NumericCarrier::Integer;
        if let DataRange::OneOf(literals) = range {
            for literal in literals {
                if let Some(value) = numeric_literal_value(literal, registry)
                    .map_err(JointIntegerUnknown::DenseDomain)?
                {
                    let value_carrier = if value.is_integer() {
                        NumericCarrier::Integer
                    } else if value.decimal_value().is_some() {
                        NumericCarrier::Decimal
                    } else {
                        NumericCarrier::Rational
                    };
                    values.push(value);
                    numeric_literals.push(literal.clone());
                    carrier = carrier.max(value_carrier);
                }
            }
        }
        let numeric_range = DataRange::OneOf(numeric_literals);
        Ok(Self {
            carrier,
            integer: project_integer_range(
                &numeric_range,
                registry,
                DEFAULT_INTEGER_INTERVAL_LIMIT,
            )
            .map_err(JointIntegerUnknown::Domain)?,
            decimal_noninteger: DenseDomain::points(
                DenseCarrier::Decimal,
                values.clone(),
                DEFAULT_DENSE_INTERVAL_LIMIT,
            )
            .map_err(JointIntegerUnknown::DenseDomain)?,
            rational_nondecimal: DenseDomain::points(
                DenseCarrier::Rational,
                values.clone(),
                DEFAULT_DENSE_INTERVAL_LIMIT,
            )
            .map_err(JointIntegerUnknown::DenseDomain)?,
            real_irrational: DenseDomain::points(
                DenseCarrier::Real,
                values,
                DEFAULT_DENSE_INTERVAL_LIMIT,
            )
            .map_err(JointIntegerUnknown::DenseDomain)?,
        })
    }

    fn all() -> Self {
        Self {
            carrier: NumericCarrier::Real,
            integer: IntegerDomain::all(),
            decimal_noninteger: DenseDomain::all(DenseCarrier::Decimal),
            rational_nondecimal: DenseDomain::all(DenseCarrier::Rational),
            real_irrational: DenseDomain::all(DenseCarrier::Real),
        }
    }

    fn is_empty(&self) -> bool {
        self.integer.is_empty()
            && self
                .decimal_noninteger
                .stratum_is_empty(DenseStratum::DecimalNonInteger)
            && self
                .rational_nondecimal
                .stratum_is_empty(DenseStratum::RationalNonDecimal)
            && self
                .real_irrational
                .stratum_is_empty(DenseStratum::RealIrrational)
    }

    fn is_singleton(&self) -> bool {
        let Some(integer_size) = self.integer.cardinality() else {
            return false;
        };
        let one = 1u8.into();
        if integer_size > one {
            return false;
        }
        let mut total = usize::from(integer_size == one);
        for cardinality in [
            self.decimal_noninteger
                .stratum_finite_cardinality(DenseStratum::DecimalNonInteger),
            self.rational_nondecimal
                .stratum_finite_cardinality(DenseStratum::RationalNonDecimal),
            self.real_irrational
                .stratum_finite_cardinality(DenseStratum::RealIrrational),
        ] {
            let Some(cardinality) = cardinality else {
                return false;
            };
            total = total.saturating_add(cardinality as usize);
            if total > 1 {
                return false;
            }
        }
        total == 1
    }

    fn intersection(&self, other: &Self) -> Result<Self, JointIntegerUnknown> {
        Ok(Self {
            carrier: self.carrier.min(other.carrier),
            integer: self
                .integer
                .intersection(&other.integer, DEFAULT_INTEGER_INTERVAL_LIMIT)
                .map_err(JointIntegerUnknown::Domain)?,
            decimal_noninteger: self
                .decimal_noninteger
                .intersection(&other.decimal_noninteger, DEFAULT_DENSE_INTERVAL_LIMIT)
                .map_err(JointIntegerUnknown::DenseDomain)?,
            rational_nondecimal: self
                .rational_nondecimal
                .intersection(&other.rational_nondecimal, DEFAULT_DENSE_INTERVAL_LIMIT)
                .map_err(JointIntegerUnknown::DenseDomain)?,
            real_irrational: self
                .real_irrational
                .intersection(&other.real_irrational, DEFAULT_DENSE_INTERVAL_LIMIT)
                .map_err(JointIntegerUnknown::DenseDomain)?,
        })
    }

    fn union(self, other: Self) -> Result<Self, JointIntegerUnknown> {
        Ok(Self {
            carrier: self.carrier.max(other.carrier),
            integer: self
                .integer
                .union(other.integer, DEFAULT_INTEGER_INTERVAL_LIMIT)
                .map_err(JointIntegerUnknown::Domain)?,
            decimal_noninteger: self
                .decimal_noninteger
                .union(other.decimal_noninteger, DEFAULT_DENSE_INTERVAL_LIMIT)
                .map_err(JointIntegerUnknown::DenseDomain)?,
            rational_nondecimal: self
                .rational_nondecimal
                .union(other.rational_nondecimal, DEFAULT_DENSE_INTERVAL_LIMIT)
                .map_err(JointIntegerUnknown::DenseDomain)?,
            real_irrational: self
                .real_irrational
                .union(other.real_irrational, DEFAULT_DENSE_INTERVAL_LIMIT)
                .map_err(JointIntegerUnknown::DenseDomain)?,
        })
    }

    fn complement(self) -> Result<Self, JointIntegerUnknown> {
        Ok(Self {
            // Complement is relative to the complete numeric universe. Its
            // operand's lexical carrier must not narrow model reification;
            // an enclosing intersection will select the actual carrier.
            carrier: NumericCarrier::Real,
            integer: self
                .integer
                .complement(DEFAULT_INTEGER_INTERVAL_LIMIT)
                .map_err(JointIntegerUnknown::Domain)?,
            decimal_noninteger: self
                .decimal_noninteger
                .complement(DEFAULT_DENSE_INTERVAL_LIMIT)
                .map_err(JointIntegerUnknown::DenseDomain)?,
            rational_nondecimal: self
                .rational_nondecimal
                .complement(DEFAULT_DENSE_INTERVAL_LIMIT)
                .map_err(JointIntegerUnknown::DenseDomain)?,
            real_irrational: self
                .real_irrational
                .complement(DEFAULT_DENSE_INTERVAL_LIMIT)
                .map_err(JointIntegerUnknown::DenseDomain)?,
        })
    }

    fn candidate_values(
        &self,
        limit: usize,
        registry: &CheckerRegistry,
    ) -> Result<Vec<NumericCandidate>, JointIntegerUnknown> {
        let mut values: Vec<Literal> = self.integer.candidate_values(limit).collect();
        for (domain, stratum) in [
            (&self.decimal_noninteger, DenseStratum::DecimalNonInteger),
            (&self.rational_nondecimal, DenseStratum::RationalNonDecimal),
            (&self.real_irrational, DenseStratum::RealIrrational),
        ] {
            if values.len() == limit {
                break;
            }
            values.extend(
                domain
                    .stratum_candidate_values(stratum, limit - values.len(), registry)
                    .map_err(JointIntegerUnknown::DenseDomain)?,
            );
        }
        values
            .into_iter()
            .map(|literal| {
                let key = numeric_identity(&literal)
                    .ok_or_else(|| JointIntegerUnknown::CandidateIdentity(literal.clone()))?;
                Ok(NumericCandidate { literal, key })
            })
            .collect()
    }

    fn literal_for_value(&self, value: &ExactRational) -> Option<Literal> {
        let contained = value.is_integer() && self.integer.contains(&value.floor())
            || self
                .decimal_noninteger
                .stratum_contains(DenseStratum::DecimalNonInteger, value)
            || self
                .rational_nondecimal
                .stratum_contains(DenseStratum::RationalNonDecimal, value);
        if !contained {
            return None;
        }
        match self.carrier {
            NumericCarrier::Integer => value
                .is_integer()
                .then(|| Literal::int_literal(value.floor().to_string())),
            NumericCarrier::Decimal => value_literal(value, DenseCarrier::Decimal),
            NumericCarrier::Rational => value_literal(value, DenseCarrier::Rational),
            NumericCarrier::Real => value_literal(value, DenseCarrier::Real),
        }
    }
}

fn numeric_identity(literal: &Literal) -> Option<ExactRational> {
    match literal.datatype {
        Datatype::OwlRational => ExactRational::from_fraction_lexical(&literal.lexical),
        Datatype::OwlReal => ExactRational::from_decimal_lexical(&literal.lexical),
        _ if literal.datatype.is_decimal_family() => {
            ExactRational::from_decimal_lexical(&literal.lexical)
        }
        _ => None,
    }
}

#[derive(Clone, Debug)]
struct NumericCandidate {
    literal: Literal,
    key: ExactRational,
}

#[derive(Clone, Debug)]
struct DataCandidate {
    literal: Literal,
    key: CertifiedValueKey,
}

/// Solve a finite network of exact numeric variables. Relation endpoints are
/// zero-based indices into `ranges`. Unsatisfiable is a proof about precisely
/// these constraints; a solution is a witness, not an entailment claim.
#[must_use]
pub fn solve_numeric_constraints(
    ranges: &[DataRange],
    equalities: &[(usize, usize)],
    disequalities: &[(usize, usize)],
    registry: &CheckerRegistry,
    limits: JointNumericLimits,
) -> JointNumericOutcome {
    solve_numeric_constraints_with_maxima(ranges, equalities, disequalities, &[], registry, limits)
}

#[must_use]
pub fn solve_numeric_constraints_with_maxima(
    ranges: &[DataRange],
    equalities: &[(usize, usize)],
    disequalities: &[(usize, usize)],
    maxima: &[QualifiedNumericMaximum],
    registry: &CheckerRegistry,
    limits: JointNumericLimits,
) -> JointNumericOutcome {
    solve_numeric_constraints_with_maxima_and_cancel(
        ranges,
        equalities,
        disequalities,
        maxima,
        registry,
        limits,
        &mut || false,
    )
}

/// Cancellation-aware exact numeric solver. The callback is polled before
/// preprocessing, at every recursive search entry, and periodically while
/// consuming the bounded matching/search budget.
#[must_use]
pub fn solve_numeric_constraints_with_maxima_and_cancel(
    ranges: &[DataRange],
    equalities: &[(usize, usize)],
    disequalities: &[(usize, usize)],
    maxima: &[QualifiedNumericMaximum],
    registry: &CheckerRegistry,
    limits: JointNumericLimits,
    cancelled: &mut dyn FnMut() -> bool,
) -> JointNumericOutcome {
    match solve(
        ranges,
        equalities,
        disequalities,
        maxima,
        registry,
        limits,
        false,
        cancelled,
    ) {
        Ok(Some(solution)) => JointIntegerOutcome::Satisfiable(solution),
        Ok(None) => JointIntegerOutcome::Unsatisfiable,
        Err(reason) => JointIntegerOutcome::Unknown(reason),
    }
}

/// Solve a finite relational network over every represented OWL built-in value
/// space. Exact numeric strata and finite/cofinite foreign carriers share the
/// same equality, disequality, Hall matching and qualified-maximum engine.
#[must_use]
pub fn solve_data_constraints(
    ranges: &[DataRange],
    equalities: &[(usize, usize)],
    disequalities: &[(usize, usize)],
    registry: &CheckerRegistry,
    limits: JointDataLimits,
) -> JointDataOutcome {
    solve_data_constraints_with_maxima(ranges, equalities, disequalities, &[], registry, limits)
}

#[must_use]
pub fn solve_data_constraints_with_maxima(
    ranges: &[DataRange],
    equalities: &[(usize, usize)],
    disequalities: &[(usize, usize)],
    maxima: &[QualifiedDataMaximum],
    registry: &CheckerRegistry,
    limits: JointDataLimits,
) -> JointDataOutcome {
    solve_data_constraints_with_maxima_and_cancel(
        ranges,
        equalities,
        disequalities,
        maxima,
        registry,
        limits,
        &mut || false,
    )
}

type JointSolveCacheKey = (
    Vec<DataRange>,
    Vec<(usize, usize)>,
    Vec<(usize, usize)>,
    Vec<QualifiedDataMaximum>,
    JointDataLimits,
);

std::thread_local! {
    static JOINT_SOLVE_CACHE: std::cell::RefCell<
        crate::FxMap<JointSolveCacheKey, (JointDataOutcome, usize)>,
    > = std::cell::RefCell::new(crate::FxMap::default());
}

/// Cancellation-aware carrier-neutral solver. Cancellation is reported as
/// `Unknown(Cancelled)` and never as satisfiable or unsatisfiable.
#[must_use]
pub fn solve_data_constraints_with_maxima_and_cancel(
    ranges: &[DataRange],
    equalities: &[(usize, usize)],
    disequalities: &[(usize, usize)],
    maxima: &[QualifiedDataMaximum],
    registry: &CheckerRegistry,
    limits: JointDataLimits,
    cancelled: &mut dyn FnMut() -> bool,
) -> JointDataOutcome {
    let key: JointSolveCacheKey = (
        ranges.to_vec(),
        equalities.to_vec(),
        disequalities.to_vec(),
        maxima.to_vec(),
        limits,
    );
    if let Some((cached, poll_count)) =
        JOINT_SOLVE_CACHE.with(|cache| cache.borrow().get(&key).cloned())
    {
        for _ in 0..poll_count.max(1) {
            if cancelled() {
                return JointIntegerOutcome::Unknown(JointIntegerUnknown::Cancelled);
            }
        }
        return cached;
    }
    let mut polls = 0usize;
    let mut counting_cancel = || {
        polls = polls.saturating_add(1);
        cancelled()
    };
    let outcome = match solve(
        ranges,
        equalities,
        disequalities,
        maxima,
        registry,
        limits,
        true,
        &mut counting_cancel,
    ) {
        Ok(Some(solution)) => JointIntegerOutcome::Satisfiable(solution),
        Ok(None) => JointIntegerOutcome::Unsatisfiable,
        Err(reason) => JointIntegerOutcome::Unknown(reason),
    };
    if !matches!(
        outcome,
        JointIntegerOutcome::Unknown(JointIntegerUnknown::Cancelled)
    ) {
        JOINT_SOLVE_CACHE.with(|cache| {
            let mut map = cache.borrow_mut();
            if map.len() >= 2_048 {
                map.clear();
            }
            map.insert(key, (outcome.clone(), polls));
        });
    }
    outcome
}

/// Backwards-compatible entry point. It now accepts every exact numeric
/// carrier while retaining the former result and budget types.
#[must_use]
pub fn solve_integer_constraints(
    ranges: &[DataRange],
    equalities: &[(usize, usize)],
    disequalities: &[(usize, usize)],
    registry: &CheckerRegistry,
    limits: JointIntegerLimits,
) -> JointIntegerOutcome {
    legacy_integer_outcome(solve_numeric_constraints(
        ranges,
        equalities,
        disequalities,
        registry,
        limits,
    ))
}

#[must_use]
pub fn solve_integer_constraints_with_maxima(
    ranges: &[DataRange],
    equalities: &[(usize, usize)],
    disequalities: &[(usize, usize)],
    maxima: &[QualifiedIntegerMaximum],
    registry: &CheckerRegistry,
    limits: JointIntegerLimits,
) -> JointIntegerOutcome {
    legacy_integer_outcome(solve_numeric_constraints_with_maxima(
        ranges,
        equalities,
        disequalities,
        maxima,
        registry,
        limits,
    ))
}

fn legacy_integer_outcome(outcome: JointNumericOutcome) -> JointIntegerOutcome {
    match outcome {
        JointIntegerOutcome::Unknown(JointIntegerUnknown::DenseDomain(
            DenseDomainUnknown::OutsideCarrier,
        )) => JointIntegerOutcome::Unknown(JointIntegerUnknown::Domain(
            IntegerDomainUnknown::NonIntegerDomain,
        )),
        outcome => outcome,
    }
}

fn root(parents: &[usize], mut index: usize) -> usize {
    while parents[index] != index {
        index = parents[index];
    }
    index
}

#[derive(Clone)]
struct DataState {
    domains: Vec<DataDomain>,
    parents: Vec<usize>,
}

fn solve(
    ranges: &[DataRange],
    equalities: &[(usize, usize)],
    disequalities: &[(usize, usize)],
    maxima: &[QualifiedNumericMaximum],
    registry: &CheckerRegistry,
    limits: JointNumericLimits,
    allow_foreign: bool,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<Option<JointNumericSolution>, JointNumericUnknown> {
    let mut budget = SearchBudget::new(limits.search_steps, cancelled);
    budget.checkpoint()?;
    let n = ranges.len();
    if n > limits.variables.min(256) {
        return Err(JointIntegerUnknown::VariableLimit);
    }
    let relations = maxima.iter().fold(
        equalities.len().saturating_add(disequalities.len()),
        |total, maximum| {
            total
                .saturating_add(1)
                .saturating_add(maximum.variables.len())
        },
    );
    if relations > limits.relations {
        return Err(JointIntegerUnknown::RelationLimit);
    }
    for &(a, b) in equalities.iter().chain(disequalities) {
        budget.checkpoint()?;
        for index in [a, b] {
            if index >= n {
                return Err(JointIntegerUnknown::InvalidVariable(index));
            }
        }
    }
    for maximum in maxima {
        budget.checkpoint()?;
        for &index in &maximum.variables {
            if index >= n {
                return Err(JointIntegerUnknown::InvalidVariable(index));
            }
        }
    }
    // Validate every domain before proving a contradiction elsewhere.
    let mut domains = Vec::with_capacity(ranges.len());
    for range in ranges {
        budget.checkpoint()?;
        domains.push(DataDomain::solve(range, registry)?);
    }
    if !allow_foreign && domains.iter().any(DataDomain::has_outside_numeric) {
        return Err(JointIntegerUnknown::DenseDomain(
            DenseDomainUnknown::OutsideCarrier,
        ));
    }
    let maxima = maxima::prepare(maxima);
    let mut parents: Vec<_> = (0..n).collect();
    for &(a, b) in equalities {
        budget.checkpoint()?;
        let a = root(&parents, a);
        let b = root(&parents, b);
        parents[a.max(b)] = a.min(b);
    }
    let roots: Vec<_> = (0..n).map(|i| root(&parents, i)).collect();
    for i in 0..n {
        budget.checkpoint()?;
        let r = roots[i];
        if r != i {
            domains[r] = domains[r].intersection(&domains[i])?;
        }
    }
    // Validate each qualifier in every carrier it can constrain before any
    // unrelated contradiction is allowed to produce Unsatisfiable.
    for maximum in &maxima {
        budget.checkpoint()?;
        for &variable in &maximum.variables {
            budget.checkpoint()?;
            let _ = domains[roots[variable]].split(&maximum.range, registry)?;
        }
    }
    let forced: Vec<_> = roots.iter().map(|&r| domains[r].is_singleton()).collect();
    let result = maxima::solve(
        DataState { domains, parents },
        &maxima,
        disequalities,
        registry,
        limits,
        &mut budget,
        0,
    )?;
    Ok(result.map(|mut solution| {
        solution.has_choices = forced.iter().any(|forced| !forced);
        solution.forced = forced;
        solution
    }))
}

fn solve_graph(
    state: &DataState,
    disequalities: &[(usize, usize)],
    registry: &CheckerRegistry,
    limits: JointNumericLimits,
    remaining: &mut SearchBudget<'_>,
) -> Result<Option<JointNumericSolution>, JointNumericUnknown> {
    remaining.checkpoint()?;
    let domains = &state.domains;
    let roots: Vec<_> = (0..domains.len())
        .map(|i| root(&state.parents, i))
        .collect();
    for &r in &roots {
        if domains[r].is_empty()? {
            return Ok(None);
        }
    }
    let classes: BTreeMap<_, _> = roots
        .iter()
        .copied()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .enumerate()
        .map(|(index, r)| (r, index))
        .collect();
    let mut neighbours = vec![BTreeSet::new(); classes.len()];
    for &(a, b) in disequalities {
        let (a, b) = (classes[&roots[a]], classes[&roots[b]]);
        if a == b {
            return Ok(None);
        }
        neighbours[a].insert(b);
        neighbours[b].insert(a);
    }
    let mut candidates = Vec::with_capacity(classes.len());
    let mut class_forced = Vec::with_capacity(classes.len());
    let mut candidate_bytes = 0usize;
    for (&r, &index) in &classes {
        class_forced.push(domains[r].is_singleton());
        let values = domains[r].candidate_values(
            neighbours[index].len() + 1,
            limits.candidate_bytes.saturating_sub(candidate_bytes),
            registry,
        )?;
        for value in &values {
            candidate_bytes = candidate_bytes
                .checked_add(value.literal.lexical.len())
                .and_then(|bytes| {
                    bytes.checked_add(value.literal.lang.as_ref().map_or(0, String::len))
                })
                .filter(|bytes| *bytes <= limits.candidate_bytes)
                .ok_or(JointIntegerUnknown::CandidateLimit)?;
        }
        candidates.push(values);
    }
    let mut assignment = vec![None; classes.len()];
    let core: Vec<_> = candidates
        .iter()
        .zip(&neighbours)
        .map(|(values, adjacent)| values.len() <= adjacent.len())
        .collect();
    if !matching::solve_core(&candidates, &neighbours, &core, &mut assignment, remaining)? {
        return Ok(None);
    }
    for v in 0..candidates.len() {
        if core[v] {
            continue;
        }
        for (index, value) in candidates[v].iter().enumerate() {
            charge(remaining)?;
            let mut allowed = true;
            for &other in &neighbours[v] {
                charge(remaining)?;
                if assignment[other]
                    .is_some_and(|chosen| candidates[other][chosen].key == value.key)
                {
                    allowed = false;
                    break;
                }
            }
            if allowed {
                assignment[v] = Some(index);
                break;
            }
        }
        assert!(
            assignment[v].is_some(),
            "degree+1 distinct candidates guarantee a value"
        );
    }
    let values = roots
        .iter()
        .enumerate()
        .map(|(variable, r)| {
            let class = classes[r];
            let candidate = &candidates[class][assignment[class].expect("complete assignment")];
            domains[variable]
                .literal_for_candidate(candidate, registry)
                .ok_or_else(|| JointIntegerUnknown::CandidateIdentity(candidate.literal.clone()))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let forced: Vec<_> = roots.iter().map(|r| class_forced[classes[r]]).collect();
    let has_choices = forced.iter().any(|forced| !forced);
    Ok(Some(JointIntegerSolution {
        values,
        forced,
        has_choices,
    }))
}

const CANCELLATION_POLL_CHARGES: u16 = 256;

pub(super) struct SearchBudget<'a> {
    remaining: usize,
    charges_until_poll: u16,
    cancelled: &'a mut dyn FnMut() -> bool,
}

impl<'a> SearchBudget<'a> {
    fn new(remaining: usize, cancelled: &'a mut dyn FnMut() -> bool) -> Self {
        Self {
            remaining,
            charges_until_poll: CANCELLATION_POLL_CHARGES,
            cancelled,
        }
    }

    pub(super) fn checkpoint(&mut self) -> Result<(), JointNumericUnknown> {
        if (self.cancelled)() {
            Err(JointIntegerUnknown::Cancelled)
        } else {
            Ok(())
        }
    }
}

fn charge(remaining: &mut SearchBudget<'_>) -> Result<(), JointNumericUnknown> {
    if remaining.charges_until_poll == 0 {
        remaining.checkpoint()?;
        remaining.charges_until_poll = CANCELLATION_POLL_CHARGES;
    }
    remaining.charges_until_poll -= 1;
    remaining.remaining = remaining
        .remaining
        .checked_sub(1)
        .ok_or(JointIntegerUnknown::SearchLimit)?;
    Ok(())
}

fn search(
    candidates: &[Vec<DataCandidate>],
    neighbours: &[BTreeSet<usize>],
    core: &[bool],
    assignment: &mut [Option<usize>],
    remaining: &mut SearchBudget<'_>,
) -> Result<bool, JointNumericUnknown> {
    remaining.checkpoint()?;
    let mut selected: Option<(usize, Vec<usize>)> = None;
    for (v, values) in candidates.iter().enumerate() {
        if !core[v] || assignment[v].is_some() {
            continue;
        }
        let mut available = Vec::new();
        for (index, value) in values.iter().enumerate() {
            charge(remaining)?;
            let mut allowed = true;
            for &other in &neighbours[v] {
                charge(remaining)?;
                if assignment[other]
                    .is_some_and(|chosen| candidates[other][chosen].key == value.key)
                {
                    allowed = false;
                    break;
                }
            }
            if allowed {
                available.push(index);
            }
        }
        if available.is_empty() {
            return Ok(false);
        }
        if selected
            .as_ref()
            .is_none_or(|(_, old)| available.len() < old.len())
        {
            selected = Some((v, available));
        }
    }
    let Some((v, available)) = selected else {
        return Ok(true);
    };
    for value in available {
        assignment[v] = Some(value);
        if search(candidates, neighbours, core, assignment, remaining)? {
            return Ok(true);
        }
        assignment[v] = None;
    }
    Ok(false)
}

#[cfg(test)]
mod cancellation_tests {
    use super::*;
    use std::cell::Cell;

    #[test]
    fn search_budget_polls_cancellation_at_the_bounded_charge_stride() {
        let checks = Cell::new(0);
        let mut cancelled = || {
            checks.set(checks.get() + 1);
            checks.get() == 2
        };
        let mut budget = SearchBudget::new(1_000, &mut cancelled);

        budget.checkpoint().unwrap();
        for _ in 0..CANCELLATION_POLL_CHARGES {
            charge(&mut budget).unwrap();
        }
        assert_eq!(checks.get(), 1);
        assert_eq!(charge(&mut budget), Err(JointIntegerUnknown::Cancelled));
        assert_eq!(checks.get(), 2);
    }
}
