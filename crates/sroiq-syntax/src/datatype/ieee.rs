//! Exact bounded interval algebra over the OWL float and double value spaces.
//!
//! Monotone integer ranks enumerate the IEEE bit patterns from negative infinity
//! through both distinct zero values to positive infinity, followed by one NaN
//! identity. The NaN rank is an internal set index, not an ordering relation.
//! Ordered facets exclude it and compare the two zeros as equal.

use super::checker::{DoubleChecker, FloatChecker};
use super::constraints::{CertifiedValueKey, FiniteDomainUnknown};
use super::{CheckerError, Datatype, Facet, Literal};

const MAX_INTERVALS: usize = 256;
const MAX_FACETS: usize = 4_096;
const MAX_BOUND_BYTES: usize = 65_536;
const MAX_CANDIDATES: usize = 1_048_576;

#[cfg(test)]
mod tests;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Kind {
    Float,
    Double,
}

impl Kind {
    fn from_datatype(datatype: &Datatype) -> Result<Self, FiniteDomainUnknown> {
        match datatype {
            Datatype::Float => Ok(Self::Float),
            Datatype::Double => Ok(Self::Double),
            _ => Err(FiniteDomainUnknown::UnsupportedDatatype(datatype.clone())),
        }
    }

    fn datatype(self) -> Datatype {
        match self {
            Self::Float => Datatype::Float,
            Self::Double => Datatype::Double,
        }
    }

    fn sign(self) -> u64 {
        match self {
            Self::Float => 1 << 31,
            Self::Double => 1 << 63,
        }
    }

    fn mask(self) -> u64 {
        match self {
            Self::Float => u64::from(u32::MAX),
            Self::Double => u64::MAX,
        }
    }

    fn infinity(self) -> u64 {
        match self {
            Self::Float => u64::from(f32::INFINITY.to_bits()),
            Self::Double => f64::INFINITY.to_bits(),
        }
    }

    fn rank(self, bits: u64) -> u64 {
        let magnitude = bits & !self.sign();
        if magnitude > self.infinity() {
            return self.last();
        }
        if bits & self.sign() == 0 {
            bits | self.sign()
        } else {
            !bits & self.mask()
        }
    }

    fn first(self) -> u64 {
        !(self.infinity() | self.sign()) & self.mask()
    }
    fn last(self) -> u64 {
        (self.infinity() | self.sign()) + 1
    }

    fn parse(self, literal: &Literal) -> Result<u64, FiniteDomainUnknown> {
        if literal.datatype != self.datatype() || literal.lang.is_some() {
            return Err(FiniteDomainUnknown::InvalidLiteral(literal.clone()));
        }
        let bits = match self {
            Self::Float => u64::from(
                FloatChecker::parse_value(&literal.lexical)
                    .map_err(FiniteDomainUnknown::Checker)?
                    .to_bits(),
            ),
            Self::Double => DoubleChecker::parse_value(&literal.lexical)
                .map_err(FiniteDomainUnknown::Checker)?
                .to_bits(),
        };
        Ok(self.rank(bits))
    }

    fn key(self, rank: u64) -> CertifiedValueKey {
        let bits = if rank == self.last() {
            match self {
                Self::Float => u64::from(f32::NAN.to_bits()),
                Self::Double => f64::NAN.to_bits(),
            }
        } else if rank & self.sign() == 0 {
            !rank & self.mask()
        } else {
            rank & !self.sign()
        };
        match self {
            Self::Float => CertifiedValueKey::Float(bits as u32),
            Self::Double => CertifiedValueKey::Double(bits),
        }
    }
}

/// A sorted union of disjoint, nonadjacent inclusive IEEE rank intervals.
/// Operations never enumerate the carrier and fail before exceeding 256 intervals.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IeeeDomain {
    kind: Kind,
    intervals: Vec<(u64, u64)>,
}

impl IeeeDomain {
    /// The complete value space, including infinities, both zeros and NaN.
    pub fn for_datatype(datatype: &Datatype) -> Result<Self, FiniteDomainUnknown> {
        let kind = Kind::from_datatype(datatype)?;
        Ok(Self {
            kind,
            intervals: vec![(kind.first(), kind.last())],
        })
    }

    /// The datatype whose distinct value identities this domain contains.
    #[must_use]
    pub fn datatype(&self) -> Datatype {
        self.kind.datatype()
    }

    /// Validate every bound before applying a restriction. NaN bounds produce
    /// the empty set; a later invalid facet still produces an explicit error.
    pub fn restriction(
        datatype: &Datatype,
        facets: &[(Facet, Literal)],
    ) -> Result<Self, FiniteDomainUnknown> {
        let mut result = Self::for_datatype(datatype)?;
        if facets.len() > MAX_FACETS {
            return Err(FiniteDomainUnknown::ValueLimit);
        }
        let mut bytes = 0usize;
        let mut lower = result.kind.first();
        let mut upper = result.kind.last();
        for (facet, bound) in facets {
            if !matches!(
                facet,
                Facet::MinInclusive
                    | Facet::MinExclusive
                    | Facet::MaxInclusive
                    | Facet::MaxExclusive
            ) {
                return Err(FiniteDomainUnknown::UnsupportedFacet(*facet));
            }
            bytes = bytes
                .checked_add(bound.lexical.len())
                .ok_or(FiniteDomainUnknown::ValueLimit)?;
            if bytes > MAX_BOUND_BYTES {
                return Err(FiniteDomainUnknown::ValueLimit);
            }
            let rank = result.kind.parse(bound).map_err(|error| {
                FiniteDomainUnknown::Checker(CheckerError::BadFacetBound {
                    facet: *facet,
                    reason: format!("invalid {datatype:?} bound: {error:?}"),
                })
            })?;
            // Any order facet excludes NaN, even [-INF, INF].
            upper = upper.min(result.kind.last() - 1);
            if rank == result.kind.last() {
                lower = result.kind.last();
                continue;
            }
            let zero = rank == result.kind.sign() - 1 || rank == result.kind.sign();
            let least_equal = if zero { result.kind.sign() - 1 } else { rank };
            let greatest_equal = if zero { result.kind.sign() } else { rank };
            match facet {
                Facet::MinInclusive => lower = lower.max(least_equal),
                Facet::MinExclusive => lower = lower.max(greatest_equal + 1),
                Facet::MaxInclusive => upper = upper.min(greatest_equal),
                Facet::MaxExclusive => upper = upper.min(least_equal - 1),
                _ => unreachable!("facets validated above"),
            }
        }
        result.intervals = if lower <= upper {
            vec![(lower, upper)]
        } else {
            Vec::new()
        };
        Ok(result)
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.intervals.is_empty()
    }

    /// Exact count of OWL identities (all float/double counts fit in u64).
    #[must_use]
    pub fn cardinality(&self) -> u64 {
        self.intervals
            .iter()
            .map(|(lower, upper)| upper - lower + 1)
            .sum()
    }

    pub fn contains_literal(&self, literal: &Literal) -> Result<bool, FiniteDomainUnknown> {
        if literal.datatype != self.datatype() {
            return Ok(false);
        }
        Ok(self.contains_rank(self.kind.parse(literal)?))
    }

    fn contains_rank(&self, rank: u64) -> bool {
        self.intervals
            .iter()
            .any(|&(lower, upper)| lower <= rank && rank <= upper)
    }

    pub(super) fn contains_key(&self, key: &CertifiedValueKey) -> bool {
        let bits = match (self.kind, key) {
            (Kind::Float, CertifiedValueKey::Float(bits)) => u64::from(*bits),
            (Kind::Double, CertifiedValueKey::Double(bits)) => *bits,
            _ => return false,
        };
        self.contains_rank(self.kind.rank(bits))
    }

    pub(super) fn candidates(
        &self,
        limit: usize,
    ) -> Result<impl Iterator<Item = CertifiedValueKey> + '_, FiniteDomainUnknown> {
        if limit > MAX_CANDIDATES {
            return Err(FiniteDomainUnknown::ValueLimit);
        }
        Ok(self
            .intervals
            .iter()
            .flat_map(|&(lower, upper)| lower..=upper)
            .take(limit)
            .map(|rank| self.kind.key(rank)))
    }

    /// Inclusion is exact and compares interval boundaries without sampling.
    #[must_use]
    pub fn is_subset_of(&self, other: &Self) -> bool {
        if self.kind != other.kind {
            return self.is_empty();
        }
        let mut target = 0;
        self.intervals.iter().all(|&(lower, upper)| {
            while target < other.intervals.len() && other.intervals[target].1 < lower {
                target += 1;
            }
            other
                .intervals
                .get(target)
                .is_some_and(|&(lo, hi)| lo <= lower && upper <= hi)
        })
    }

    fn compatible(&self, other: &Self) -> Result<(), FiniteDomainUnknown> {
        if self.kind == other.kind {
            Ok(())
        } else {
            Err(FiniteDomainUnknown::UnsupportedDatatype(other.datatype()))
        }
    }

    fn from_intervals(
        kind: Kind,
        intervals: impl IntoIterator<Item = (u64, u64)>,
    ) -> Result<Self, FiniteDomainUnknown> {
        let mut result: Vec<(u64, u64)> = Vec::new();
        for (lower, upper) in intervals {
            if lower > upper {
                continue;
            }
            if let Some(previous) = result.last_mut() {
                if lower <= previous.1 + 1 {
                    previous.1 = previous.1.max(upper);
                    continue;
                }
            }
            if result.len() == MAX_INTERVALS {
                return Err(FiniteDomainUnknown::ValueLimit);
            }
            result.push((lower, upper));
        }
        Ok(Self {
            kind,
            intervals: result,
        })
    }

    pub fn intersection(&self, other: &Self) -> Result<Self, FiniteDomainUnknown> {
        self.compatible(other)?;
        let (mut left, mut right) = (0, 0);
        let intervals = std::iter::from_fn(|| {
            if left == self.intervals.len() || right == other.intervals.len() {
                return None;
            }
            let (lo, hi) = self.intervals[left];
            let (lo2, hi2) = other.intervals[right];
            if hi <= hi2 {
                left += 1;
            } else {
                right += 1;
            }
            Some((lo.max(lo2), hi.min(hi2)))
        });
        Self::from_intervals(self.kind, intervals)
    }

    pub fn union(&self, other: &Self) -> Result<Self, FiniteDomainUnknown> {
        self.compatible(other)?;
        let mut intervals: Vec<_> = self
            .intervals
            .iter()
            .chain(&other.intervals)
            .copied()
            .collect();
        intervals.sort_unstable();
        Self::from_intervals(self.kind, intervals)
    }

    /// Complement within this datatype, including NaN when excluded by a facet.
    pub fn complement(&self) -> Result<Self, FiniteDomainUnknown> {
        let mut next = self.kind.first();
        let mut gaps = Vec::new();
        for &(lower, upper) in &self.intervals {
            if next < lower {
                gaps.push((next, lower - 1));
            }
            next = upper + 1;
        }
        if next <= self.kind.last() {
            gaps.push((next, self.kind.last()));
        }
        Self::from_intervals(self.kind, gaps)
    }
}

/// Parse a non-NaN `xsd:float` or `xsd:double` literal into its gap-free,
/// strictly order-preserving integer rank over `[-∞, +∞]` (canonicalizing
/// `-0.0` to `+0.0` so numeric equality and ordered facets match IEEE 754 and
/// OWL 2 §4.3 identically, including adjacent discrete floats differing by 1).
#[must_use]
pub fn parse_ieee_order_rank(datatype: &Datatype, lexical: &str) -> Option<i128> {
    match datatype {
        Datatype::Float => {
            let v = FloatChecker::parse_value(lexical).ok()?;
            if v.is_nan() {
                return None;
            }
            let canonical_bits = if v == 0.0 { 0u32 } else { v.to_bits() };
            let raw = Kind::Float.rank(u64::from(canonical_bits));
            let rank = if v < 0.0 { raw + 1 } else { raw };
            Some(i128::from(rank))
        }
        Datatype::Double => {
            let v = DoubleChecker::parse_value(lexical).ok()?;
            if v.is_nan() {
                return None;
            }
            let canonical_bits = if v == 0.0 { 0u64 } else { v.to_bits() };
            let raw = Kind::Double.rank(canonical_bits);
            let rank = if v < 0.0 { raw + 1 } else { raw };
            Some(i128::from(rank))
        }
        _ => None,
    }
}
