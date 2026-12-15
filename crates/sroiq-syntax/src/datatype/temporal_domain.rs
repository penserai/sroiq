//! Exact temporal bulk sets, factored by timezone presence.
//!
//! Zoned intervals describe UTC coordinates crossed with all 1,681 allowed
//! minute offsets. Unzoned intervals describe local coordinates. Ordered
//! facets are uniform over the explicit offsets, so one interval set suffices
//! for that whole product; the foreign-domain layer retains offset-specific
//! finite identity exceptions separately.

use super::constraints::FiniteDomainUnknown;
use super::temporal::TemporalValue;
use super::{CheckerError, Datatype, Facet, Literal};
use bigdecimal::BigDecimal;
use std::cmp::Ordering;

const OFFSET_COUNT: usize = 1_681;
const TIMEZONE_UNCERTAINTY_SECONDS: i64 = 50_400;
const MAX_INTERVALS: usize = 256;
const MAX_OPERATION_WORK: usize = 4_096;
const MAX_BOUND_BYTES: usize = 65_536;
const MAX_CANDIDATE_WORK: usize = 1_048_576;

#[derive(Clone, Debug, Eq, PartialEq)]
struct Endpoint {
    value: BigDecimal,
    inclusive: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Interval {
    lower: Option<Endpoint>,
    upper: Option<Endpoint>,
}

impl Interval {
    fn all() -> Self {
        Self {
            lower: None,
            upper: None,
        }
    }

    fn is_empty(&self) -> bool {
        matches!((&self.lower, &self.upper), (Some(lower), Some(upper))
            if lower.value > upper.value
                || (lower.value == upper.value && !(lower.inclusive && upper.inclusive)))
    }

    fn point(&self) -> Option<&BigDecimal> {
        match (&self.lower, &self.upper) {
            (Some(lower), Some(upper))
                if lower.value == upper.value && lower.inclusive && upper.inclusive =>
            {
                Some(&lower.value)
            }
            _ => None,
        }
    }

    fn contains(&self, value: &BigDecimal) -> bool {
        self.lower
            .as_ref()
            .is_none_or(|bound| value > &bound.value || (bound.inclusive && value == &bound.value))
            && self.upper.as_ref().is_none_or(|bound| {
                value < &bound.value || (bound.inclusive && value == &bound.value)
            })
    }

    fn first_coordinate(&self) -> BigDecimal {
        match (&self.lower, &self.upper) {
            (Some(lower), Some(upper)) => (&lower.value + &upper.value).half(),
            (Some(lower), None) => &lower.value + 1,
            (None, Some(upper)) => &upper.value - 1,
            (None, None) => BigDecimal::from(0),
        }
    }

    fn next_coordinate(&self, previous: &BigDecimal) -> BigDecimal {
        match (&self.lower, &self.upper) {
            (Some(_), Some(upper)) => (previous + &upper.value).half(),
            (None, Some(_)) => previous - 1,
            (_, None) => previous + 1,
        }
    }
}

/// Disjoint, sorted nonempty intervals. Touching intervals merge exactly when
/// their common endpoint belongs to at least one of them.
#[derive(Clone, Debug, Eq, PartialEq)]
struct IntervalSet {
    intervals: Vec<Interval>,
}

impl IntervalSet {
    fn empty() -> Self {
        Self {
            intervals: Vec::new(),
        }
    }

    fn all() -> Self {
        Self {
            intervals: vec![Interval::all()],
        }
    }

    fn normalized(mut intervals: Vec<Interval>) -> Result<Self, FiniteDomainUnknown> {
        if intervals.len() > MAX_OPERATION_WORK {
            return Err(FiniteDomainUnknown::ValueLimit);
        }
        intervals.retain(|interval| !interval.is_empty());
        intervals.sort_by(|left, right| lower_cmp(&left.lower, &right.lower));
        let mut result: Vec<Interval> = Vec::new();
        for interval in intervals {
            if let Some(previous) = result.last_mut() {
                let touches = match (&previous.upper, &interval.lower) {
                    (None, _) | (_, None) => true,
                    (Some(upper), Some(lower)) => {
                        upper.value > lower.value
                            || (upper.value == lower.value && (upper.inclusive || lower.inclusive))
                    }
                };
                if touches {
                    if upper_cmp(&previous.upper, &interval.upper) == Ordering::Less {
                        previous.upper = interval.upper;
                    }
                    continue;
                }
            }
            if result.len() == MAX_INTERVALS {
                return Err(FiniteDomainUnknown::ValueLimit);
            }
            result.push(interval);
        }
        Ok(Self { intervals: result })
    }

    fn contains(&self, value: &BigDecimal) -> bool {
        self.intervals
            .iter()
            .any(|interval| interval.contains(value))
    }

    fn finite_cardinality(&self) -> Option<usize> {
        self.intervals
            .iter()
            .all(|interval| interval.point().is_some())
            .then_some(self.intervals.len())
    }

    fn intersection(&self, other: &Self) -> Result<Self, FiniteDomainUnknown> {
        let mut intervals = Vec::new();
        let (mut left, mut right, mut work) = (0, 0, 0);
        while left < self.intervals.len() && right < other.intervals.len() {
            work += 1;
            if work > MAX_OPERATION_WORK {
                return Err(FiniteDomainUnknown::ValueLimit);
            }
            let a = &self.intervals[left];
            let b = &other.intervals[right];
            let lower = if lower_cmp(&a.lower, &b.lower) == Ordering::Less {
                b.lower.clone()
            } else {
                a.lower.clone()
            };
            let upper = if upper_cmp(&a.upper, &b.upper) == Ordering::Greater {
                b.upper.clone()
            } else {
                a.upper.clone()
            };
            let interval = Interval { lower, upper };
            if !interval.is_empty() {
                intervals.push(interval);
            }
            match upper_cmp(&a.upper, &b.upper) {
                Ordering::Less => left += 1,
                Ordering::Greater => right += 1,
                Ordering::Equal => {
                    left += 1;
                    right += 1;
                }
            }
        }
        Self::normalized(intervals)
    }

    fn union(&self, other: &Self) -> Result<Self, FiniteDomainUnknown> {
        Self::normalized(
            self.intervals
                .iter()
                .chain(&other.intervals)
                .cloned()
                .collect(),
        )
    }

    fn complement(&self) -> Result<Self, FiniteDomainUnknown> {
        let mut intervals = Vec::new();
        let mut lower = None;
        for interval in &self.intervals {
            if let Some(upper) = &interval.lower {
                intervals.push(Interval {
                    lower: lower.clone(),
                    upper: Some(Endpoint {
                        value: upper.value.clone(),
                        inclusive: !upper.inclusive,
                    }),
                });
            }
            match &interval.upper {
                None => return Self::normalized(intervals),
                Some(upper) => {
                    lower = Some(Endpoint {
                        value: upper.value.clone(),
                        inclusive: !upper.inclusive,
                    })
                }
            }
        }
        intervals.push(Interval { lower, upper: None });
        Self::normalized(intervals)
    }
}

fn lower_cmp(left: &Option<Endpoint>, right: &Option<Endpoint>) -> Ordering {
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

fn upper_cmp(left: &Option<Endpoint>, right: &Option<Endpoint>) -> Ordering {
    match (left, right) {
        (None, None) => Ordering::Equal,
        (None, Some(_)) => Ordering::Greater,
        (Some(_), None) => Ordering::Less,
        (Some(left), Some(right)) => left
            .value
            .cmp(&right.value)
            .then_with(|| left.inclusive.cmp(&right.inclusive)),
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct TemporalDomain {
    zoned: IntervalSet,
    unzoned: IntervalSet,
}

impl TemporalDomain {
    pub(super) fn all() -> Self {
        Self::datatype(false)
    }

    pub(super) fn empty() -> Self {
        Self {
            zoned: IntervalSet::empty(),
            unzoned: IntervalSet::empty(),
        }
    }

    pub(super) fn datatype(require_timezone: bool) -> Self {
        Self {
            zoned: IntervalSet::all(),
            unzoned: if require_timezone {
                IntervalSet::empty()
            } else {
                IntervalSet::all()
            },
        }
    }

    pub(super) fn restriction(
        datatype: &Datatype,
        facets: &[(Facet, Literal)],
    ) -> Result<Self, FiniteDomainUnknown> {
        let require_timezone = match datatype {
            Datatype::DateTime => false,
            Datatype::DateTimeStamp => true,
            _ => return Err(FiniteDomainUnknown::UnsupportedDatatype(datatype.clone())),
        };
        if facets.len() > MAX_OPERATION_WORK {
            return Err(FiniteDomainUnknown::ValueLimit);
        }
        let mut result = Self::datatype(require_timezone);
        // Validate every facet even after an intersection becomes empty. An
        // unsupported operand must never be hidden by a convenient clash.
        for (facet, literal) in facets {
            let (lower, inclusive) = match facet {
                Facet::MinInclusive => (true, true),
                Facet::MinExclusive => (true, false),
                Facet::MaxInclusive => (false, true),
                Facet::MaxExclusive => (false, false),
                _ => return Err(FiniteDomainUnknown::UnsupportedFacet(*facet)),
            };
            if literal.lexical.len() > MAX_BOUND_BYTES {
                return Err(FiniteDomainUnknown::ValueLimit);
            }
            if !matches!(
                literal.datatype,
                Datatype::DateTime | Datatype::DateTimeStamp
            ) || literal.lang.is_some()
            {
                return Err(bad_bound(*facet, "bound is not a temporal literal"));
            }
            let value = TemporalValue::parse(
                &literal.lexical,
                require_timezone || literal.datatype == Datatype::DateTimeStamp,
            )
            .map_err(|error| bad_bound(*facet, &format!("invalid temporal bound: {error:?}")))?;
            let coordinate = value.coordinate();
            let cross_coordinate = if lower {
                &coordinate + TIMEZONE_UNCERTAINTY_SECONDS
            } else {
                &coordinate - TIMEZONE_UNCERTAINTY_SECONDS
            };
            let half_line = |value, inclusive| {
                let endpoint = Some(Endpoint { value, inclusive });
                IntervalSet {
                    intervals: vec![if lower {
                        Interval {
                            lower: endpoint,
                            upper: None,
                        }
                    } else {
                        Interval {
                            lower: None,
                            upper: endpoint,
                        }
                    }],
                }
            };
            let same = half_line(coordinate, inclusive);
            let opposite = half_line(cross_coordinate, false);
            let predicate = if value.timezone_present() {
                Self {
                    zoned: same,
                    unzoned: opposite,
                }
            } else {
                Self {
                    zoned: opposite,
                    unzoned: same,
                }
            };
            result = result.intersection(&predicate)?;
        }
        Ok(result)
    }

    pub(super) fn contains(&self, value: &TemporalValue) -> bool {
        let coordinate = value.coordinate();
        if value.timezone_present() {
            self.zoned.contains(&coordinate)
        } else {
            self.unzoned.contains(&coordinate)
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.zoned.intervals.is_empty() && self.unzoned.intervals.is_empty()
    }

    pub(super) fn finite_cardinality(&self) -> Option<usize> {
        self.zoned
            .finite_cardinality()?
            .checked_mul(OFFSET_COUNT)?
            .checked_add(self.unzoned.finite_cardinality()?)
    }

    pub(super) fn intersection(&self, other: &Self) -> Result<Self, FiniteDomainUnknown> {
        Ok(Self {
            zoned: self.zoned.intersection(&other.zoned)?,
            unzoned: self.unzoned.intersection(&other.unzoned)?,
        })
    }

    pub(super) fn union(&self, other: &Self) -> Result<Self, FiniteDomainUnknown> {
        Ok(Self {
            zoned: self.zoned.union(&other.zoned)?,
            unzoned: self.unzoned.union(&other.unzoned)?,
        })
    }

    pub(super) fn complement(&self) -> Result<Self, FiniteDomainUnknown> {
        Ok(Self {
            zoned: self.zoned.complement()?,
            unzoned: self.unzoned.complement()?,
        })
    }

    /// Return `limit` distinct identities, or the whole finite domain when
    /// smaller. A resource stop returns an error, never a partial exhaustion
    /// certificate. Every non-point interval is decimal-dense; midpoint
    /// subdivision is exact and cannot exhaust it.
    pub(super) fn candidates(
        &self,
        limit: usize,
        byte_budget: usize,
    ) -> Result<Vec<TemporalValue>, FiniteDomainUnknown> {
        let target = self
            .finite_cardinality()
            .map_or(limit, |size| size.min(limit));
        // Even an unzoned canonical value needs YYYY-MM-DDThh:mm:ss.
        if target > MAX_CANDIDATE_WORK || target > byte_budget / 19 {
            return Err(FiniteDomainUnknown::ValueLimit);
        }
        let mut values = Vec::new();
        let mut bytes = 0;
        for (set, zoned) in [(&self.zoned, true), (&self.unzoned, false)] {
            for interval in &set.intervals {
                if values.len() == target {
                    return Ok(values);
                }
                let mut coordinate = interval.first_coordinate();
                loop {
                    let offsets = if zoned { OFFSET_COUNT } else { 1 };
                    for offset_index in 0..offsets {
                        if values.len() == target {
                            return Ok(values);
                        }
                        // Emit UTC first, then all negative and positive
                        // offsets exactly once. Offset identity never depends
                        // on the caller's preferred datatype spelling.
                        let offset = zoned.then(|| match offset_index {
                            0 => 0,
                            1..=840 => -(offset_index as i16),
                            _ => (offset_index - 840) as i16,
                        });
                        let remaining = byte_budget - bytes;
                        let value = TemporalValue::from_coordinate(&coordinate, offset, remaining)?;
                        bytes += value.lexical_bounded(remaining)?.len();
                        debug_assert!(self.contains(&value));
                        values.push(value);
                    }
                    if interval.point().is_some() {
                        break;
                    }
                    coordinate = interval.next_coordinate(&coordinate);
                }
            }
        }
        debug_assert_eq!(values.len(), target);
        Ok(values)
    }
}

fn bad_bound(facet: Facet, reason: &str) -> FiniteDomainUnknown {
    FiniteDomainUnknown::Checker(CheckerError::BadFacetBound {
        facet,
        reason: reason.to_owned(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;
    use std::str::FromStr;

    fn temporal(lexical: &str) -> TemporalValue {
        TemporalValue::parse(lexical, false).unwrap()
    }

    fn restrict(facets: &[(Facet, &str)]) -> TemporalDomain {
        TemporalDomain::restriction(
            &Datatype::DateTime,
            &facets
                .iter()
                .map(|(facet, lexical)| (*facet, Literal::typed(*lexical, Datatype::DateTime)))
                .collect::<Vec<_>>(),
        )
        .unwrap()
    }

    fn point(value: i32) -> Interval {
        let endpoint = Some(Endpoint {
            value: BigDecimal::from(value),
            inclusive: true,
        });
        Interval {
            lower: endpoint.clone(),
            upper: endpoint,
        }
    }

    #[test]
    fn equal_endpoints_have_offset_aware_capacities_and_exhaustive_witnesses() {
        for (lexical, capacity) in [
            ("2026-09-19T00:00:00Z", OFFSET_COUNT),
            ("2026-09-19T00:00:00", 1),
        ] {
            let domain = restrict(&[
                (Facet::MinInclusive, lexical),
                (Facet::MaxInclusive, lexical),
            ]);
            assert_eq!(domain.finite_cardinality(), Some(capacity));
            let values = domain.candidates(usize::MAX, 100_000).unwrap();
            assert_eq!(values.len(), capacity);
            assert_eq!(values.iter().collect::<BTreeSet<_>>().len(), capacity);
            let bound = temporal(lexical);
            for value in values {
                assert_eq!(value.compare(&bound), Some(Ordering::Equal));
                assert!(domain.contains(&value));
            }
            for facet in [Facet::MinExclusive, Facet::MaxExclusive] {
                let empty = if facet == Facet::MinExclusive {
                    restrict(&[(facet, lexical), (Facet::MaxInclusive, lexical)])
                } else {
                    restrict(&[(Facet::MinInclusive, lexical), (facet, lexical)])
                };
                assert!(empty.is_empty());
                assert_eq!(empty.finite_cardinality(), Some(0));
                assert!(empty.candidates(1, 0).unwrap().is_empty());
            }
        }
    }

    #[test]
    fn independent_facet_oracle_checks_both_strata_and_extreme_offsets() {
        let points = [-50_401, -50_400, -50_399, -1, 0, 1, 50_399, 50_400, 50_401];
        for bound_offset in [None, Some(-840), Some(0), Some(840)] {
            let bound =
                TemporalValue::from_coordinate(&BigDecimal::from(0), bound_offset, 100).unwrap();
            for facet in [
                Facet::MinInclusive,
                Facet::MinExclusive,
                Facet::MaxInclusive,
                Facet::MaxExclusive,
            ] {
                let domain = TemporalDomain::restriction(
                    &Datatype::DateTime,
                    &[(facet, Literal::typed(bound.lexical(), Datatype::DateTime))],
                )
                .unwrap();
                for candidate_offset in [None, Some(-840), Some(-1), Some(0), Some(1), Some(840)] {
                    for point in points {
                        // Independent numeric specification of the two-stratum
                        // partial order, without interval-set operations.
                        let order = if bound_offset.is_some() == candidate_offset.is_some() {
                            Some(point.cmp(&0))
                        } else if point < -50_400 {
                            Some(Ordering::Less)
                        } else if point > 50_400 {
                            Some(Ordering::Greater)
                        } else {
                            None
                        };
                        let expected = match facet {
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
                        let candidate = TemporalValue::from_coordinate(
                            &BigDecimal::from(point),
                            candidate_offset,
                            100,
                        )
                        .unwrap();
                        assert_eq!(
                            domain.contains(&candidate),
                            expected,
                            "facet={facet:?} bound={bound_offset:?} candidate={candidate_offset:?}/{point}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn finite_endpoint_mask_oracle_checks_every_boolean_combination() {
        let endpoints = [
            None,
            Some((-1, false)),
            Some((-1, true)),
            Some((0, false)),
            Some((0, true)),
            Some((1, false)),
            Some((1, true)),
        ];
        let samples = [-2, -1, 0, 1, 2].map(BigDecimal::from);
        let mut cases = Vec::new();
        for lower in endpoints {
            for upper in endpoints {
                let endpoint = |value: Option<(i32, bool)>| {
                    value.map(|(value, inclusive)| Endpoint {
                        value: BigDecimal::from(value),
                        inclusive,
                    })
                };
                let set = IntervalSet::normalized(vec![Interval {
                    lower: endpoint(lower),
                    upper: endpoint(upper),
                }])
                .unwrap();
                let mask = samples
                    .iter()
                    .map(|sample| {
                        lower.is_none_or(|(value, closed)| {
                            sample > &BigDecimal::from(value)
                                || (closed && sample == &BigDecimal::from(value))
                        }) && upper.is_none_or(|(value, closed)| {
                            sample < &BigDecimal::from(value)
                                || (closed && sample == &BigDecimal::from(value))
                        })
                    })
                    .collect::<Vec<_>>();
                cases.push((set, mask));
            }
        }
        for (left, left_mask) in &cases {
            let complement = left.complement().unwrap();
            assert_eq!(left.complement().unwrap().complement().unwrap(), *left);
            for (index, sample) in samples.iter().enumerate() {
                assert_eq!(complement.contains(sample), !left_mask[index]);
            }
            for (right, right_mask) in &cases {
                let intersection = left.intersection(right).unwrap();
                let union = left.union(right).unwrap();
                for (index, sample) in samples.iter().enumerate() {
                    assert_eq!(
                        intersection.contains(sample),
                        left_mask[index] && right_mask[index]
                    );
                    assert_eq!(
                        union.contains(sample),
                        left_mask[index] || right_mask[index]
                    );
                }
            }
        }
    }

    #[test]
    fn boolean_algebra_keeps_zoned_and_unzoned_points_distinct() {
        let zoned = restrict(&[
            (Facet::MinInclusive, "2026-09-19T00:00:00Z"),
            (Facet::MaxInclusive, "2026-09-19T00:00:00Z"),
        ]);
        let local = restrict(&[
            (Facet::MinInclusive, "2026-09-19T00:00:00"),
            (Facet::MaxInclusive, "2026-09-19T00:00:00"),
        ]);
        assert!(zoned.intersection(&local).unwrap().is_empty());
        let both = zoned.union(&local).unwrap();
        assert_eq!(both.finite_cardinality(), Some(OFFSET_COUNT + 1));
        assert_eq!(
            both.intersection(&TemporalDomain::datatype(true)).unwrap(),
            zoned
        );
        assert_eq!(
            both.intersection(&TemporalDomain::datatype(true).complement().unwrap())
                .unwrap(),
            local
        );
        assert!(
            both.intersection(&both.complement().unwrap())
                .unwrap()
                .is_empty()
        );
        assert_eq!(
            both.union(&both.complement().unwrap()).unwrap(),
            TemporalDomain::all()
        );
        assert_eq!(
            TemporalDomain::all().complement().unwrap(),
            TemporalDomain::empty()
        );
    }

    #[test]
    fn an_open_subnanosecond_interval_supplies_arbitrarily_many_distinct_decimals() {
        let lower = format!("2026-09-19T00:00:00.{}1", "0".repeat(180));
        let upper = format!("2026-09-19T00:00:00.{}2", "0".repeat(180));
        let domain = restrict(&[(Facet::MinExclusive, &lower), (Facet::MaxExclusive, &upper)])
            .intersection(&TemporalDomain::datatype(true).complement().unwrap())
            .unwrap();
        assert_eq!(domain.finite_cardinality(), None);
        let values = domain.candidates(256, 200_000).unwrap();
        assert_eq!(values.len(), 256);
        assert_eq!(values.iter().collect::<BTreeSet<_>>().len(), 256);
        let lower = temporal(&lower);
        let upper = temporal(&upper);
        for value in &values {
            assert_eq!(value.compare(&lower), Some(Ordering::Greater));
            assert_eq!(value.compare(&upper), Some(Ordering::Less));
        }
    }

    #[test]
    fn unbounded_intervals_construct_distinct_values_without_sampling_limits() {
        for domain in [
            TemporalDomain::all(),
            restrict(&[(Facet::MinExclusive, "10000000000000000000-01-01T00:00:00Z")]),
            restrict(&[(Facet::MaxExclusive, "-10000000000000000000-01-01T00:00:00")]),
        ] {
            let values = domain.candidates(OFFSET_COUNT + 3, 150_000).unwrap();
            assert_eq!(values.len(), OFFSET_COUNT + 3);
            assert_eq!(
                values.iter().collect::<BTreeSet<_>>().len(),
                OFFSET_COUNT + 3
            );
            assert!(values.iter().all(|value| domain.contains(value)));
        }
    }

    #[test]
    fn resource_stops_are_errors_and_never_partial_exhaustion() {
        let even = IntervalSet::normalized(
            (0..MAX_INTERVALS)
                .map(|index| point((index * 2) as i32))
                .collect(),
        )
        .unwrap();
        let odd = IntervalSet::normalized(
            (0..MAX_INTERVALS)
                .map(|index| point((index * 2 + 1) as i32))
                .collect(),
        )
        .unwrap();
        assert_eq!(even.union(&odd), Err(FiniteDomainUnknown::ValueLimit));
        assert_eq!(even.complement(), Err(FiniteDomainUnknown::ValueLimit));
        assert_eq!(
            TemporalDomain::all().candidates(1, 18),
            Err(FiniteDomainUnknown::ValueLimit)
        );
        assert_eq!(
            TemporalDomain::all().candidates(MAX_CANDIDATE_WORK + 1, usize::MAX),
            Err(FiniteDomainUnknown::ValueLimit)
        );
        assert!(TemporalDomain::all().candidates(0, 0).unwrap().is_empty());
        let facets = vec![
            (
                Facet::MinInclusive,
                Literal::typed("2026-09-19T00:00:00Z", Datatype::DateTime)
            );
            MAX_OPERATION_WORK + 1
        ];
        assert_eq!(
            TemporalDomain::restriction(&Datatype::DateTime, &facets),
            Err(FiniteDomainUnknown::ValueLimit)
        );
        let bound = Literal::typed(
            format!("1{}-01-01T00:00:00Z", "0".repeat(MAX_BOUND_BYTES)),
            Datatype::DateTime,
        );
        assert_eq!(
            TemporalDomain::restriction(&Datatype::DateTime, &[(Facet::MinInclusive, bound)]),
            Err(FiniteDomainUnknown::ValueLimit)
        );
        let narrow = BigDecimal::from_str("0.0000000000000000000000000001").unwrap();
        let domain = TemporalDomain {
            zoned: IntervalSet::empty(),
            unzoned: IntervalSet::normalized(vec![Interval {
                lower: Some(Endpoint {
                    value: narrow.clone(),
                    inclusive: true,
                }),
                upper: Some(Endpoint {
                    value: narrow,
                    inclusive: true,
                }),
            }])
            .unwrap(),
        };
        assert_eq!(
            domain.candidates(2, 20),
            Err(FiniteDomainUnknown::ValueLimit)
        );
        assert_eq!(domain.finite_cardinality(), Some(1));
    }

    #[test]
    fn malformed_and_unsupported_bounds_are_not_hidden_by_empty_intersections() {
        let lexical = "2026-09-19T00:00:00Z";
        let mut facets = vec![
            (
                Facet::MinInclusive,
                Literal::typed(lexical, Datatype::DateTime),
            ),
            (
                Facet::MaxExclusive,
                Literal::typed(lexical, Datatype::DateTime),
            ),
        ];
        facets.push((Facet::Length, Literal::int_literal("1")));
        assert_eq!(
            TemporalDomain::restriction(&Datatype::DateTime, &facets),
            Err(FiniteDomainUnknown::UnsupportedFacet(Facet::Length))
        );
        for bound in [
            Literal::typed("2026-09-19T00:00:00", Datatype::DateTime),
            Literal::typed("2026-09-19T00:00:00", Datatype::DateTimeStamp),
            Literal::typed(lexical, Datatype::String),
        ] {
            assert!(matches!(
                TemporalDomain::restriction(
                    &Datatype::DateTimeStamp,
                    &[(Facet::MinInclusive, bound)]
                ),
                Err(FiniteDomainUnknown::Checker(
                    CheckerError::BadFacetBound { .. }
                ))
            ));
        }
    }
}
