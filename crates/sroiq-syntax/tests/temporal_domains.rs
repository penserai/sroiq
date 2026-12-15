//! Public constraint-network examples independent of the interval representation.

use sroiq_syntax::datatype::constraints::{finite_value_eq, solve_finite_range};
use sroiq_syntax::datatype::joint::{
    JointDataLimits, JointDataOutcome, JointDataSolution, QualifiedDataMaximum,
    solve_data_constraints, solve_data_constraints_with_maxima,
};
use sroiq_syntax::datatype::{CheckerRegistry, DataRange, Datatype, Facet, Literal};

fn timestamp(value: &str) -> Literal {
    Literal::typed(value, Datatype::DateTime)
}

fn interval(base: Datatype, lower: (Facet, &str), upper: (Facet, &str)) -> DataRange {
    DataRange::Restriction {
        base,
        facets: vec![(lower.0, timestamp(lower.1)), (upper.0, timestamp(upper.1))],
    }
}

fn point(value: &str) -> DataRange {
    interval(
        Datatype::DateTime,
        (Facet::MinInclusive, value),
        (Facet::MaxInclusive, value),
    )
}

fn difference(left: DataRange, right: DataRange) -> DataRange {
    DataRange::Intersection(vec![left, DataRange::Complement(Box::new(right))])
}

fn absent(range: DataRange) -> DataRange {
    difference(range, DataRange::Datatype(Datatype::DateTimeStamp))
}

fn clique(size: usize) -> Vec<(usize, usize)> {
    (0..size)
        .flat_map(|left| (left + 1..size).map(move |right| (left, right)))
        .collect()
}

fn solve(
    ranges: &[DataRange],
    equal: &[(usize, usize)],
    unequal: &[(usize, usize)],
) -> JointDataOutcome {
    solve_data_constraints(
        ranges,
        equal,
        unequal,
        &CheckerRegistry::new(),
        JointDataLimits::default(),
    )
}

fn model(ranges: &[DataRange], unequal: &[(usize, usize)]) -> JointDataSolution {
    let outcome = solve(ranges, &[], unequal);
    let JointDataOutcome::Satisfiable(solution) = outcome else {
        panic!("expected a temporal model: {outcome:?}");
    };
    let registry = CheckerRegistry::new();
    for (range, value) in ranges.iter().zip(&solution.values) {
        assert_eq!(range.satisfies(value, &registry), Ok(true), "{value:?}");
    }
    for &(left, right) in unequal {
        assert_eq!(
            finite_value_eq(&solution.values[left], &solution.values[right], &registry),
            Ok(false)
        );
    }
    solution
}

#[test]
fn coincident_order_bounds_are_empty_unless_both_are_inclusive() {
    for instant in ["2026-09-19T00:00:00", "2026-09-19T00:00:00Z"] {
        for lower in [Facet::MinInclusive, Facet::MinExclusive] {
            for upper in [Facet::MaxInclusive, Facet::MaxExclusive] {
                let range = interval(Datatype::DateTime, (lower, instant), (upper, instant));
                if lower == Facet::MinInclusive && upper == Facet::MaxInclusive {
                    model(&[range], &[]);
                } else {
                    assert_eq!(solve(&[range], &[], &[]), JointDataOutcome::Unsatisfiable);
                }
            }
        }
    }
    assert_eq!(
        solve(
            &[interval(
                Datatype::DateTimeStamp,
                (Facet::MinInclusive, "2026-09-20T00:00:00Z"),
                (Facet::MaxInclusive, "2026-09-19T00:00:00Z")
            )],
            &[],
            &[]
        ),
        JointDataOutcome::Unsatisfiable
    );
}

#[test]
fn timeline_singleton_has_many_offset_identities_but_local_singleton_has_one() {
    let local = point("2026-09-19T00:00:00");
    assert_eq!(local.known_max_cardinality(), Some(1));
    let only_local = model(std::slice::from_ref(&local), &[]);
    assert_eq!(only_local.forced, vec![true]);
    assert!(!only_local.has_choices);
    assert_eq!(
        solve(&[local.clone(), local], &[], &[(0, 1)]),
        JointDataOutcome::Unsatisfiable
    );

    // There are 1,681 allowed minute offsets. Three witnesses suffice to
    // reject an implementation that collapses them to one timeline value.
    let zoned = point("2026-09-19T00:00:00Z");
    assert_eq!(zoned.known_max_cardinality(), Some(1681));
    let many = model(&[zoned.clone(), zoned.clone(), zoned], &clique(3));
    assert!(many.has_choices);
    assert!(many.forced.iter().all(|forced| !forced));
}

#[test]
fn date_time_stamp_is_exactly_the_timezone_present_subspace() {
    let local = point("2026-09-19T00:00:00");
    let zoned = point("2026-09-19T00:00:00Z");
    model(&[absent(local.clone())], &[]);
    assert_eq!(
        solve(&[absent(zoned.clone())], &[], &[]),
        JointDataOutcome::Unsatisfiable
    );
    assert_eq!(
        solve(
            &[DataRange::Intersection(vec![
                local,
                DataRange::Datatype(Datatype::DateTimeStamp)
            ])],
            &[],
            &[]
        ),
        JointDataOutcome::Unsatisfiable
    );
    let stamp = DataRange::Intersection(vec![zoned, DataRange::Datatype(Datatype::DateTimeStamp)]);
    let solution = model(&[stamp], &[]);
    assert_eq!(
        DataRange::Datatype(Datatype::DateTimeStamp)
            .satisfies(&solution.values[0], &CheckerRegistry::new()),
        Ok(true)
    );
}

#[test]
fn excluding_an_offset_identity_does_not_remove_the_entire_timeline_point() {
    let utc = timestamp("2026-09-19T00:00:00Z");
    let alias = timestamp("2026-09-19T00:00:00.000+00:00");
    let east = timestamp("2026-09-19T01:00:00+01:00");
    let remaining = difference(point(&utc.lexical), DataRange::OneOf(vec![utc.clone()]));
    assert_eq!(remaining.known_max_cardinality(), Some(1680));
    model(&[remaining.clone(), remaining.clone()], &[(0, 1)]);
    for fixed in [utc, alias] {
        assert_eq!(
            solve(
                &[remaining.clone(), DataRange::OneOf(vec![fixed])],
                &[(0, 1)],
                &[]
            ),
            JointDataOutcome::Unsatisfiable
        );
    }
    let outcome = solve(
        &[remaining, DataRange::OneOf(vec![east.clone()])],
        &[(0, 1)],
        &[],
    );
    let JointDataOutcome::Satisfiable(solution) = outcome else {
        panic!("the +01:00 value was not excluded: {outcome:?}");
    };
    for value in &solution.values {
        assert_eq!(
            finite_value_eq(value, &east, &CheckerRegistry::new()),
            Ok(true)
        );
    }
}

#[test]
fn boolean_temporal_domains_agree_with_independent_three_point_set_models() {
    let lexicals = [
        "2026-09-19T00:00:00",
        "2026-09-20T00:00:00",
        "2026-09-21T00:00:00",
    ];
    let universe = DataRange::Union(lexicals.iter().map(|value| point(value)).collect());
    for mask in 0u32..8 {
        let excluded = DataRange::Union(
            lexicals
                .iter()
                .enumerate()
                .filter(|(index, _)| mask & (1 << index) == 0)
                .map(|(_, value)| point(value))
                .collect(),
        );
        let domain = absent(difference(universe.clone(), excluded));
        for count in 1..=4 {
            let ranges = vec![domain.clone(); count];
            if mask.count_ones() < count as u32 {
                assert_eq!(
                    solve(&ranges, &[], &clique(count)),
                    JointDataOutcome::Unsatisfiable,
                    "mask={mask:03b}, count={count}"
                );
            } else {
                let solution = model(&ranges, &clique(count));
                for value in &solution.values {
                    let index = lexicals
                        .iter()
                        .position(|expected| {
                            finite_value_eq(value, &timestamp(expected), &CheckerRegistry::new())
                                == Ok(true)
                        })
                        .expect("a witness must be one of the three independent local points");
                    assert_ne!(mask & (1 << index), 0);
                }
            }
        }
    }
}

#[test]
fn mixed_timezone_inclusive_facets_still_exclude_uncertainty_endpoints() {
    // A local value L must satisfy L > lower+14h and L < upper-14h.
    // Even inclusive facets give an empty local interval at a 28h gap.
    let exactly_twenty_eight_hours = interval(
        Datatype::DateTime,
        (Facet::MinInclusive, "2026-09-19T00:00:00Z"),
        (Facet::MaxInclusive, "2026-09-20T04:00:00Z"),
    );
    assert_eq!(
        solve(&[absent(exactly_twenty_eight_hours)], &[], &[]),
        JointDataOutcome::Unsatisfiable
    );
    // The same rule applies when the bounds are local and the variable zoned.
    let local_bounds = interval(
        Datatype::DateTime,
        (Facet::MinInclusive, "2026-09-19T00:00:00"),
        (Facet::MaxInclusive, "2026-09-20T04:00:00"),
    );
    assert_eq!(
        solve(
            &[DataRange::Intersection(vec![
                local_bounds,
                DataRange::Datatype(Datatype::DateTimeStamp)
            ])],
            &[],
            &[]
        ),
        JointDataOutcome::Unsatisfiable
    );

    let narrow_local = absent(interval(
        Datatype::DateTime,
        (Facet::MinInclusive, "2026-09-19T00:00:00Z"),
        (
            Facet::MaxInclusive,
            "2026-09-20T04:00:00.000000000000000000002Z",
        ),
    ));
    model(
        &[narrow_local.clone(), narrow_local.clone(), narrow_local],
        &clique(3),
    );
}

#[test]
fn open_fractional_intervals_generate_exact_witnesses_beyond_machine_precision() {
    for datatype in [Datatype::DateTime, Datatype::DateTimeStamp] {
        let range = interval(
            datatype,
            (
                Facet::MinExclusive,
                "12345678901234567890-12-31T23:59:59.123456789012345678901Z",
            ),
            (
                Facet::MaxExclusive,
                "12345678901234567890-12-31T23:59:59.123456789012345678902Z",
            ),
        );
        model(&[range.clone(), range.clone(), range], &clique(3));
    }
}

#[test]
fn equality_quotients_intersect_offset_sensitive_domains_before_choosing() {
    let local = point("2026-09-19T00:00:00");
    let zoned = point("2026-09-19T00:00:00Z");
    assert_eq!(
        solve(&[local.clone(), zoned.clone()], &[(0, 1)], &[]),
        JointDataOutcome::Unsatisfiable
    );
    model(&[local.clone(), zoned.clone()], &[(0, 1)]);
    let either = DataRange::Union(vec![local.clone(), zoned]);
    let JointDataOutcome::Satisfiable(solution) = solve(&[either, local], &[(0, 1)], &[]) else {
        panic!("the equality quotient retains the single local value");
    };
    assert_eq!(solution.forced, vec![true, true]);
    assert!(!solution.has_choices);
}

#[test]
fn qualified_maxima_split_timezone_presence_without_losing_local_models() {
    let range = DataRange::Union(vec![
        point("2026-09-19T00:00:00Z"),
        point("2026-09-19T00:00:00"),
        point("2026-09-20T00:00:00"),
    ]);
    for bound in [0, 1] {
        let outcome = solve_data_constraints_with_maxima(
            &vec![range.clone(); 3],
            &[],
            &clique(3),
            &[QualifiedDataMaximum {
                variables: vec![0, 1, 2],
                range: DataRange::Datatype(Datatype::DateTimeStamp),
                bound,
            }],
            &CheckerRegistry::new(),
            JointDataLimits::default(),
        );
        if bound == 0 {
            assert_eq!(outcome, JointDataOutcome::Unsatisfiable);
        } else {
            let JointDataOutcome::Satisfiable(solution) = outcome else {
                panic!("two local values and one zoned value satisfy the maximum: {outcome:?}");
            };
            assert_eq!(
                solution
                    .values
                    .iter()
                    .filter(|value| {
                        DataRange::Datatype(Datatype::DateTimeStamp)
                            .satisfies(value, &CheckerRegistry::new())
                            == Ok(true)
                    })
                    .count(),
                1
            );
        }
    }
}

#[test]
fn invalid_temporal_restrictions_and_exhausted_resources_remain_unknown() {
    let restrictions = [
        (
            Datatype::DateTime,
            Facet::MinInclusive,
            timestamp("2026-02-30T00:00:00Z"),
        ),
        (
            Datatype::DateTime,
            Facet::MaxInclusive,
            Literal::string_literal("2026-09-19T00:00:00Z"),
        ),
        (
            Datatype::DateTimeStamp,
            Facet::MinInclusive,
            timestamp("2026-09-19T00:00:00"),
        ),
        (
            Datatype::DateTime,
            Facet::Pattern,
            Literal::string_literal(".*"),
        ),
        (
            Datatype::DateTime,
            Facet::Length,
            Literal::int_literal("20"),
        ),
    ];
    for (base, facet, bound) in restrictions {
        let range = DataRange::Restriction {
            base,
            facets: vec![(facet, bound)],
        };
        assert!(
            matches!(
                solve(std::slice::from_ref(&range), &[], &[]),
                JointDataOutcome::Unknown(_)
            ),
            "{range:?}"
        );
    }
    let range = point("2026-09-19T00:00:00Z");
    for limits in [
        JointDataLimits {
            candidate_bytes: 0,
            ..Default::default()
        },
        JointDataLimits {
            search_steps: 0,
            ..Default::default()
        },
        JointDataLimits {
            variables: 0,
            ..Default::default()
        },
    ] {
        assert!(matches!(
            solve_data_constraints(
                std::slice::from_ref(&range),
                &[],
                &[],
                &CheckerRegistry::new(),
                limits
            ),
            JointDataOutcome::Unknown(_)
        ));
    }
}

#[test]
fn finite_covers_filter_partial_order_then_deduplicate_only_actual_aliases() {
    let restriction = interval(
        Datatype::DateTime,
        (Facet::MinInclusive, "2026-09-19T14:00:00"),
        (Facet::MaxInclusive, "2026-09-20T05:00:00Z"),
    );
    let cover = DataRange::OneOf(
        [
            "2026-09-19T14:00:00",         // equal to the local lower bound
            "2026-09-20T05:00:00Z",        // equal to the zoned upper bound
            "2026-09-20T05:00:00.0+00:00", // alias of the preceding value
            "2026-09-20T06:00:00+01:00",   // same timeline, distinct offset identity
            "2026-09-20T04:00:00Z",        // incomparable with the lower bound
            "2026-09-19T15:00:00",         // incomparable with the upper bound
            "2026-09-20T05:00:01Z",        // later than the upper bound
        ]
        .into_iter()
        .map(timestamp)
        .collect(),
    );
    let range = DataRange::Intersection(vec![restriction, cover.clone()]);
    let registry = CheckerRegistry::new();
    let finite = solve_finite_range(&range, &registry, 8).unwrap();
    assert_eq!(finite.values().len(), 3);
    for expected in [
        "2026-09-19T14:00:00",
        "2026-09-20T05:00:00Z",
        "2026-09-20T06:00:00+01:00",
    ] {
        assert!(
            finite.values().iter().any(|value| {
                finite_value_eq(value, &timestamp(expected), &registry) == Ok(true)
            }),
            "missing {expected}"
        );
    }
    let malformed = DataRange::Intersection(vec![
        cover,
        DataRange::Restriction {
            base: Datatype::DateTimeStamp,
            facets: vec![(Facet::MinInclusive, timestamp("2026-09-19T14:00:00"))],
        },
    ]);
    assert!(solve_finite_range(&malformed, &registry, 8).is_err());
    assert!(matches!(
        solve(&[malformed], &[], &[]),
        JointDataOutcome::Unknown(_)
    ));
}
