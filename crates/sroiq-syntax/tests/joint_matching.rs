use sroiq_syntax::datatype::joint::{
    JointIntegerLimits, JointIntegerOutcome, JointIntegerUnknown, solve_integer_constraints,
    solve_numeric_constraints_with_maxima_and_cancel,
};
use sroiq_syntax::datatype::{CheckerRegistry, DataRange, Datatype, Facet, Literal};

fn between(lower: usize, upper: usize) -> DataRange {
    DataRange::Restriction {
        base: Datatype::Integer,
        facets: vec![
            (Facet::MinInclusive, Literal::int_literal(lower.to_string())),
            (Facet::MaxInclusive, Literal::int_literal(upper.to_string())),
        ],
    }
}
fn clique(n: usize) -> Vec<(usize, usize)> {
    (0..n)
        .flat_map(|a| ((a + 1)..n).map(move |b| (a, b)))
        .collect()
}

#[test]
fn cancellation_is_a_distinct_unknown_outcome() {
    let mut polls = 0;
    let mut cancelled = || {
        polls += 1;
        true
    };
    assert_eq!(
        solve_numeric_constraints_with_maxima_and_cancel(
            &[between(0, 1)],
            &[],
            &[],
            &[],
            &CheckerRegistry::new(),
            JointIntegerLimits::default(),
            &mut cancelled,
        ),
        JointIntegerOutcome::Unknown(JointIntegerUnknown::Cancelled)
    );
    assert_eq!(polls, 1);
}

#[test]
fn hall_obstruction_with_large_union_is_decided_within_default_budget() {
    // 12 variables compete for 11 values; a thirteenth has a broad domain.
    // The whole-domain union is large, so total cardinality alone misses this.
    let mut ranges = vec![between(0, 10); 12];
    ranges.push(between(0, 10000));
    assert_eq!(
        solve_integer_constraints(
            &ranges,
            &[],
            &clique(13),
            &CheckerRegistry::new(),
            JointIntegerLimits::default()
        ),
        JointIntegerOutcome::Unsatisfiable
    );
}

#[test]
fn bounded_clique_at_capacity_is_solved_without_permutation_search() {
    let mut ranges = vec![between(0, 23); 24];
    ranges.extend(vec![between(24, 47); 24]);
    let JointIntegerOutcome::Satisfiable(solution) = solve_integer_constraints(
        &ranges,
        &[],
        &clique(48),
        &CheckerRegistry::new(),
        JointIntegerLimits::default(),
    ) else {
        panic!("48-way all-different fits the default budget")
    };
    assert_eq!(
        solution
            .values
            .iter()
            .map(|v| &v.lexical)
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        48
    );
    assert!(solution.has_choices);
    assert!(solution.forced.iter().all(|forced| !forced));
}

#[test]
fn matching_detects_a_deficient_subset_when_total_union_is_large_enough() {
    let mut ranges = vec![between(0, 10); 12];
    ranges.extend(vec![between(11, 20); 2]);
    assert_eq!(
        solve_integer_constraints(
            &ranges,
            &[],
            &clique(14),
            &CheckerRegistry::new(),
            JointIntegerLimits::default()
        ),
        JointIntegerOutcome::Unsatisfiable
    );
}

#[test]
fn augmenting_paths_can_reassign_previously_chosen_values() {
    let ranges = [vec![0, 1], vec![0, 2], vec![0, 2]].map(|values| {
        DataRange::OneOf(
            values
                .into_iter()
                .map(|v| Literal::int_literal(v.to_string()))
                .collect(),
        )
    });
    let JointIntegerOutcome::Satisfiable(solution) = solve_integer_constraints(
        &ranges,
        &[],
        &clique(3),
        &CheckerRegistry::new(),
        JointIntegerLimits::default(),
    ) else {
        panic!("augmenting path exists")
    };
    assert_eq!(solution.values[0], Literal::int_literal("1"));
    assert_eq!(
        solution
            .values
            .iter()
            .map(|v| &v.lexical)
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        3
    );
}

#[test]
fn component_solver_matches_independent_four_variable_models() {
    let registry = CheckerRegistry::new();
    let edges = clique(4);
    let mut count = 0;
    for seed in 0..256u32 {
        // Reproducible varied finite domains; the independent model uses bits,
        // not any production range, equality or matching implementation.
        let bits = seed.wrapping_mul(0x9e37).wrapping_add(0x1234);
        let masks: Vec<_> = (0..4).map(|i| ((bits >> (i * 4)) & 15) as u8).collect();
        let ranges: Vec<_> = masks
            .iter()
            .map(|mask| {
                DataRange::OneOf(
                    (0..4)
                        .filter(|v| mask & (1 << v) != 0)
                        .map(|v| Literal::typed(format!("{v}.0"), Datatype::Decimal))
                        .collect(),
                )
            })
            .collect();
        for graph in 0..64 {
            let neq: Vec<_> = edges
                .iter()
                .enumerate()
                .filter(|(bit, _)| graph & (1 << bit) != 0)
                .map(|(_, &pair)| pair)
                .collect();
            let valid = |values: &[u8]| {
                (0..4).all(|i| masks[i] & (1 << values[i]) != 0)
                    && neq.iter().all(|&(a, b)| values[a] != values[b])
            };
            let expected = (0..256u32).any(|encoded| {
                valid(
                    &(0..4)
                        .map(|i| ((encoded >> (2 * i)) & 3) as u8)
                        .collect::<Vec<_>>(),
                )
            });
            match solve_integer_constraints(
                &ranges,
                &[],
                &neq,
                &registry,
                JointIntegerLimits::default(),
            ) {
                JointIntegerOutcome::Satisfiable(solution) => {
                    assert!(expected, "seed={seed}, graph={graph}");
                    assert!(valid(
                        &solution
                            .values
                            .iter()
                            .map(|v| v.lexical.parse::<u8>().unwrap())
                            .collect::<Vec<_>>()
                    ));
                }
                JointIntegerOutcome::Unsatisfiable => {
                    assert!(!expected, "seed={seed}, graph={graph}")
                }
                other => panic!("small finite model must decide: {other:?}"),
            }
            count += 1;
        }
    }
    assert_eq!(count, 16384);
}

#[test]
fn matching_budget_exhaustion_is_not_a_clash() {
    for search_steps in [0, 1, 4, 32] {
        assert!(matches!(
            solve_integer_constraints(
                &vec![between(0, 10); 12],
                &[],
                &clique(12),
                &CheckerRegistry::new(),
                JointIntegerLimits {
                    search_steps,
                    ..Default::default()
                }
            ),
            JointIntegerOutcome::Unknown(_)
        ));
    }
}

#[test]
fn equality_quotient_forms_the_matched_clique_and_preserves_certificates() {
    let neq = [(0, 2), (1, 3), (2, 3)];
    let registry = CheckerRegistry::new();
    let domains = [between(0, 1), between(1, 2), between(0, 2), between(0, 2)];
    let JointIntegerOutcome::Satisfiable(solution) = solve_integer_constraints(
        &domains,
        &[(0, 1)],
        &neq,
        &registry,
        JointIntegerLimits::default(),
    ) else {
        panic!("quotient has a three-way matching")
    };
    assert_eq!(solution.values[0], Literal::int_literal("1"));
    assert_eq!(solution.values[0], solution.values[1]);
    assert_eq!(solution.forced, vec![true, true, false, false]);
    assert!(
        neq.iter()
            .all(|&(a, b)| solution.values[a] != solution.values[b])
    );
    assert_eq!(
        solve_integer_constraints(
            &vec![between(0, 1); 4],
            &[(0, 1)],
            &neq,
            &registry,
            JointIntegerLimits::default()
        ),
        JointIntegerOutcome::Unsatisfiable
    );
}
