use sroiq_syntax::datatype::joint::{
    JointIntegerLimits, JointIntegerOutcome, JointIntegerUnknown, QualifiedIntegerMaximum,
    solve_integer_constraints, solve_integer_constraints_with_maxima,
};
use sroiq_syntax::datatype::{CheckerRegistry, DataRange, Datatype, Facet, Literal};

fn enumeration(mask: u32) -> DataRange {
    DataRange::OneOf(
        (0..3)
            .filter(|v| mask & (1 << v) != 0)
            .map(|v| Literal::typed(format!("{v}.0"), Datatype::Decimal))
            .collect(),
    )
}

#[test]
fn joint_integer_networks_agree_with_independent_finite_interpretations() {
    let registry = CheckerRegistry::new();
    let pairs = [(0, 1), (1, 2), (0, 2)];
    let mut checked = 0;
    for masks in (0..512u32).map(|bits| [bits & 7, (bits >> 3) & 7, (bits >> 6) & 7]) {
        let ranges = masks.map(enumeration);
        for eq in 0..8 {
            for neq in 0..8 {
                let equality: Vec<_> = pairs
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| eq & (1 << i) != 0)
                    .map(|(_, &p)| p)
                    .collect();
                let disequality: Vec<_> = pairs
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| neq & (1 << i) != 0)
                    .map(|(_, &p)| p)
                    .collect();
                // The oracle uses only small integer assignments and bit sets,
                // independently of production range/equality/constraint helpers.
                let valid = |values: [u32; 3]| {
                    (0..3).all(|i| masks[i] & (1 << values[i]) != 0)
                        && equality.iter().all(|&(a, b)| values[a] == values[b])
                        && disequality.iter().all(|&(a, b)| values[a] != values[b])
                };
                let expected = (0..27u32).map(|v| [v % 3, (v / 3) % 3, v / 9]).any(valid);
                match solve_integer_constraints(
                    &ranges,
                    &equality,
                    &disequality,
                    &registry,
                    JointIntegerLimits::default(),
                ) {
                    JointIntegerOutcome::Satisfiable(solution) => {
                        assert!(expected, "masks={masks:?}, eq={eq}, neq={neq}");
                        let values: Vec<u32> = solution
                            .values
                            .iter()
                            .map(|v| v.lexical.parse().unwrap())
                            .collect();
                        assert!(valid(values.try_into().unwrap()));
                    }
                    JointIntegerOutcome::Unsatisfiable => {
                        assert!(!expected, "masks={masks:?}, eq={eq}, neq={neq}")
                    }
                    other => panic!("bounded oracle unexpectedly undecided: {other:?}"),
                }
                checked += 1;
            }
        }
    }
    assert_eq!(checked, 32768);
}

#[test]
fn large_unbounded_domains_supply_a_joint_clique_without_enumeration() {
    let huge = "100000000000000000000000000000000000000000000000000";
    let range = DataRange::Restriction {
        base: Datatype::Integer,
        facets: vec![(Facet::MinInclusive, Literal::int_literal(huge))],
    };
    let neq: Vec<_> = (0..64)
        .flat_map(|a| ((a + 1)..64).map(move |b| (a, b)))
        .collect();
    let JointIntegerOutcome::Satisfiable(solution) = solve_integer_constraints(
        &vec![range; 64],
        &[],
        &neq,
        &CheckerRegistry::new(),
        JointIntegerLimits::default(),
    ) else {
        panic!("64 unbounded variables fit the default resource budgets");
    };
    assert!(solution.has_choices);
    assert_eq!(
        solution
            .values
            .iter()
            .map(|value| &value.lexical)
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        64
    );
    assert!(
        solution
            .values
            .iter()
            .all(|value| value.lexical.len() == huge.len() && value.lexical.as_str() >= huge)
    );
}

#[test]
fn equality_intersection_and_fixed_value_exclusions_preserve_value_identity() {
    let ranges = [
        DataRange::Datatype(Datatype::Integer),
        enumeration(3),
        enumeration(1),
    ];
    let JointIntegerOutcome::Satisfiable(solution) = solve_integer_constraints(
        &ranges,
        &[(0, 1)],
        &[(1, 2)],
        &CheckerRegistry::new(),
        JointIntegerLimits::default(),
    ) else {
        panic!("shared value one avoids fixed zero");
    };
    assert_eq!(
        solution.values,
        vec![
            Literal::int_literal("1"),
            Literal::int_literal("1"),
            Literal::int_literal("0")
        ]
    );
    // A sample from a nonsingleton domain remains a model choice, even when
    // this particular network happens to force it through disequalities.
    assert!(solution.has_choices);
}

#[test]
fn unsupported_inputs_and_budgets_are_never_unsatisfiability() {
    let registry = CheckerRegistry::new();
    let ranges = [DataRange::Datatype(Datatype::Integer)];
    for (limits, expected) in [
        (
            JointIntegerLimits {
                candidate_bytes: 0,
                ..Default::default()
            },
            JointIntegerUnknown::CandidateLimit,
        ),
        (
            JointIntegerLimits {
                variables: 0,
                ..Default::default()
            },
            JointIntegerUnknown::VariableLimit,
        ),
        (
            JointIntegerLimits {
                search_steps: 0,
                ..Default::default()
            },
            JointIntegerUnknown::SearchLimit,
        ),
    ] {
        assert_eq!(
            solve_integer_constraints(&ranges, &[], &[], &registry, limits),
            JointIntegerOutcome::Unknown(expected)
        );
    }
    assert_eq!(
        solve_integer_constraints(
            &ranges,
            &[(0, 1)],
            &[],
            &registry,
            JointIntegerLimits::default()
        ),
        JointIntegerOutcome::Unknown(JointIntegerUnknown::InvalidVariable(1))
    );
    assert_eq!(
        solve_integer_constraints(
            &ranges,
            &[(0, 0)],
            &[],
            &registry,
            JointIntegerLimits {
                relations: 0,
                ..Default::default()
            }
        ),
        JointIntegerOutcome::Unknown(JointIntegerUnknown::RelationLimit)
    );
    let noninteger = [DataRange::Complement(Box::new(ranges[0].clone()))];
    assert!(matches!(
        solve_integer_constraints(
            &noninteger,
            &[],
            &[(0, 0)],
            &registry,
            JointIntegerLimits::default()
        ),
        JointIntegerOutcome::Unknown(JointIntegerUnknown::Domain(_))
    ));
}

#[test]
fn singleton_components_are_forced_and_odd_cycles_are_refuted() {
    let registry = CheckerRegistry::new();
    let JointIntegerOutcome::Satisfiable(solution) = solve_integer_constraints(
        &[enumeration(1), enumeration(1)],
        &[(0, 1)],
        &[],
        &registry,
        JointIntegerLimits::default(),
    ) else {
        panic!("the singleton equality is satisfiable");
    };
    assert!(!solution.has_choices);
    let cycle = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)];
    assert_eq!(
        solve_integer_constraints(
            &vec![enumeration(3); 5],
            &[],
            &cycle,
            &registry,
            JointIntegerLimits::default()
        ),
        JointIntegerOutcome::Unsatisfiable
    );
}

#[test]
fn qualified_maxima_branch_over_integer_membership_without_false_unsat() {
    let registry = CheckerRegistry::new();
    let ranges = vec![DataRange::Datatype(Datatype::Integer); 3];
    let maximum = QualifiedIntegerMaximum {
        variables: vec![0, 1, 2],
        range: DataRange::Datatype(Datatype::Integer),
        bound: 2,
    };
    assert!(matches!(
        solve_integer_constraints_with_maxima(
            &ranges,
            &[],
            &[],
            &[maximum],
            &registry,
            JointIntegerLimits::default(),
        ),
        JointIntegerOutcome::Satisfiable(_)
    ));
}
