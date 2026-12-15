use sroiq_syntax::datatype::constraints::finite_value_eq;
use sroiq_syntax::datatype::joint::{
    JointNumericLimits, JointNumericOutcome, QualifiedNumericMaximum, solve_numeric_constraints,
    solve_numeric_constraints_with_maxima,
};
use sroiq_syntax::datatype::{
    CheckerRegistry, DataRange, Datatype, Facet, Literal, SymbolicDataNetwork, SymbolicDataOutcome,
};

fn point(datatype: Datatype, lexical: &str) -> DataRange {
    let literal = Literal::typed(lexical, datatype.clone());
    DataRange::Restriction {
        base: datatype,
        facets: vec![
            (Facet::MinInclusive, literal.clone()),
            (Facet::MaxInclusive, literal),
        ],
    }
}

fn bounded(datatype: Datatype, lower: &str, upper: &str) -> DataRange {
    DataRange::Restriction {
        base: datatype.clone(),
        facets: vec![
            (Facet::MinExclusive, Literal::typed(lower, datatype.clone())),
            (Facet::MaxExclusive, Literal::typed(upper, datatype)),
        ],
    }
}

#[test]
fn decimal_and_rational_equality_uses_the_narrower_value_space() {
    let registry = CheckerRegistry::new();
    let ranges = [
        point(Datatype::Decimal, "0.5"),
        point(Datatype::OwlRational, "1/2"),
    ];
    let JointNumericOutcome::Satisfiable(model) = solve_numeric_constraints(
        &ranges,
        &[(0, 1)],
        &[],
        &registry,
        JointNumericLimits::default(),
    ) else {
        panic!("the decimal/rational equality has one exact shared value");
    };
    assert!(finite_value_eq(&model.values[0], &model.values[1], &registry).unwrap());
    assert!(model.forced.iter().all(|forced| *forced));
}

#[test]
fn integer_projection_of_a_rational_interval_is_exact() {
    let registry = CheckerRegistry::new();
    let ranges = [
        DataRange::Datatype(Datatype::Integer),
        bounded(Datatype::OwlRational, "1/3", "5/3"),
    ];
    let JointNumericOutcome::Satisfiable(model) = solve_numeric_constraints(
        &ranges,
        &[(0, 1)],
        &[],
        &registry,
        JointNumericLimits::default(),
    ) else {
        panic!("the only shared value is integer one");
    };
    assert_eq!(model.values[0], Literal::int_literal("1"));
    assert_eq!(model.values[1], rational_literal("1/1"));
    assert!(model.forced.iter().all(|forced| *forced));
}

fn rational_literal(value: &str) -> Literal {
    Literal::typed(value, Datatype::OwlRational)
}

#[test]
fn cross_carrier_alias_disequality_is_refuted() {
    let registry = CheckerRegistry::new();
    let ranges = [
        point(Datatype::Decimal, "0.50"),
        point(Datatype::OwlRational, "2/4"),
    ];
    assert_eq!(
        solve_numeric_constraints(
            &ranges,
            &[],
            &[(0, 1)],
            &registry,
            JointNumericLimits::default(),
        ),
        JointNumericOutcome::Unsatisfiable
    );
}

#[test]
fn nonterminating_rational_singleton_has_no_decimal_equal() {
    let registry = CheckerRegistry::new();
    let ranges = [
        DataRange::Datatype(Datatype::Decimal),
        point(Datatype::OwlRational, "1/3"),
    ];
    assert_eq!(
        solve_numeric_constraints(
            &ranges,
            &[(0, 1)],
            &[],
            &registry,
            JointNumericLimits::default(),
        ),
        JointNumericOutcome::Unsatisfiable
    );
}

#[test]
fn dense_hall_obstruction_is_detected_without_permutation_search() {
    let registry = CheckerRegistry::new();
    let choices = DataRange::Intersection(vec![
        DataRange::Datatype(Datatype::OwlRational),
        DataRange::OneOf(vec![
            Literal::typed("0", Datatype::OwlRational),
            Literal::typed("1", Datatype::OwlRational),
        ]),
    ]);
    let ranges = vec![choices; 3];
    assert_eq!(
        solve_numeric_constraints(
            &ranges,
            &[],
            &[(0, 1), (0, 2), (1, 2)],
            &registry,
            JointNumericLimits::default(),
        ),
        JointNumericOutcome::Unsatisfiable
    );
}

#[test]
fn qualified_dense_maximum_branches_over_exact_equalities() {
    let registry = CheckerRegistry::new();
    let ranges = [
        point(Datatype::OwlRational, "0"),
        point(Datatype::OwlRational, "1"),
        point(Datatype::OwlRational, "2"),
    ];
    let maxima = [QualifiedNumericMaximum {
        variables: vec![0, 1, 2],
        range: DataRange::Datatype(Datatype::OwlReal),
        bound: 2,
    }];
    assert_eq!(
        solve_numeric_constraints_with_maxima(
            &ranges,
            &[],
            &[],
            &maxima,
            &registry,
            JointNumericLimits::default(),
        ),
        JointNumericOutcome::Unsatisfiable
    );
}

#[test]
fn literal_maximum_counts_every_numeric_stratum() {
    let registry = CheckerRegistry::new();
    let ranges = [
        point(Datatype::Integer, "0"),
        point(Datatype::Decimal, "0.5"),
        point(Datatype::OwlRational, "1/3"),
    ];
    let maxima = [QualifiedNumericMaximum {
        variables: vec![0, 1, 2],
        range: DataRange::Datatype(Datatype::RdfsLiteral),
        bound: 2,
    }];
    assert_eq!(
        solve_numeric_constraints_with_maxima(
            &ranges,
            &[],
            &[(0, 1), (0, 2), (1, 2)],
            &maxima,
            &registry,
            JointNumericLimits::default(),
        ),
        JointNumericOutcome::Unsatisfiable
    );
}

#[test]
fn narrow_decimal_interval_colours_a_large_clique() {
    let registry = CheckerRegistry::new();
    let range = bounded(Datatype::Decimal, "0", "0.000000000000000000000000000001");
    let ranges = vec![range; 16];
    let disequalities = (0..ranges.len())
        .flat_map(|left| (left + 1..ranges.len()).map(move |right| (left, right)))
        .collect::<Vec<_>>();
    let JointNumericOutcome::Satisfiable(model) = solve_numeric_constraints(
        &ranges,
        &[],
        &disequalities,
        &registry,
        JointNumericLimits::default(),
    ) else {
        panic!("a nonempty decimal interval has enough values for the clique");
    };
    for left in 0..model.values.len() {
        for right in left + 1..model.values.len() {
            assert!(
                !finite_value_eq(&model.values[left], &model.values[right], &registry).unwrap()
            );
        }
    }
}

#[test]
fn rational_domain_escapes_decimal_zero_maximum_with_distinct_witnesses() {
    let registry = CheckerRegistry::new();
    let ranges = vec![DataRange::Datatype(Datatype::OwlRational); 12];
    let disequalities = (0..ranges.len())
        .flat_map(|left| (left + 1..ranges.len()).map(move |right| (left, right)))
        .collect::<Vec<_>>();
    let maxima = [QualifiedNumericMaximum {
        variables: (0..ranges.len()).collect(),
        range: DataRange::Datatype(Datatype::Decimal),
        bound: 0,
    }];
    let JointNumericOutcome::Satisfiable(model) = solve_numeric_constraints_with_maxima(
        &ranges,
        &[],
        &disequalities,
        &maxima,
        &registry,
        JointNumericLimits::default(),
    ) else {
        panic!("nondecimal rationals provide an infinite outside layer");
    };
    for value in &model.values {
        assert_eq!(
            DataRange::Datatype(Datatype::OwlRational).satisfies(value, &registry),
            Ok(true)
        );
        assert_eq!(
            DataRange::Datatype(Datatype::Decimal).satisfies(value, &registry),
            Ok(false)
        );
    }
    for left in 0..model.values.len() {
        for right in left + 1..model.values.len() {
            assert!(
                !finite_value_eq(&model.values[left], &model.values[right], &registry).unwrap()
            );
        }
    }
}

#[test]
fn decimal_domain_escapes_integer_zero_maximum_with_distinct_witnesses() {
    let registry = CheckerRegistry::new();
    let ranges = vec![DataRange::Datatype(Datatype::Decimal); 12];
    let disequalities = (0..ranges.len())
        .flat_map(|left| (left + 1..ranges.len()).map(move |right| (left, right)))
        .collect::<Vec<_>>();
    let maxima = [QualifiedNumericMaximum {
        variables: (0..ranges.len()).collect(),
        range: DataRange::Datatype(Datatype::Integer),
        bound: 0,
    }];
    let JointNumericOutcome::Satisfiable(model) = solve_numeric_constraints_with_maxima(
        &ranges,
        &[],
        &disequalities,
        &maxima,
        &registry,
        JointNumericLimits::default(),
    ) else {
        panic!("noninteger decimals provide an infinite outside layer");
    };
    for value in &model.values {
        assert_eq!(
            DataRange::Datatype(Datatype::Decimal).satisfies(value, &registry),
            Ok(true)
        );
        assert_eq!(
            DataRange::Datatype(Datatype::Integer).satisfies(value, &registry),
            Ok(false)
        );
    }
}

#[test]
fn explicit_proper_subcarrier_complements_are_solved() {
    let registry = CheckerRegistry::new();
    let ranges = [
        DataRange::Intersection(vec![
            DataRange::Datatype(Datatype::Decimal),
            DataRange::Complement(Box::new(DataRange::Datatype(Datatype::Integer))),
        ]),
        DataRange::Intersection(vec![
            DataRange::Datatype(Datatype::OwlRational),
            DataRange::Complement(Box::new(DataRange::Datatype(Datatype::Decimal))),
        ]),
    ];
    let outcome = solve_numeric_constraints(
        &ranges,
        &[],
        &[(0, 1)],
        &registry,
        JointNumericLimits::default(),
    );
    let JointNumericOutcome::Satisfiable(model) = outcome else {
        panic!("both proper carrier differences have constructive witnesses: {outcome:?}");
    };
    assert_eq!(ranges[0].satisfies(&model.values[0], &registry), Ok(true));
    assert_eq!(ranges[1].satisfies(&model.values[1], &registry), Ok(true));
    assert!(!finite_value_eq(&model.values[0], &model.values[1], &registry).unwrap());
}

#[test]
fn narrow_intervals_retain_members_of_each_proper_dense_layer() {
    let registry = CheckerRegistry::new();
    let decimal_upper = format!("0.{}1", "0".repeat(79));
    let rational_denominator = format!("1{}", "0".repeat(80));
    let ranges = [
        bounded(Datatype::Decimal, "0", &decimal_upper),
        bounded(
            Datatype::OwlRational,
            "0",
            &format!("1/{rational_denominator}"),
        ),
    ];
    let maxima = [
        QualifiedNumericMaximum {
            variables: vec![0],
            range: DataRange::Datatype(Datatype::Integer),
            bound: 0,
        },
        QualifiedNumericMaximum {
            variables: vec![1],
            range: DataRange::Datatype(Datatype::Decimal),
            bound: 0,
        },
    ];
    let JointNumericOutcome::Satisfiable(model) = solve_numeric_constraints_with_maxima(
        &ranges,
        &[],
        &[],
        &maxima,
        &registry,
        JointNumericLimits::default(),
    ) else {
        panic!("arbitrarily narrow intervals still meet their dense proper layers");
    };
    assert_eq!(ranges[0].satisfies(&model.values[0], &registry), Ok(true));
    assert_eq!(ranges[1].satisfies(&model.values[1], &registry), Ok(true));
    assert_eq!(
        DataRange::Datatype(Datatype::Integer).satisfies(&model.values[0], &registry),
        Ok(false)
    );
    assert_eq!(
        DataRange::Datatype(Datatype::Decimal).satisfies(&model.values[1], &registry),
        Ok(false)
    );
}

#[test]
fn persistent_symbolic_network_solves_dense_cross_carrier_relations() {
    let registry = CheckerRegistry::new();
    let mut network = SymbolicDataNetwork::new();
    let decimal = network.add_variable(point(Datatype::Decimal, "0.5"), None);
    let rational = network.add_variable(point(Datatype::OwlRational, "1/2"), None);
    let other = network.add_variable(
        bounded(Datatype::OwlReal, "0.5", "0.5000000000000000000001"),
        None,
    );
    network.add_equality(decimal, rational, None).unwrap();
    network.add_disequality(rational, other, None).unwrap();

    let SymbolicDataOutcome::Satisfiable(model) =
        network.solve(&registry, JointNumericLimits::default())
    else {
        panic!("the exact dense component has a model");
    };
    assert!(
        finite_value_eq(
            model.value(decimal).unwrap(),
            model.value(rational).unwrap(),
            &registry,
        )
        .unwrap()
    );
    assert_eq!(
        bounded(Datatype::OwlReal, "0.5", "0.5000000000000000000001")
            .satisfies(model.value(other).unwrap(), &registry),
        Ok(true)
    );
}

#[test]
fn symbolic_model_reifies_each_finite_carrier_representation() {
    let registry = CheckerRegistry::new();
    let mut network = SymbolicDataNetwork::new();
    let ranges = [
        finite_carrier_range(Datatype::Decimal, 1),
        finite_carrier_range(Datatype::OwlRational, 1),
        finite_carrier_range(Datatype::OwlReal, 1),
    ];
    let variables = ranges
        .iter()
        .cloned()
        .map(|range| network.add_variable(range, None))
        .collect::<Vec<_>>();
    network
        .add_equality(variables[0], variables[1], None)
        .unwrap();
    network
        .add_equality(variables[1], variables[2], None)
        .unwrap();

    let SymbolicDataOutcome::Satisfiable(model) =
        network.solve(&registry, JointNumericLimits::default())
    else {
        panic!("the three finite carrier aliases denote one value");
    };
    for (variable, range) in variables.into_iter().zip(ranges) {
        assert_eq!(
            range.satisfies(model.value(variable).unwrap(), &registry),
            Ok(true)
        );
    }
}

fn finite_carrier_range(carrier: Datatype, mask: u8) -> DataRange {
    let spellings = match carrier {
        Datatype::Decimal => ["-0.5", "0", "0.5"],
        Datatype::OwlRational => ["-1/2", "0", "1/2"],
        Datatype::OwlReal => ["-0.5", "0", "0.5"],
        _ => unreachable!(),
    };
    DataRange::Intersection(vec![
        DataRange::Datatype(carrier.clone()),
        DataRange::OneOf(
            spellings
                .into_iter()
                .enumerate()
                .filter(|(index, _)| mask & (1 << index) != 0)
                .map(|(_, lexical)| Literal::typed(lexical, carrier.clone()))
                .collect(),
        ),
    ])
}

#[test]
fn mixed_dense_solver_matches_65856_independent_finite_models() {
    let registry = CheckerRegistry::new();
    let pairs = [(0, 1), (0, 2), (1, 2)];
    let mut checked = 0usize;
    for left_mask in 1u8..8 {
        for middle_mask in 1u8..8 {
            for right_mask in 1u8..8 {
                let masks = [left_mask, middle_mask, right_mask];
                let ranges = [
                    finite_carrier_range(Datatype::Decimal, left_mask),
                    finite_carrier_range(Datatype::OwlRational, middle_mask),
                    finite_carrier_range(Datatype::OwlReal, right_mask),
                ];
                for equality_mask in 0u8..8 {
                    let equalities = pairs
                        .into_iter()
                        .enumerate()
                        .filter(|(index, _)| equality_mask & (1 << index) != 0)
                        .map(|(_, pair)| pair)
                        .collect::<Vec<_>>();
                    for disequality_mask in 0u8..8 {
                        let disequalities = pairs
                            .into_iter()
                            .enumerate()
                            .filter(|(index, _)| disequality_mask & (1 << index) != 0)
                            .map(|(_, pair)| pair)
                            .collect::<Vec<_>>();
                        for bound in [None, Some(1u32), Some(2u32)] {
                            let maxima = bound
                                .map(|bound| QualifiedNumericMaximum {
                                    variables: vec![0, 1, 2],
                                    range: DataRange::Datatype(Datatype::OwlReal),
                                    bound,
                                })
                                .into_iter()
                                .collect::<Vec<_>>();
                            let expected = (0..3).any(|a| {
                                (0..3).any(|b| {
                                    (0..3).any(|c| {
                                        let assignment = [a, b, c];
                                        assignment.iter().enumerate().all(|(variable, value)| {
                                            masks[variable] & (1 << value) != 0
                                        }) && equalities
                                            .iter()
                                            .all(|&(x, y)| assignment[x] == assignment[y])
                                            && disequalities
                                                .iter()
                                                .all(|&(x, y)| assignment[x] != assignment[y])
                                            && bound.is_none_or(|bound| {
                                                assignment
                                                    .into_iter()
                                                    .collect::<std::collections::BTreeSet<_>>()
                                                    .len()
                                                    <= bound as usize
                                            })
                                    })
                                })
                            });
                            let outcome = solve_numeric_constraints_with_maxima(
                                &ranges,
                                &equalities,
                                &disequalities,
                                &maxima,
                                &registry,
                                JointNumericLimits::default(),
                            );
                            match outcome {
                                JointNumericOutcome::Satisfiable(model) => {
                                    assert!(
                                        expected,
                                        "masks={masks:?} eq={equality_mask:b} ne={disequality_mask:b} bound={bound:?}"
                                    );
                                    assert!(
                                        model.values.iter().zip(&ranges).all(|(value, range)| {
                                            range.satisfies(value, &registry) == Ok(true)
                                        }),
                                        "values={:?} masks={masks:?} eq={equality_mask:b} ne={disequality_mask:b} bound={bound:?}",
                                        model.values
                                    );
                                }
                                JointNumericOutcome::Unsatisfiable => assert!(
                                    !expected,
                                    "masks={masks:?} eq={equality_mask:b} ne={disequality_mask:b} bound={bound:?}"
                                ),
                                JointNumericOutcome::Unknown(reason) => {
                                    panic!("finite exact model became Unknown: {reason:?}")
                                }
                            }
                            checked += 1;
                        }
                    }
                }
            }
        }
    }
    assert_eq!(checked, 65_856);
}

fn stratified_finite_range(mask: u8) -> DataRange {
    DataRange::Intersection(vec![
        DataRange::Datatype(Datatype::OwlRational),
        DataRange::OneOf(
            ["0", "1/2", "1/3"]
                .into_iter()
                .enumerate()
                .filter(|(index, _)| mask & (1 << index) != 0)
                .map(|(_, lexical)| rational_literal(lexical))
                .collect(),
        ),
    ])
}

#[test]
fn stratified_maxima_match_109760_independent_finite_models() {
    let registry = CheckerRegistry::new();
    let pairs = [(0, 1), (0, 2), (1, 2)];
    let maximum_modes = [
        None,
        Some((Datatype::Integer, 0u32)),
        Some((Datatype::Integer, 1u32)),
        Some((Datatype::Decimal, 0u32)),
        Some((Datatype::Decimal, 1u32)),
    ];
    let mut checked = 0usize;
    for left_mask in 1u8..8 {
        for middle_mask in 1u8..8 {
            for right_mask in 1u8..8 {
                let masks = [left_mask, middle_mask, right_mask];
                let ranges = masks.map(stratified_finite_range);
                for equality_mask in 0u8..8 {
                    let equalities = pairs
                        .into_iter()
                        .enumerate()
                        .filter(|(index, _)| equality_mask & (1 << index) != 0)
                        .map(|(_, pair)| pair)
                        .collect::<Vec<_>>();
                    for disequality_mask in 0u8..8 {
                        let disequalities = pairs
                            .into_iter()
                            .enumerate()
                            .filter(|(index, _)| disequality_mask & (1 << index) != 0)
                            .map(|(_, pair)| pair)
                            .collect::<Vec<_>>();
                        for mode in &maximum_modes {
                            let maxima = mode
                                .clone()
                                .map(|(qualifier, bound)| QualifiedNumericMaximum {
                                    variables: vec![0, 1, 2],
                                    range: DataRange::Datatype(qualifier),
                                    bound,
                                })
                                .into_iter()
                                .collect::<Vec<_>>();
                            let expected = (0..3).any(|a| {
                                (0..3).any(|b| {
                                    (0..3).any(|c| {
                                        let assignment = [a, b, c];
                                        assignment.iter().enumerate().all(|(variable, value)| {
                                            masks[variable] & (1 << value) != 0
                                        }) && equalities
                                            .iter()
                                            .all(|&(x, y)| assignment[x] == assignment[y])
                                            && disequalities
                                                .iter()
                                                .all(|&(x, y)| assignment[x] != assignment[y])
                                            && mode.as_ref().is_none_or(|(qualifier, bound)| {
                                                assignment
                                                    .into_iter()
                                                    .filter(|value| match qualifier {
                                                        Datatype::Integer => *value == 0,
                                                        Datatype::Decimal => *value <= 1,
                                                        _ => unreachable!(),
                                                    })
                                                    .collect::<std::collections::BTreeSet<_>>()
                                                    .len()
                                                    <= *bound as usize
                                            })
                                    })
                                })
                            });
                            let outcome = solve_numeric_constraints_with_maxima(
                                &ranges,
                                &equalities,
                                &disequalities,
                                &maxima,
                                &registry,
                                JointNumericLimits::default(),
                            );
                            match outcome {
                                JointNumericOutcome::Satisfiable(model) => {
                                    assert!(
                                        expected,
                                        "masks={masks:?} eq={equality_mask:b} ne={disequality_mask:b} mode={mode:?}"
                                    );
                                    assert!(
                                        model
                                            .values
                                            .iter()
                                            .zip(&ranges)
                                            .all(|(value, range)| range
                                                .satisfies(value, &registry)
                                                == Ok(true))
                                    );
                                }
                                JointNumericOutcome::Unsatisfiable => assert!(
                                    !expected,
                                    "masks={masks:?} eq={equality_mask:b} ne={disequality_mask:b} mode={mode:?}"
                                ),
                                JointNumericOutcome::Unknown(reason) => {
                                    panic!("finite stratified model became Unknown: {reason:?}")
                                }
                            }
                            checked += 1;
                        }
                    }
                }
            }
        }
    }
    assert_eq!(checked, 109_760);
}

#[test]
fn finite_decimal_outside_integer_qualifier_does_not_consume_capacity() {
    let registry = CheckerRegistry::new();
    let ranges = [
        DataRange::Datatype(Datatype::Integer),
        point(Datatype::Decimal, "1.5"),
    ];
    let maxima = [QualifiedNumericMaximum {
        variables: vec![0, 1],
        range: DataRange::Datatype(Datatype::Integer),
        bound: 1,
    }];
    let outcome = solve_numeric_constraints_with_maxima(
        &ranges,
        &[],
        &[],
        &maxima,
        &registry,
        JointNumericLimits::default(),
    );
    assert!(matches!(outcome, JointNumericOutcome::Satisfiable(_)));
}
