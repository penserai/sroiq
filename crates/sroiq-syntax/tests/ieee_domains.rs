use sroiq_syntax::datatype::constraints::finite_value_eq;
use sroiq_syntax::datatype::joint::{
    JointDataLimits, JointDataOutcome, QualifiedDataMaximum, solve_data_constraints,
    solve_data_constraints_with_maxima,
};
use sroiq_syntax::datatype::{CheckerRegistry, DataRange, Datatype, Facet, Literal};

fn points(base: &Datatype) -> Vec<Literal> {
    (0..4)
        .map(|offset| {
            Literal::typed(
                if *base == Datatype::Float {
                    f32::from_bits(1f32.to_bits() + offset).to_string()
                } else {
                    f64::from_bits(1f64.to_bits() + u64::from(offset)).to_string()
                },
                base.clone(),
            )
        })
        .collect()
}

fn window(base: &Datatype, values: &[Literal]) -> DataRange {
    DataRange::Restriction {
        base: base.clone(),
        facets: vec![
            (Facet::MinInclusive, values[0].clone()),
            (Facet::MaxInclusive, values[3].clone()),
        ],
    }
}

fn mask_range(base: &Datatype, values: &[Literal], mask: u8) -> DataRange {
    DataRange::Intersection(vec![
        window(base, values),
        DataRange::Complement(Box::new(DataRange::OneOf(
            values
                .iter()
                .enumerate()
                .filter_map(|(i, value)| ((mask & (1 << i)) == 0).then_some(value.clone()))
                .collect(),
        ))),
    ])
}

#[test]
fn ieee_interval_holes_and_hall_matching_agree_with_an_independent_four_value_oracle() {
    let registry = CheckerRegistry::new();
    for base in [Datatype::Float, Datatype::Double] {
        let values = points(&base);
        for a in [0, 1, 3, 5, 7, 15] {
            for b in [0, 1, 3, 5, 7, 15] {
                for c in [0, 1, 3, 5, 7, 15] {
                    let masks = [a, b, c];
                    let ranges: Vec<_> = masks
                        .iter()
                        .map(|&mask| mask_range(&base, &values, mask))
                        .collect();
                    let expected = (0..4).any(|i| {
                        (0..4).any(|j| {
                            (0..4).any(|k| {
                                i != j
                                    && i != k
                                    && j != k
                                    && (a & (1 << i)) != 0
                                    && (b & (1 << j)) != 0
                                    && (c & (1 << k)) != 0
                            })
                        })
                    });
                    match solve_data_constraints(
                        &ranges,
                        &[],
                        &[(0, 1), (0, 2), (1, 2)],
                        &registry,
                        JointDataLimits::default(),
                    ) {
                        JointDataOutcome::Satisfiable(solution) => {
                            assert!(expected, "{base:?} {masks:?}");
                            for (range, value) in ranges.iter().zip(&solution.values) {
                                assert_eq!(range.satisfies(value, &registry), Ok(true));
                            }
                            for (i, j) in [(0, 1), (0, 2), (1, 2)] {
                                assert!(
                                    !finite_value_eq(
                                        &solution.values[i],
                                        &solution.values[j],
                                        &registry
                                    )
                                    .unwrap()
                                );
                            }
                        }
                        JointDataOutcome::Unsatisfiable => assert!(!expected, "{base:?} {masks:?}"),
                        other => panic!("unexpected {other:?}: {base:?} {masks:?}"),
                    }
                }
            }
        }
    }
}

#[test]
fn ieee_qualified_maxima_use_exact_membership_and_distinct_identity() {
    let registry = CheckerRegistry::new();
    let disequalities: Vec<_> = (0..4)
        .flat_map(|i| ((i + 1)..4).map(move |j| (i, j)))
        .collect();
    for base in [Datatype::Float, Datatype::Double] {
        let values = points(&base);
        let ranges = vec![window(&base, &values); 4];
        assert_eq!(ranges[0].known_max_cardinality(), Some(4));
        for mask in 0u8..16 {
            let qualified = mask_range(&base, &values, mask);
            assert_eq!(
                qualified.known_max_cardinality(),
                Some(u128::from(mask.count_ones()))
            );
            for bound in 0..=4 {
                let maximum = QualifiedDataMaximum {
                    variables: vec![0, 1, 2, 3],
                    range: qualified.clone(),
                    bound,
                };
                let answer = solve_data_constraints_with_maxima(
                    &ranges,
                    &[],
                    &disequalities,
                    &[maximum],
                    &registry,
                    JointDataLimits::default(),
                );
                let expected = mask.count_ones() <= bound;
                match answer {
                    JointDataOutcome::Satisfiable(solution) => {
                        assert!(expected);
                        let count = solution
                            .values
                            .iter()
                            .filter(|value| qualified.satisfies(value, &registry).unwrap())
                            .count();
                        assert!(count <= bound as usize);
                        for &(i, j) in &disequalities {
                            assert!(
                                !finite_value_eq(
                                    &solution.values[i],
                                    &solution.values[j],
                                    &registry
                                )
                                .unwrap()
                            );
                        }
                    }
                    JointDataOutcome::Unsatisfiable => assert!(!expected),
                    other => panic!("unexpected {other:?}: {base:?} mask={mask} bound={bound}"),
                }
            }
        }
    }
}

#[test]
fn ieee_zero_nan_and_infinity_domains_keep_cardinality_and_witnesses_exact() {
    let registry = CheckerRegistry::new();
    for base in [Datatype::Float, Datatype::Double] {
        let lit = |s| Literal::typed(s, base.clone());
        let zeros = DataRange::Restriction {
            base: base.clone(),
            facets: vec![
                (Facet::MinInclusive, lit("0")),
                (Facet::MaxInclusive, lit("-0")),
            ],
        };
        assert_eq!(zeros.known_max_cardinality(), Some(2));
        assert!(matches!(
            solve_data_constraints(
                &[zeros.clone(), zeros.clone()],
                &[],
                &[(0, 1)],
                &registry,
                JointDataLimits::default()
            ),
            JointDataOutcome::Satisfiable(_)
        ));
        assert!(matches!(
            solve_data_constraints(
                &[zeros.clone(), zeros.clone(), zeros],
                &[],
                &[(0, 1), (0, 2), (1, 2)],
                &registry,
                JointDataLimits::default()
            ),
            JointDataOutcome::Unsatisfiable
        ));
        let ordered = DataRange::Restriction {
            base: base.clone(),
            facets: vec![(Facet::MinInclusive, lit("-INF"))],
        };
        let nan = DataRange::Intersection(vec![
            DataRange::Datatype(base.clone()),
            DataRange::Complement(Box::new(ordered)),
        ]);
        assert_eq!(nan.known_max_cardinality(), Some(1));
        let JointDataOutcome::Satisfiable(solution) = solve_data_constraints(
            &[nan.clone()],
            &[],
            &[],
            &registry,
            JointDataLimits::default(),
        ) else {
            panic!("NaN singleton needs a witness")
        };
        assert_eq!(solution.values, [lit("NaN")]);
        assert_eq!(solution.forced, [true]);
        assert!(matches!(
            solve_data_constraints(
                &[nan.clone(), nan],
                &[],
                &[(0, 1)],
                &registry,
                JointDataLimits::default()
            ),
            JointDataOutcome::Unsatisfiable
        ));
        let impossible = DataRange::Restriction {
            base: base.clone(),
            facets: vec![(Facet::MinExclusive, lit("INF"))],
        };
        assert_eq!(impossible.known_max_cardinality(), Some(0));
        assert!(matches!(
            solve_data_constraints(
                &[impossible],
                &[],
                &[],
                &registry,
                JointDataLimits::default()
            ),
            JointDataOutcome::Unsatisfiable
        ));
    }
    assert!(matches!(
        solve_data_constraints(
            &[
                DataRange::Datatype(Datatype::Float),
                DataRange::Datatype(Datatype::Double)
            ],
            &[(0, 1)],
            &[],
            &registry,
            JointDataLimits::default()
        ),
        JointDataOutcome::Unsatisfiable
    ));
}
