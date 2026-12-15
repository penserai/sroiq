use sroiq_syntax::datatype::constraints::finite_value_eq;
use sroiq_syntax::datatype::joint::{
    JointDataLimits, JointDataOutcome, QualifiedDataMaximum, solve_data_constraints,
    solve_data_constraints_with_maxima,
};
use sroiq_syntax::datatype::{
    CheckerRegistry, DataRange, Datatype, Facet, Literal, SymbolicDataNetwork, SymbolicDataOutcome,
};

fn language(text: &str, tag: &str) -> Literal {
    Literal::typed(
        text,
        Datatype::Custom("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString".into()),
    )
    .with_lang(tag)
}

fn clique(size: usize) -> Vec<(usize, usize)> {
    (0..size)
        .flat_map(|left| (left + 1..size).map(move |right| (left, right)))
        .collect()
}

fn length_range(datatype: Datatype, facet: Facet, value: u64) -> DataRange {
    DataRange::Restriction {
        base: datatype,
        facets: vec![(facet, Literal::int_literal(value.to_string()))],
    }
}

fn pattern_range(datatype: Datatype, pattern: &str) -> DataRange {
    DataRange::Restriction {
        base: datatype,
        facets: vec![(Facet::Pattern, Literal::string_literal(pattern))],
    }
}

#[test]
fn boolean_clique_is_exhausted_exactly() {
    let ranges = vec![DataRange::Datatype(Datatype::Boolean); 3];
    assert_eq!(
        solve_data_constraints(
            &ranges,
            &[],
            &clique(ranges.len()),
            &CheckerRegistry::new(),
            JointDataLimits::default(),
        ),
        JointDataOutcome::Unsatisfiable
    );

    let only_true = DataRange::Intersection(vec![
        DataRange::Datatype(Datatype::Boolean),
        DataRange::Complement(Box::new(DataRange::OneOf(vec![Literal::typed(
            "false",
            Datatype::Boolean,
        )]))),
    ]);
    assert_eq!(
        solve_data_constraints(
            &[only_true.clone(), only_true],
            &[],
            &[(0, 1)],
            &CheckerRegistry::new(),
            JointDataLimits::default(),
        ),
        JointDataOutcome::Unsatisfiable
    );
}

#[test]
fn infinite_foreign_carriers_supply_degree_bounded_cliques() {
    let registry = CheckerRegistry::new();
    let language_datatype = language("", "en").datatype;
    for datatype in [
        Datatype::String,
        language_datatype,
        Datatype::HexBinary,
        Datatype::DateTime,
        Datatype::Float,
        Datatype::Double,
    ] {
        let ranges = vec![DataRange::Datatype(datatype.clone()); 12];
        let JointDataOutcome::Satisfiable(model) = solve_data_constraints(
            &ranges,
            &[],
            &clique(ranges.len()),
            &registry,
            JointDataLimits::default(),
        ) else {
            panic!("{datatype:?} has at least twelve distinct represented values");
        };
        for (range, value) in ranges.iter().zip(&model.values) {
            assert_eq!(range.satisfies(value, &registry), Ok(true));
        }
        for left in 0..model.values.len() {
            for right in left + 1..model.values.len() {
                assert!(
                    !finite_value_eq(&model.values[left], &model.values[right], &registry).unwrap()
                );
            }
        }
    }
}

#[test]
fn binary_carriers_and_temporal_offsets_have_distinct_value_identity() {
    let registry = CheckerRegistry::new();
    for (left, right) in [
        (
            Literal::typed("00FF", Datatype::HexBinary),
            Literal::typed("AP8=", Datatype::Base64Binary),
        ),
        (
            Literal::typed("", Datatype::HexBinary),
            Literal::typed("", Datatype::Base64Binary),
        ),
        (
            Literal::typed("2026-09-16T12:00:00Z", Datatype::DateTime),
            Literal::typed("2026-09-16T05:00:00-07:00", Datatype::DateTimeStamp),
        ),
        (
            Literal::typed("2026-09-16T12:00:00", Datatype::DateTime),
            Literal::typed("2026-09-16T12:00:00Z", Datatype::DateTime),
        ),
    ] {
        let ranges = [
            DataRange::OneOf(vec![left.clone()]),
            DataRange::OneOf(vec![right.clone()]),
        ];
        assert_eq!(finite_value_eq(&left, &right, &registry), Ok(false));
        assert_eq!(ranges[0].satisfies(&right, &registry), Ok(false));
        assert_eq!(
            solve_data_constraints(
                &ranges,
                &[(0, 1)],
                &[],
                &registry,
                JointDataLimits::default()
            ),
            JointDataOutcome::Unsatisfiable
        );
        assert!(matches!(
            solve_data_constraints(
                &ranges,
                &[],
                &[(0, 1)],
                &registry,
                JointDataLimits::default()
            ),
            JointDataOutcome::Satisfiable(_)
        ));
    }
    for (source, target) in [
        (Datatype::HexBinary, Datatype::Base64Binary),
        (Datatype::Base64Binary, Datatype::HexBinary),
    ] {
        assert_eq!(
            DataRange::Datatype(target.clone())
                .satisfies(&Literal::typed("", source.clone()), &registry),
            Ok(false)
        );
        assert_eq!(
            solve_data_constraints(
                &[DataRange::Intersection(vec![
                    DataRange::Datatype(source),
                    DataRange::Datatype(target)
                ])],
                &[],
                &[],
                &registry,
                JointDataLimits::default()
            ),
            JointDataOutcome::Unsatisfiable
        );
    }
    assert_eq!(
        DataRange::Datatype(Datatype::DateTimeStamp).satisfies(
            &Literal::typed("2026-09-16T12:00:00Z", Datatype::DateTime),
            &registry
        ),
        Ok(true)
    );
}

#[test]
fn binary_union_retains_both_empty_values_and_same_type_aliases() {
    let registry = CheckerRegistry::new();
    let empty_binary = DataRange::Union(
        [Datatype::HexBinary, Datatype::Base64Binary]
            .into_iter()
            .map(|base| DataRange::Restriction {
                base,
                facets: vec![(Facet::Length, Literal::int_literal("0"))],
            })
            .collect(),
    );
    assert!(matches!(
        solve_data_constraints(
            &[empty_binary.clone(), empty_binary.clone()],
            &[],
            &[(0, 1)],
            &registry,
            JointDataLimits::default()
        ),
        JointDataOutcome::Satisfiable(_)
    ));
    assert_eq!(
        solve_data_constraints(
            &[empty_binary.clone(), empty_binary.clone(), empty_binary],
            &[],
            &[(0, 1), (0, 2), (1, 2)],
            &registry,
            JointDataLimits::default()
        ),
        JointDataOutcome::Unsatisfiable
    );
    for (left, right) in [
        (
            Literal::typed("00ff", Datatype::HexBinary),
            Literal::typed("00FF", Datatype::HexBinary),
        ),
        (
            Literal::typed("A P8=", Datatype::Base64Binary),
            Literal::typed("AP8=", Datatype::Base64Binary),
        ),
    ] {
        assert_eq!(finite_value_eq(&left, &right, &registry), Ok(true));
    }
}

#[test]
fn ieee_signed_zeroes_are_distinct_and_nan_is_canonical() {
    let registry = CheckerRegistry::new();
    for datatype in [Datatype::Float, Datatype::Double] {
        let positive_zero = Literal::typed("+0.0", datatype.clone());
        let negative_zero = Literal::typed("-0.0", datatype.clone());
        let nan = Literal::typed("NaN", datatype.clone());

        assert_eq!(
            finite_value_eq(&positive_zero, &negative_zero, &registry),
            Ok(false)
        );
        assert_eq!(finite_value_eq(&nan, &nan, &registry), Ok(true));
        assert!(matches!(
            solve_data_constraints(
                &[
                    DataRange::OneOf(vec![positive_zero]),
                    DataRange::OneOf(vec![negative_zero]),
                ],
                &[],
                &[(0, 1)],
                &registry,
                JointDataLimits::default(),
            ),
            JointDataOutcome::Satisfiable(_)
        ));
    }
}

#[test]
fn mixed_qualified_maximum_counts_every_foreign_carrier() {
    let registry = CheckerRegistry::new();
    let ranges = [
        DataRange::OneOf(vec![Literal::typed("true", Datatype::Boolean)]),
        DataRange::OneOf(vec![Literal::string_literal("true")]),
        DataRange::OneOf(vec![Literal::typed("74727565", Datatype::HexBinary)]),
    ];
    let maxima = [QualifiedDataMaximum {
        variables: vec![0, 1, 2],
        range: DataRange::Datatype(Datatype::RdfsLiteral),
        bound: 2,
    }];
    assert_eq!(
        solve_data_constraints_with_maxima(
            &ranges,
            &[],
            &clique(3),
            &maxima,
            &registry,
            JointDataLimits::default(),
        ),
        JointDataOutcome::Unsatisfiable
    );
}

#[test]
fn finite_exclusions_continue_infinite_foreign_domains() {
    let registry = CheckerRegistry::new();
    let excluded = (0..24)
        .map(|index| Literal::string_literal(format!("sroiq-{index}")))
        .collect::<Vec<_>>();
    let ranges = vec![
        DataRange::Intersection(vec![
            DataRange::Datatype(Datatype::String),
            DataRange::Complement(Box::new(DataRange::OneOf(excluded))),
        ]);
        16
    ];
    let JointDataOutcome::Satisfiable(model) = solve_data_constraints(
        &ranges,
        &[],
        &clique(ranges.len()),
        &registry,
        JointDataLimits::default(),
    ) else {
        panic!("finite subtraction from strings remains infinite");
    };
    assert!(
        model
            .values
            .iter()
            .zip(&ranges)
            .all(|(value, range)| range.satisfies(value, &registry) == Ok(true))
    );
}

#[test]
fn length_domains_prove_singletons_contradictions_and_large_cliques() {
    let registry = CheckerRegistry::new();
    for datatype in [
        Datatype::String,
        Datatype::AnyUri,
        Datatype::HexBinary,
        Datatype::Base64Binary,
    ] {
        let empty_value = length_range(datatype.clone(), Facet::Length, 0);
        assert_eq!(
            solve_data_constraints(
                &[empty_value.clone(), empty_value.clone()],
                &[],
                &[(0, 1)],
                &registry,
                JointDataLimits::default(),
            ),
            JointDataOutcome::Unsatisfiable,
            "length zero contains exactly one value for {datatype:?}"
        );

        let contradiction = DataRange::Restriction {
            base: datatype.clone(),
            facets: vec![
                (Facet::MinLength, Literal::int_literal("2")),
                (Facet::MaxLength, Literal::int_literal("1")),
            ],
        };
        assert_eq!(
            solve_data_constraints(
                &[contradiction],
                &[],
                &[],
                &registry,
                JointDataLimits::default(),
            ),
            JointDataOutcome::Unsatisfiable,
            "contradictory length bounds are empty for {datatype:?}"
        );

        let exact_three = length_range(datatype.clone(), Facet::Length, 3);
        let ranges = vec![exact_three.clone(); 12];
        let JointDataOutcome::Satisfiable(model) = solve_data_constraints(
            &ranges,
            &[],
            &clique(ranges.len()),
            &registry,
            JointDataLimits::default(),
        ) else {
            panic!("length-three {datatype:?} values support a twelve-clique");
        };
        assert!(
            model
                .values
                .iter()
                .all(|value| exact_three.satisfies(value, &registry) == Ok(true))
        );
    }

    assert_eq!(
        DataRange::Datatype(Datatype::AnyUri)
            .satisfies(&Literal::typed("", Datatype::AnyUri), &registry),
        Ok(true)
    );
}

#[test]
fn length_domains_are_closed_under_boolean_range_operations() {
    let registry = CheckerRegistry::new();
    let length_zero = length_range(Datatype::String, Facet::Length, 0);
    let length_one = length_range(Datatype::String, Facet::Length, 1);
    let length_two = length_range(Datatype::String, Facet::Length, 2);
    let only_zero = DataRange::Intersection(vec![
        DataRange::Datatype(Datatype::String),
        length_range(Datatype::String, Facet::MaxLength, 1),
        DataRange::Complement(Box::new(length_one)),
    ]);
    assert_eq!(
        solve_data_constraints(
            &[only_zero.clone(), only_zero],
            &[],
            &[(0, 1)],
            &registry,
            JointDataLimits::default(),
        ),
        JointDataOutcome::Unsatisfiable
    );

    let only_two = DataRange::Intersection(vec![
        DataRange::Union(vec![length_zero.clone(), length_two.clone()]),
        DataRange::Complement(Box::new(length_zero)),
    ]);
    let ranges = vec![only_two.clone(); 12];
    let JointDataOutcome::Satisfiable(model) = solve_data_constraints(
        &ranges,
        &[],
        &clique(ranges.len()),
        &registry,
        JointDataLimits::default(),
    ) else {
        panic!("Boolean length algebra should retain the length-two stratum");
    };
    assert!(
        model
            .values
            .iter()
            .all(|value| only_two.satisfies(value, &registry) == Ok(true))
    );
}

#[test]
fn binary_length_capacity_accounts_for_finite_value_exclusions() {
    let registry = CheckerRegistry::new();
    let domain = |excluded: usize| {
        DataRange::Intersection(vec![
            length_range(Datatype::HexBinary, Facet::Length, 1),
            DataRange::Complement(Box::new(DataRange::OneOf(
                (0..excluded)
                    .map(|value| Literal::typed(format!("{value:02X}"), Datatype::HexBinary))
                    .collect(),
            ))),
        ])
    };

    let two_values = domain(254);
    assert!(matches!(
        solve_data_constraints(
            &[two_values.clone(), two_values.clone()],
            &[],
            &[(0, 1)],
            &registry,
            JointDataLimits::default(),
        ),
        JointDataOutcome::Satisfiable(_)
    ));
    assert_eq!(
        solve_data_constraints(
            &[two_values.clone(), two_values.clone(), two_values],
            &[],
            &clique(3),
            &registry,
            JointDataLimits::default(),
        ),
        JointDataOutcome::Unsatisfiable
    );

    let one_value = domain(255);
    assert_eq!(
        solve_data_constraints(
            &[one_value.clone(), one_value],
            &[],
            &[(0, 1)],
            &registry,
            JointDataLimits::default(),
        ),
        JointDataOutcome::Unsatisfiable
    );
}

#[test]
fn oversized_length_witnesses_stop_at_the_candidate_budget() {
    let registry = CheckerRegistry::new();
    let limits = JointDataLimits {
        candidate_bytes: 32,
        ..JointDataLimits::default()
    };
    assert!(matches!(
        solve_data_constraints(
            &[length_range(Datatype::String, Facet::MinLength, 1_000_000)],
            &[],
            &[],
            &registry,
            limits,
        ),
        JointDataOutcome::Unknown(_)
    ));
}

#[test]
fn language_tags_count_toward_the_shared_candidate_budget() {
    let registry = CheckerRegistry::new();
    let range = DataRange::OneOf(vec![language("", "en-US")]);
    for (budget, enough) in [(9, false), (10, true)] {
        let outcome = solve_data_constraints(
            &[range.clone(), range.clone()],
            &[],
            &[],
            &registry,
            JointDataLimits {
                candidate_bytes: budget,
                ..JointDataLimits::default()
            },
        );
        if enough {
            assert!(matches!(outcome, JointDataOutcome::Satisfiable(_)));
        } else {
            assert!(matches!(outcome, JointDataOutcome::Unknown(_)));
        }
    }
}

#[test]
fn pattern_domains_prove_finite_capacity_and_generate_exact_witnesses() {
    let registry = CheckerRegistry::new();
    let two_values = pattern_range(Datatype::String, "a|b");
    let JointDataOutcome::Satisfiable(model) = solve_data_constraints(
        &[two_values.clone(), two_values.clone()],
        &[],
        &[(0, 1)],
        &registry,
        JointDataLimits::default(),
    ) else {
        panic!("two-word regular language must supply two distinct values");
    };
    assert!(model.values.iter().all(|value| {
        matches!(value.lexical.as_str(), "a" | "b")
            && two_values.satisfies(value, &registry) == Ok(true)
    }));
    assert_eq!(
        solve_data_constraints(
            &[two_values.clone(), two_values.clone(), two_values],
            &[],
            &clique(3),
            &registry,
            JointDataLimits::default(),
        ),
        JointDataOutcome::Unsatisfiable
    );
}

#[test]
fn pattern_domains_compose_with_lengths_boolean_ranges_and_exclusions() {
    let registry = CheckerRegistry::new();
    let consonant = DataRange::Restriction {
        base: Datatype::String,
        facets: vec![
            (Facet::Pattern, Literal::string_literal("[a-z-[aeiou]]+")),
            (Facet::Length, Literal::int_literal("1")),
        ],
    };
    let only_b = DataRange::Intersection(vec![
        consonant.clone(),
        pattern_range(Datatype::String, "a|b"),
        DataRange::Complement(Box::new(DataRange::OneOf(vec![Literal::string_literal(
            "a",
        )]))),
    ]);
    assert_eq!(
        solve_data_constraints(
            &[only_b.clone(), only_b],
            &[],
            &[(0, 1)],
            &registry,
            JointDataLimits::default(),
        ),
        JointDataOutcome::Unsatisfiable
    );

    let contradiction = DataRange::Restriction {
        base: Datatype::String,
        facets: vec![
            (Facet::Pattern, Literal::string_literal("[a-z]+")),
            (Facet::Length, Literal::int_literal("0")),
        ],
    };
    assert_eq!(
        solve_data_constraints(
            &[contradiction],
            &[],
            &[],
            &registry,
            JointDataLimits::default(),
        ),
        JointDataOutcome::Unsatisfiable
    );

    let outside_letters = DataRange::Intersection(vec![
        DataRange::Datatype(Datatype::String),
        DataRange::Complement(Box::new(pattern_range(Datatype::String, "[a-z]*"))),
    ]);
    let outside_ranges = vec![outside_letters.clone(); 4];
    let JointDataOutcome::Satisfiable(model) = solve_data_constraints(
        &outside_ranges,
        &[],
        &clique(4),
        &registry,
        JointDataLimits::default(),
    ) else {
        panic!("complemented regular language remains constructive");
    };
    assert!(
        model
            .values
            .iter()
            .all(|value| outside_letters.satisfies(value, &registry) == Ok(true))
    );
}

#[test]
fn anyuri_patterns_use_the_same_xsd_language_as_literal_validation() {
    let registry = CheckerRegistry::new();
    let range = pattern_range(Datatype::AnyUri, "https?://.*");
    let uri_ranges = vec![range.clone(); 6];
    let JointDataOutcome::Satisfiable(model) = solve_data_constraints(
        &uri_ranges,
        &[],
        &clique(6),
        &registry,
        JointDataLimits::default(),
    ) else {
        panic!("URI regular language must supply a six-clique");
    };
    assert!(
        model
            .values
            .iter()
            .all(|value| range.satisfies(value, &registry) == Ok(true))
    );
}

#[test]
fn derived_string_datatypes_are_exact_regular_subsets_of_string() {
    let registry = CheckerRegistry::new();
    let empty = |left: Datatype, right: Datatype| {
        DataRange::Intersection(vec![
            DataRange::Datatype(left),
            DataRange::Complement(Box::new(DataRange::Datatype(right))),
        ])
    };

    // Every NCName is a Name, every Name is an NMTOKEN, and all of those are
    // tokens. These are language inclusions, not tag comparisons.
    for range in [
        empty(Datatype::NcName, Datatype::Name),
        empty(Datatype::Name, Datatype::NmToken),
        empty(Datatype::NmToken, Datatype::Token),
        empty(Datatype::Language, Datatype::Token),
        empty(Datatype::Token, Datatype::NormalizedString),
        empty(Datatype::NormalizedString, Datatype::String),
    ] {
        assert_eq!(
            solve_data_constraints(&[range], &[], &[], &registry, JointDataLimits::default(),),
            JointDataOutcome::Unsatisfiable
        );
    }

    // The converses are proper: witnesses must be built from the shared
    // string carrier even when a complemented derived operand supplied the
    // initial datatype preference.
    let proper_differences = [
        empty(Datatype::String, Datatype::NormalizedString),
        empty(Datatype::NormalizedString, Datatype::Token),
        empty(Datatype::Token, Datatype::NmToken),
        empty(Datatype::NmToken, Datatype::Name),
        empty(Datatype::Name, Datatype::NcName),
    ];
    for range in proper_differences {
        let JointDataOutcome::Satisfiable(model) = solve_data_constraints(
            std::slice::from_ref(&range),
            &[],
            &[],
            &registry,
            JointDataLimits::default(),
        ) else {
            panic!("proper derived-string difference must have a witness: {range:?}");
        };
        assert_eq!(range.satisfies(&model.values[0], &registry), Ok(true));
    }
}

#[test]
fn derived_string_lengths_patterns_and_capacity_compose_exactly() {
    let registry = CheckerRegistry::new();
    let empty_token = length_range(Datatype::Token, Facet::Length, 0);
    let JointDataOutcome::Satisfiable(model) = solve_data_constraints(
        std::slice::from_ref(&empty_token),
        &[],
        &[],
        &registry,
        JointDataLimits::default(),
    ) else {
        panic!("the empty string is the unique zero-length token");
    };
    assert_eq!(model.values[0].lexical, "");
    assert_eq!(model.values[0].datatype, Datatype::Token);
    assert_eq!(
        solve_data_constraints(
            &[empty_token.clone(), empty_token],
            &[],
            &[(0, 1)],
            &registry,
            JointDataLimits::default(),
        ),
        JointDataOutcome::Unsatisfiable
    );

    let one_ncname = pattern_range(Datatype::NcName, "a|:");
    let JointDataOutcome::Satisfiable(model) = solve_data_constraints(
        std::slice::from_ref(&one_ncname),
        &[],
        &[],
        &registry,
        JointDataLimits::default(),
    ) else {
        panic!("the NCName restriction contains a");
    };
    assert_eq!(model.values[0].lexical, "a");
    assert_eq!(
        solve_data_constraints(
            &[one_ncname.clone(), one_ncname],
            &[],
            &[(0, 1)],
            &registry,
            JointDataLimits::default(),
        ),
        JointDataOutcome::Unsatisfiable
    );
}

#[test]
fn string_value_identity_crosses_derived_datatype_tags() {
    let registry = CheckerRegistry::new();
    let string = Literal::typed("part-2", Datatype::String);
    for datatype in [
        Datatype::NormalizedString,
        Datatype::Token,
        Datatype::Name,
        Datatype::NcName,
        Datatype::NmToken,
    ] {
        let derived = Literal::typed("part-2", datatype.clone());
        assert_eq!(finite_value_eq(&string, &derived, &registry), Ok(true));
        assert_eq!(
            DataRange::Datatype(datatype).satisfies(&string, &registry),
            Ok(true)
        );
    }
    assert!(
        finite_value_eq(
            &string,
            &Literal::typed(" part-2", Datatype::Token),
            &registry,
        )
        .is_err()
    );
}

#[test]
fn length_boolean_algebra_matches_independent_finite_masks() {
    let registry = CheckerRegistry::new();
    let mask_range = |mask: u8| {
        let parts = (0..4)
            .filter(|length| mask & (1 << length) != 0)
            .map(|length| length_range(Datatype::HexBinary, Facet::Length, length))
            .collect::<Vec<_>>();
        if parts.is_empty() {
            DataRange::Restriction {
                base: Datatype::HexBinary,
                facets: vec![
                    (Facet::MinLength, Literal::int_literal("1")),
                    (Facet::MaxLength, Literal::int_literal("0")),
                ],
            }
        } else {
            DataRange::Union(parts)
        }
    };
    let bounded = length_range(Datatype::HexBinary, Facet::MaxLength, 3);
    let mut checked = 0usize;

    for left in 0u8..16 {
        for right in 0u8..16 {
            let cases = [
                (
                    DataRange::Intersection(vec![mask_range(left), mask_range(right)]),
                    left & right,
                ),
                (
                    DataRange::Union(vec![mask_range(left), mask_range(right)]),
                    left | right,
                ),
                (
                    DataRange::Intersection(vec![
                        bounded.clone(),
                        DataRange::Complement(Box::new(mask_range(left))),
                    ]),
                    !left & 0x0f,
                ),
            ];
            for (range, expected) in cases {
                match solve_data_constraints(
                    std::slice::from_ref(&range),
                    &[],
                    &[],
                    &registry,
                    JointDataLimits::default(),
                ) {
                    JointDataOutcome::Satisfiable(model) => {
                        assert_ne!(expected, 0, "empty length mask produced a model");
                        let value = &model.values[0];
                        let length = value.lexical.len() / 2;
                        assert!(expected & (1 << length) != 0);
                        assert_eq!(range.satisfies(value, &registry), Ok(true));
                    }
                    JointDataOutcome::Unsatisfiable => {
                        assert_eq!(expected, 0, "nonempty length mask was rejected")
                    }
                    JointDataOutcome::Unknown(reason) => {
                        panic!("bounded length mask became unknown: {reason:?}")
                    }
                }
                checked += 1;
            }
        }
    }
    assert_eq!(checked, 768);
}

#[test]
fn persistent_network_solves_nonnumeric_components() {
    let registry = CheckerRegistry::new();
    let mut network = SymbolicDataNetwork::new();
    let left = network.add_variable(DataRange::Datatype(Datatype::String), None);
    let right = network.add_variable(DataRange::Datatype(Datatype::String), None);
    network.add_disequality(left, right, None).unwrap();
    let SymbolicDataOutcome::Satisfiable(model) =
        network.solve(&registry, JointDataLimits::default())
    else {
        panic!("persistent strings should have a complete model");
    };
    assert!(
        !finite_value_eq(
            model.value(left).unwrap(),
            model.value(right).unwrap(),
            &registry
        )
        .unwrap()
    );
}

#[test]
fn carrier_neutral_solver_matches_an_independent_finite_model_oracle() {
    let registry = CheckerRegistry::new();
    let universe = [
        Literal::typed("false", Datatype::Boolean),
        Literal::string_literal("x"),
        Literal::typed("00", Datatype::HexBinary),
    ];
    let pairs = [(0, 1), (0, 2), (1, 2)];
    let maximum_cases = [
        None,
        Some((DataRange::Datatype(Datatype::RdfsLiteral), 1)),
        Some((DataRange::Datatype(Datatype::Boolean), 0)),
        Some((DataRange::Datatype(Datatype::String), 0)),
        Some((DataRange::Datatype(Datatype::HexBinary), 0)),
    ];
    let mut checked = 0usize;

    for left_mask in 1u8..8 {
        for middle_mask in 1u8..8 {
            for right_mask in 1u8..8 {
                let masks = [left_mask, middle_mask, right_mask];
                let ranges = masks.map(|mask| {
                    DataRange::OneOf(
                        universe
                            .iter()
                            .enumerate()
                            .filter(|(index, _)| mask & (1 << index) != 0)
                            .map(|(_, value)| value.clone())
                            .collect(),
                    )
                });
                for relation_code in 0u8..27 {
                    let mut code = relation_code;
                    let mut equalities = Vec::new();
                    let mut disequalities = Vec::new();
                    for pair in pairs {
                        match code % 3 {
                            1 => equalities.push(pair),
                            2 => disequalities.push(pair),
                            _ => {}
                        }
                        code /= 3;
                    }
                    for maximum_case in &maximum_cases {
                        let maxima = maximum_case
                            .as_ref()
                            .map(|(range, bound)| QualifiedDataMaximum {
                                variables: vec![0, 1, 2],
                                range: range.clone(),
                                bound: *bound,
                            })
                            .into_iter()
                            .collect::<Vec<_>>();
                        let expected = (0usize..3).any(|left| {
                            (0usize..3).any(|middle| {
                                (0usize..3).any(|right| {
                                    let assignment = [left, middle, right];
                                    if assignment.iter().enumerate().any(|(variable, value)| {
                                        masks[variable] & (1 << value) == 0
                                    }) {
                                        return false;
                                    }
                                    if equalities
                                        .iter()
                                        .any(|&(a, b)| assignment[a] != assignment[b])
                                        || disequalities
                                            .iter()
                                            .any(|&(a, b)| assignment[a] == assignment[b])
                                    {
                                        return false;
                                    }
                                    let Some((qualifier, bound)) = maximum_case else {
                                        return true;
                                    };
                                    let distinct = assignment
                                        .iter()
                                        .copied()
                                        .filter(|&value| {
                                            qualifier.satisfies(&universe[value], &registry)
                                                == Ok(true)
                                        })
                                        .collect::<std::collections::BTreeSet<_>>();
                                    distinct.len() <= *bound as usize
                                })
                            })
                        });

                        match solve_data_constraints_with_maxima(
                            &ranges,
                            &equalities,
                            &disequalities,
                            &maxima,
                            &registry,
                            JointDataLimits::default(),
                        ) {
                            JointDataOutcome::Satisfiable(model) => {
                                assert!(expected, "solver produced a model for an impossible case");
                                let assignment = model
                                    .values
                                    .iter()
                                    .map(|actual| {
                                        universe
                                            .iter()
                                            .position(|expected| {
                                                finite_value_eq(actual, expected, &registry)
                                                    == Ok(true)
                                            })
                                            .expect(
                                                "oracle model value belongs to its finite input",
                                            )
                                    })
                                    .collect::<Vec<_>>();
                                assert!(assignment.iter().enumerate().all(|(variable, value)| {
                                    masks[variable] & (1 << value) != 0
                                }));
                                assert!(
                                    equalities
                                        .iter()
                                        .all(|&(a, b)| assignment[a] == assignment[b])
                                );
                                assert!(
                                    disequalities
                                        .iter()
                                        .all(|&(a, b)| assignment[a] != assignment[b])
                                );
                            }
                            JointDataOutcome::Unsatisfiable => assert!(
                                !expected,
                                "solver rejected a model witnessed by the independent oracle"
                            ),
                            JointDataOutcome::Unknown(reason) => {
                                panic!("finite certified oracle case became unknown: {reason:?}")
                            }
                        }
                        checked += 1;
                    }
                }
            }
        }
    }
    assert_eq!(checked, 46_305);
}
