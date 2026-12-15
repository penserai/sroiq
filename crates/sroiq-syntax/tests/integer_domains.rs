use bigdecimal::num_bigint::{BigInt, BigUint};
use sroiq_syntax::datatype::constraints::{FiniteDomainUnknown, solve_finite_range};
use sroiq_syntax::datatype::integer::{IntegerDomainUnknown, solve_integer_range};
use sroiq_syntax::datatype::{
    CheckerRegistry, DataRange, Datatype, DatatypeChecker, Facet, IntegerChecker, Literal,
};

const HUGE: &str = "100000000000000000000000000000000000000000000000000";

fn interval(lo: &str, hi: &str) -> DataRange {
    DataRange::Restriction {
        base: Datatype::Integer,
        facets: vec![
            (Facet::MinInclusive, Literal::int_literal(lo)),
            (Facet::MaxInclusive, Literal::int_literal(hi)),
        ],
    }
}

fn difference(left: DataRange, right: DataRange) -> DataRange {
    DataRange::Intersection(vec![left, DataRange::Complement(Box::new(right))])
}

#[test]
fn integer_lexicals_have_no_machine_word_ceiling() {
    let checker = IntegerChecker::new(Datatype::Integer);
    for value in [
        HUGE.to_string(),
        format!("-{HUGE}"),
        format!("+000{HUGE}"),
        format!("\t{HUGE}\n"),
    ] {
        assert!(checker.is_valid_lexical(&value), "{value}");
    }
    for value in [
        "1_000", "+-1", "--1", "+", "-", "1.0", "1e3", "\u{a0}1", "١",
    ] {
        assert!(!checker.is_valid_lexical(value), "{value}");
    }
    assert!(checker.value_eq(HUGE, &format!("+00{HUGE}")));
    assert_eq!(
        checker.canonical_lexical(&format!("+00{HUGE}")),
        Some(HUGE.into())
    );
    assert!(
        checker
            .matches_facets(HUGE, &[(Facet::TotalDigits, Literal::int_literal("51"))])
            .unwrap()
    );
    assert!(
        !checker
            .matches_facets(HUGE, &[(Facet::TotalDigits, Literal::int_literal("50"))])
            .unwrap()
    );
}

#[test]
fn derived_integer_bounds_and_large_aliases_remain_value_based() {
    let registry = CheckerRegistry::new();
    assert!(!IntegerChecker::new(Datatype::Long).is_valid_lexical(HUGE));
    assert!(!IntegerChecker::new(Datatype::PositiveInteger).is_valid_lexical(&format!("-{HUGE}")));
    assert!(IntegerChecker::new(Datatype::NegativeInteger).is_valid_lexical(&format!("-{HUGE}")));
    let expected = Literal::int_literal(HUGE);
    assert_eq!(
        registry.canonicalize_value(&Literal::typed(format!("{HUGE}.0"), Datatype::Decimal)),
        expected
    );
    assert_eq!(
        registry.canonicalize_value(&Literal::int_literal(format!("+0{HUGE}"))),
        expected
    );
    let invalid = Literal::typed(HUGE, Datatype::Long);
    assert_eq!(registry.canonicalize_value(&invalid), invalid);
    assert!(
        DataRange::Datatype(Datatype::Integer)
            .satisfies(
                &Literal::typed(format!("{HUGE}.0"), Datatype::Decimal),
                &registry,
            )
            .unwrap()
    );
}

#[test]
fn large_endpoints_and_exclusive_bounds_never_overflow() {
    let low = HUGE.parse::<BigInt>().unwrap();
    let high = &low + 2u8;
    let range = interval(&low.to_string(), &high.to_string());
    let domain = solve_integer_range(&range, &CheckerRegistry::new(), 1).unwrap();
    assert_eq!(domain.cardinality(), Some(BigUint::from(3u8)));
    assert_eq!(range.known_max_cardinality(), Some(3));
    assert_eq!(
        domain.enumerate(3).unwrap().last(),
        Some(&Literal::int_literal(high.to_string()))
    );
    let above = DataRange::Restriction {
        base: Datatype::Integer,
        facets: vec![(
            Facet::MinExclusive,
            Literal::int_literal(i128::MAX.to_string()),
        )],
    };
    let domain = solve_integer_range(&above, &CheckerRegistry::new(), 1).unwrap();
    assert_eq!(domain.cardinality(), None);
    assert_eq!(
        domain.pick_value(&[], &CheckerRegistry::new()).unwrap(),
        Some(Literal::int_literal(
            (BigInt::from(i128::MAX) + 1u8).to_string()
        ))
    );
    let full_word = solve_integer_range(
        &interval(&i128::MIN.to_string(), &i128::MAX.to_string()),
        &CheckerRegistry::new(),
        1,
    )
    .unwrap();
    assert_eq!(
        full_word.cardinality(),
        Some(BigUint::from(1u8) << 128usize)
    );
}

#[test]
fn disconnected_ranges_reduce_before_the_enumeration_budget() {
    let high = HUGE.parse::<BigInt>().unwrap();
    let range = difference(
        interval("0", HUGE),
        interval("1", &(&high - 1u8).to_string()),
    );
    let domain = solve_integer_range(&range, &CheckerRegistry::new(), 2).unwrap();
    assert_eq!(domain.intervals().len(), 2);
    assert_eq!(domain.cardinality(), Some(BigUint::from(2u8)));
    assert_eq!(
        solve_finite_range(&range, &CheckerRegistry::new(), 2)
            .unwrap()
            .values(),
        &[Literal::int_literal("0"), Literal::int_literal(HUGE)]
    );
    assert_eq!(
        solve_finite_range(&range, &CheckerRegistry::new(), 1),
        Err(FiniteDomainUnknown::ValueLimit)
    );
    let contiguous = DataRange::Union(vec![
        interval("0", "10"),
        interval("11", "20"),
        interval("2", "7"),
    ]);
    assert_eq!(
        solve_integer_range(&contiguous, &CheckerRegistry::new(), 1)
            .unwrap()
            .cardinality(),
        Some(BigUint::from(21u8))
    );
}

#[test]
fn noninteger_residue_is_never_discarded() {
    let registry = CheckerRegistry::new();
    let integer = DataRange::Datatype(Datatype::Integer);
    let outside = DataRange::Complement(Box::new(integer.clone()));
    assert_eq!(
        solve_integer_range(&outside, &registry, 10),
        Err(IntegerDomainUnknown::NonIntegerDomain)
    );
    assert_eq!(
        solve_integer_range(&DataRange::Datatype(Datatype::Decimal), &registry, 10),
        Err(IntegerDomainUnknown::NonIntegerDomain)
    );
    assert_eq!(
        solve_integer_range(
            &DataRange::Complement(Box::new(outside.clone())),
            &registry,
            10
        )
        .unwrap()
        .cardinality(),
        None
    );
    assert!(
        solve_integer_range(
            &DataRange::Intersection(vec![integer, outside]),
            &registry,
            10
        )
        .unwrap()
        .is_empty()
    );
    assert!(
        solve_integer_range(
            &DataRange::Complement(Box::new(DataRange::Datatype(Datatype::RdfsLiteral))),
            &registry,
            10
        )
        .unwrap()
        .is_empty()
    );
    assert_eq!(
        solve_integer_range(
            &DataRange::Union(vec![
                interval("0", "1"),
                DataRange::OneOf(vec![Literal::string_literal("s")])
            ]),
            &registry,
            10
        ),
        Err(IntegerDomainUnknown::NonIntegerDomain)
    );
}

#[test]
fn decimal_facets_project_to_the_integer_grid_exactly() {
    let registry = CheckerRegistry::new();
    for (lo, hi, expected) in [
        ("-1.1", "1.1", vec![-1, 0, 1]),
        ("1.0", "3.0", vec![2]),
        ("-0.1", "0.1", vec![0]),
    ] {
        let range = DataRange::Intersection(vec![
            DataRange::Datatype(Datatype::Integer),
            DataRange::Restriction {
                base: Datatype::Decimal,
                facets: vec![
                    (Facet::MinExclusive, Literal::typed(lo, Datatype::Decimal)),
                    (Facet::MaxExclusive, Literal::typed(hi, Datatype::Decimal)),
                ],
            },
        ]);
        let values = solve_integer_range(&range, &registry, 1)
            .unwrap()
            .enumerate(5)
            .unwrap();
        assert_eq!(
            values,
            expected
                .into_iter()
                .map(|value| Literal::int_literal(value.to_string()))
                .collect::<Vec<_>>()
        );
        for value in &values {
            assert!(range.satisfies(value, &registry).unwrap());
        }
    }
    // An integral decimal bound is a member of the integer value space.
    let integral = DataRange::Restriction {
        base: Datatype::Integer,
        facets: vec![
            (
                Facet::MinInclusive,
                Literal::typed("1.0", Datatype::Decimal),
            ),
            (Facet::MaxInclusive, Literal::int_literal("1")),
        ],
    };
    assert_eq!(
        solve_finite_range(&integral, &registry, 1)
            .unwrap()
            .values(),
        &[Literal::int_literal("1")]
    );
    assert!(
        integral
            .satisfies(&Literal::int_literal("1"), &registry)
            .unwrap()
    );
}

#[test]
fn unbounded_witnesses_skip_exclusions_by_value() {
    let registry = CheckerRegistry::new();
    let range = DataRange::Datatype(Datatype::Integer);
    let domain = solve_integer_range(&range, &registry, 1).unwrap();
    let mut excluded = vec![
        Literal::typed("0.0", Datatype::Decimal),
        Literal::typed("-01", Datatype::Int),
        Literal::string_literal("-2"),
    ];
    assert_eq!(
        domain.pick_value(&excluded, &registry).unwrap(),
        Some(Literal::int_literal("-2"))
    );
    excluded.push(Literal::int_literal("-2"));
    assert_eq!(
        domain.pick_value(&excluded, &registry).unwrap(),
        Some(Literal::int_literal("-3"))
    );
    let finite = solve_integer_range(&interval("-2", "0"), &registry, 1).unwrap();
    assert_eq!(finite.pick_value(&excluded, &registry).unwrap(), None);
    let unknown = Literal::typed("?", Datatype::Custom("urn:unknown".into()));
    assert!(matches!(
        domain.pick_value(&[unknown], &registry),
        Err(IntegerDomainUnknown::UnsupportedDatatype(_))
    ));
}

#[test]
fn unsupported_operations_and_limits_are_explicit() {
    let registry = CheckerRegistry::new();
    assert_eq!(
        solve_integer_range(&interval("0", "3"), &registry, 0),
        Err(IntegerDomainUnknown::IntervalLimit)
    );
    let holes = DataRange::OneOf(vec![Literal::int_literal("0"), Literal::int_literal("2")]);
    assert_eq!(
        solve_integer_range(&holes, &registry, 1),
        Err(IntegerDomainUnknown::IntervalLimit)
    );
    let mut deep = DataRange::Datatype(Datatype::Integer);
    for _ in 0..66 {
        deep = DataRange::Complement(Box::new(deep));
    }
    assert_eq!(
        solve_integer_range(&deep, &registry, 10),
        Err(IntegerDomainUnknown::DepthLimit)
    );
    let wide = DataRange::OneOf(vec![Literal::int_literal("0"); 5000]);
    assert_eq!(
        solve_integer_range(&wide, &registry, 10),
        Err(IntegerDomainUnknown::WorkLimit)
    );
    let unsupported = DataRange::Intersection(vec![
        DataRange::OneOf(vec![]),
        DataRange::Datatype(Datatype::Float),
    ]);
    assert_eq!(
        solve_integer_range(&unsupported, &registry, 10),
        Err(IntegerDomainUnknown::UnsupportedDatatype(Datatype::Float))
    );
    let invalid = Literal::typed("128", Datatype::Byte);
    assert_eq!(
        solve_integer_range(&DataRange::OneOf(vec![invalid.clone()]), &registry, 10),
        Err(IntegerDomainUnknown::InvalidLiteral(invalid))
    );
    let invalid_bound = DataRange::Restriction {
        base: Datatype::Integer,
        facets: vec![(Facet::MinInclusive, Literal::string_literal("1"))],
    };
    assert!(matches!(
        solve_integer_range(&invalid_bound, &registry, 10),
        Err(IntegerDomainUnknown::InvalidFacetBound(_, _))
    ));
    let unsupported_facet = DataRange::Restriction {
        base: Datatype::Integer,
        facets: vec![(Facet::TotalDigits, Literal::int_literal("3"))],
    };
    assert_eq!(
        solve_integer_range(&unsupported_facet, &registry, 10),
        Err(IntegerDomainUnknown::UnsupportedFacet(Facet::TotalDigits))
    );
}

#[test]
fn symbolic_range_algebra_agrees_with_independent_bit_sets() {
    // Expected sets use ordinary integer comparisons and bit operations.
    // Neither DataRange::satisfies nor any solver helper computes the oracle.
    const ALL: u16 = (1 << 9) - 1;
    let mut primitives = vec![
        (DataRange::Datatype(Datatype::Integer), ALL),
        (DataRange::Datatype(Datatype::Decimal), ALL),
        (DataRange::Datatype(Datatype::String), 0),
    ];
    for (lo, hi) in [(-4, -2), (-3, 2), (0, 0), (1, 4), (-4, 4), (4, -4)] {
        let mask = (-4..=4)
            .filter(|value| *value >= lo && *value <= hi)
            .fold(0u16, |mask, value| mask | (1 << (value + 4)));
        primitives.push((interval(&lo.to_string(), &hi.to_string()), mask));
    }
    for values in [vec![], vec![-4, 0, 4], vec![-3, -1, 1, 3]] {
        let mask = values
            .iter()
            .fold(0u16, |mask, value| mask | (1 << (value + 4)));
        primitives.push((
            DataRange::OneOf(
                values
                    .iter()
                    .map(|value| Literal::int_literal(value.to_string()))
                    .collect(),
            ),
            mask,
        ));
    }
    let registry = CheckerRegistry::new();
    let mut checked = 0;
    for (left, a) in &primitives {
        for (right, b) in &primitives {
            for (expression, expected) in [
                (
                    DataRange::Intersection(vec![left.clone(), right.clone()]),
                    a & b,
                ),
                (DataRange::Union(vec![left.clone(), right.clone()]), a | b),
                (difference(left.clone(), right.clone()), a & !b),
                (
                    DataRange::Complement(Box::new(DataRange::Union(vec![
                        left.clone(),
                        right.clone(),
                    ]))),
                    ALL & !(a | b),
                ),
            ] {
                for reversed in [false, true] {
                    let mut parts = vec![interval("-4", "4"), expression.clone()];
                    if reversed {
                        parts.reverse();
                    }
                    let range = DataRange::Intersection(parts);
                    let domain = solve_integer_range(&range, &registry, 10).unwrap();
                    let values = domain.enumerate(9).unwrap();
                    let actual = values.iter().fold(0u16, |mask, value| {
                        mask | (1 << (value.lexical.parse::<i32>().unwrap() + 4))
                    });
                    assert_eq!(actual, expected, "{range:?}");
                    assert_eq!(
                        domain.cardinality(),
                        Some(BigUint::from(expected.count_ones()))
                    );
                    for value in -6..=6 {
                        let expected_member =
                            (-4..=4).contains(&value) && expected & (1 << (value + 4)) != 0;
                        assert_eq!(
                            domain.contains(&BigInt::from(value)),
                            expected_member,
                            "{range:?}: {value}"
                        );
                    }
                    assert_eq!(domain.pick_value(&values, &registry).unwrap(), None);
                    checked += 1;
                }
            }
        }
    }
    assert_eq!(checked, 1152);
}
