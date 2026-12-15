use sroiq_syntax::datatype::constraints::{FiniteDomainUnknown, solve_finite_range};
use sroiq_syntax::datatype::{CheckerRegistry, DataRange, Datatype, Facet, Literal};

fn enumeration(values: &[i32]) -> DataRange {
    DataRange::OneOf(
        values
            .iter()
            .map(|v| Literal::int_literal(v.to_string()))
            .collect(),
    )
}

#[test]
fn intersection_searches_every_value_and_is_order_independent() {
    for reverse in [false, true] {
        let mut parts = vec![enumeration(&[1, 2]), enumeration(&[3, 2])];
        if reverse {
            parts.reverse();
        }
        let domain =
            solve_finite_range(&DataRange::Intersection(parts), &CheckerRegistry::new(), 10)
                .unwrap();
        assert_eq!(domain.values(), &[Literal::int_literal("2")]);
    }
}

#[test]
fn aliases_and_boolean_combinations_count_values() {
    let range = DataRange::Intersection(vec![
        DataRange::Union(vec![
            enumeration(&[1, 2]),
            DataRange::OneOf(vec![
                Literal::typed("+01", Datatype::Int),
                Literal::typed("2.0", Datatype::Decimal),
            ]),
        ]),
        DataRange::Complement(Box::new(enumeration(&[1]))),
    ]);
    let domain = solve_finite_range(&range, &CheckerRegistry::new(), 2).unwrap();
    assert_eq!(domain.values(), &[Literal::int_literal("2")]);
    let empty = DataRange::Intersection(vec![enumeration(&[1, 2]), enumeration(&[3, 4])]);
    assert!(
        solve_finite_range(&empty, &CheckerRegistry::new(), 10)
            .unwrap()
            .values()
            .is_empty()
    );
}

#[test]
fn separate_integer_bounds_produce_an_exhaustive_interval() {
    let range = DataRange::Intersection(vec![
        DataRange::Restriction {
            base: Datatype::Integer,
            facets: vec![(Facet::MinExclusive, Literal::int_literal("99"))],
        },
        DataRange::Restriction {
            base: Datatype::Integer,
            facets: vec![(Facet::MaxInclusive, Literal::int_literal("101"))],
        },
    ]);
    let domain = solve_finite_range(&range, &CheckerRegistry::new(), 3).unwrap();
    assert_eq!(
        domain.values(),
        &[Literal::int_literal("100"), Literal::int_literal("101")]
    );
}

#[test]
fn limits_and_unsupported_semantics_never_return_a_partial_domain() {
    let registry = CheckerRegistry::new();
    assert_eq!(
        solve_finite_range(&enumeration(&[0, 1]), &registry, 1),
        Err(FiniteDomainUnknown::ValueLimit)
    );
    assert_eq!(
        solve_finite_range(&DataRange::Datatype(Datatype::Integer), &registry, 10),
        Err(FiniteDomainUnknown::Unbounded)
    );
    assert!(matches!(
        solve_finite_range(
            &DataRange::OneOf(vec![Literal::typed(
                "x",
                Datatype::Custom("urn:unknown".into())
            )]),
            &registry,
            10
        ),
        Err(FiniteDomainUnknown::UnsupportedDatatype(_))
    ));
    let pattern = DataRange::Restriction {
        base: Datatype::String,
        facets: vec![(Facet::Pattern, Literal::string_literal("a"))],
    };
    let finite_pattern = solve_finite_range(
        &DataRange::Intersection(vec![
            pattern,
            DataRange::OneOf(vec![Literal::string_literal("a")]),
        ]),
        &registry,
        10,
    )
    .unwrap();
    assert_eq!(finite_pattern.values(), &[Literal::string_literal("a")]);
}

#[test]
fn extreme_integer_widths_do_not_overflow_or_wrap() {
    let range = DataRange::Restriction {
        base: Datatype::Integer,
        facets: vec![
            (
                Facet::MinInclusive,
                Literal::int_literal(i128::MIN.to_string()),
            ),
            (
                Facet::MaxInclusive,
                Literal::int_literal(i128::MAX.to_string()),
            ),
        ],
    };
    assert_eq!(range.known_max_cardinality(), None);
    assert_eq!(
        solve_finite_range(&range, &CheckerRegistry::new(), 256),
        Err(FiniteDomainUnknown::ValueLimit)
    );
    let endpoint = DataRange::Restriction {
        base: Datatype::Integer,
        facets: vec![
            (
                Facet::MinInclusive,
                Literal::int_literal(i128::MAX.to_string()),
            ),
            (
                Facet::MaxInclusive,
                Literal::int_literal(i128::MAX.to_string()),
            ),
        ],
    };
    assert_eq!(
        solve_finite_range(&endpoint, &CheckerRegistry::new(), 1)
            .unwrap()
            .values()
            .len(),
        1
    );
}

#[test]
fn finite_range_algebra_agrees_with_independent_bit_sets() {
    // A separate set model, without DataRange::satisfies or solver helpers.
    for left in 0u32..8 {
        for right in 0u32..8 {
            let make =
                |mask| enumeration(&(0..3).filter(|i| mask & (1 << i) != 0).collect::<Vec<_>>());
            for (range, expected) in [
                (
                    DataRange::Intersection(vec![make(left), make(right)]),
                    left & right,
                ),
                (
                    DataRange::Union(vec![make(left), make(right)]),
                    left | right,
                ),
                (
                    DataRange::Intersection(vec![
                        make(left),
                        DataRange::Complement(Box::new(make(right))),
                    ]),
                    left & !right,
                ),
            ] {
                let domain = solve_finite_range(&range, &CheckerRegistry::new(), 3).unwrap();
                let actual = domain.values().iter().fold(0, |mask, value| {
                    mask | (1 << value.lexical.parse::<u32>().unwrap())
                });
                assert_eq!(actual, expected, "range: {range:?}");
            }
        }
    }
}

#[test]
fn boolean_and_string_values_stay_in_disjoint_families() {
    let range = DataRange::Union(vec![
        DataRange::Datatype(Datatype::Boolean),
        DataRange::OneOf(vec![
            Literal::typed("0", Datatype::Boolean),
            Literal::int_literal("0"),
            Literal::string_literal("0"),
        ]),
    ]);
    assert_eq!(
        solve_finite_range(&range, &CheckerRegistry::new(), 4)
            .unwrap()
            .values()
            .len(),
        4
    );
}

#[test]
fn numeric_value_keys_preserve_source_literals_and_reject_invalid_aliases() {
    let mut ontology = sroiq_syntax::Ontology::new();
    let interner = ontology.interner_mut();
    let original = Literal::typed("+01", Datatype::Int);
    let source = interner.intern_literal(original.clone());
    let value = interner.intern_data_value(&original);
    let alias = interner.intern_data_value(&Literal::typed("1.0", Datatype::Decimal));
    assert_eq!(value, alias);
    assert_eq!(interner.resolve_literal(source), Some(&original));
    assert_eq!(
        interner.resolve_literal(value),
        Some(&Literal::int_literal("1"))
    );
    let invalid = interner.intern_data_value(&Literal::typed("128", Datatype::Byte));
    let valid = interner.intern_data_value(&Literal::int_literal("128"));
    assert_ne!(invalid, valid);
    let zero = interner.intern_data_value(&Literal::typed("-0.0", Datatype::Decimal));
    assert_eq!(zero, interner.intern_data_value(&Literal::int_literal("0")));
}
