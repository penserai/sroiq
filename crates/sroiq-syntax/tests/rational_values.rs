use sroiq_syntax::datatype::constraints::{finite_value_eq, solve_finite_range};
use sroiq_syntax::datatype::{CheckerRegistry, DataRange, Datatype, Literal, cross_type_value_eq};

fn rational(value: &str) -> Literal {
    Literal::typed(value, Datatype::OwlRational)
}
fn decimal(value: &str) -> Literal {
    Literal::typed(value, Datatype::Decimal)
}

#[test]
fn rational_equality_is_exact_across_decimal_and_integer_tags() {
    let registry = CheckerRegistry::new();
    for (fraction, value) in [
        ("1/2", decimal("0.5")),
        ("-2/4", decimal("-0.500")),
        ("6/3", Literal::int_literal("2")),
        ("0/999", decimal("-0.0")),
        ("2/6", rational("1/3")),
    ] {
        let fraction = rational(fraction);
        assert_eq!(cross_type_value_eq(&fraction, &value), Some(true));
        assert_eq!(cross_type_value_eq(&value, &fraction), Some(true));
        assert_eq!(finite_value_eq(&fraction, &value, &registry), Ok(true));
        assert_eq!(
            registry.canonicalize_value(&fraction),
            registry.canonicalize_value(&value)
        );
    }
    assert_eq!(
        finite_value_eq(
            &rational("1/3"),
            &decimal("0.3333333333333333333333333333333333333333"),
            &registry
        ),
        Ok(false)
    );
    assert!(finite_value_eq(&rational("1/0"), &decimal("0"), &registry).is_err());
}

#[test]
fn real_aliases_share_exact_rational_value_identity() {
    let real = Literal::typed("0.5", Datatype::OwlReal);
    let rational = Literal::typed("1/2", Datatype::OwlRational);
    let decimal = Literal::typed("0.50", Datatype::Decimal);
    assert_eq!(cross_type_value_eq(&real, &rational), Some(true));
    assert_eq!(cross_type_value_eq(&real, &decimal), Some(true));
    assert_eq!(
        cross_type_value_eq(&real, &Literal::typed("1/3", Datatype::OwlRational),),
        Some(false)
    );
}

#[test]
fn long_terminating_rational_identity_never_rounds_to_default_precision() {
    let registry = CheckerRegistry::new();
    let denominator = format!("1{}", "0".repeat(130));
    let numerator = format!("1{}1", "0".repeat(129));
    let fraction = rational(&format!("{numerator}/{denominator}"));
    let value = decimal(&format!("1.{}1", "0".repeat(129)));
    assert_eq!(finite_value_eq(&fraction, &value, &registry), Ok(true));
    assert_ne!(
        finite_value_eq(&fraction, &decimal("1"), &registry),
        Ok(true)
    );
    assert_eq!(
        registry.canonicalize_value(&fraction),
        registry.canonicalize_value(&value)
    );
}

#[test]
fn finite_rational_enumerations_count_values_and_preserve_nonterminating_members() {
    let registry = CheckerRegistry::new();
    let range = DataRange::OneOf(vec![
        rational("1/2"),
        decimal("0.50"),
        rational("2/4"),
        rational("1/3"),
        rational("2/6"),
    ]);
    assert_eq!(
        solve_finite_range(&range, &registry, 8)
            .unwrap()
            .values()
            .len(),
        2
    );
    let half = DataRange::Intersection(vec![
        range,
        DataRange::Complement(Box::new(DataRange::OneOf(vec![rational("4/12")]))),
    ]);
    let values = solve_finite_range(&half, &registry, 8).unwrap();
    assert_eq!(values.values().len(), 1);
    assert_eq!(
        finite_value_eq(&values.values()[0], &decimal("0.5"), &registry),
        Ok(true)
    );
}

#[test]
fn rational_membership_respects_decimal_and_integer_value_spaces() {
    let registry = CheckerRegistry::new();
    for (literal, datatype, expected) in [
        (rational("1/8"), Datatype::Decimal, true),
        (rational("1/3"), Datatype::Decimal, false),
        (rational("-6/3"), Datatype::Integer, true),
        (rational("1/2"), Datatype::Integer, false),
        (rational("256/1"), Datatype::Byte, false),
        (decimal("0.5"), Datatype::OwlRational, true),
    ] {
        assert_eq!(
            DataRange::Datatype(datatype).satisfies(&literal, &registry),
            Ok(expected)
        );
    }
}

#[test]
fn restricted_rational_membership_reexpresses_decimal_values_exactly() {
    use sroiq_syntax::datatype::Facet;

    let registry = CheckerRegistry::new();
    let range = DataRange::Restriction {
        base: Datatype::OwlRational,
        facets: vec![
            (Facet::MinExclusive, rational("1/3")),
            (Facet::MaxInclusive, rational("1/2")),
        ],
    };
    assert_eq!(range.satisfies(&decimal("0.5"), &registry), Ok(true));
    assert_eq!(range.satisfies(&decimal("0.25"), &registry), Ok(false));

    let real = DataRange::Restriction {
        base: Datatype::OwlReal,
        facets: vec![
            (Facet::MinInclusive, rational("1/3")),
            (Facet::MaxInclusive, rational("1/3")),
        ],
    };
    assert_eq!(real.satisfies(&rational("1/3"), &registry), Ok(true));
}
