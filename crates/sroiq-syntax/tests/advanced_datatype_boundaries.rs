use sroiq_syntax::datatype::{
    CheckerRegistry, DataRange, Datatype, Facet, Literal, cross_type_value_eq,
};

fn float_interval(upper_facet: Facet) -> DataRange {
    DataRange::Restriction {
        base: Datatype::Float,
        facets: vec![
            (Facet::MinExclusive, Literal::typed("0.0", Datatype::Float)),
            (
                upper_facet,
                Literal::typed("1.401298464324817e-45", Datatype::Float),
            ),
        ],
    }
}

#[test]
fn unsigned_integer_types_have_exact_bounds_and_shared_value_identity() {
    let registry = CheckerRegistry::new();
    let cases = [
        (Datatype::UnsignedLong, "18446744073709551615"),
        (Datatype::UnsignedInt, "4294967295"),
        (Datatype::UnsignedShort, "65535"),
        (Datatype::UnsignedByte, "255"),
    ];

    for (datatype, maximum) in cases {
        assert_eq!(Datatype::from_iri(datatype.iri()), datatype);
        let checker = registry.checker_for(&datatype).unwrap();
        assert!(checker.is_valid_lexical("0"));
        assert!(checker.is_valid_lexical(maximum));
        assert!(!checker.is_valid_lexical("-1"));
    }

    assert_eq!(
        cross_type_value_eq(
            &Literal::typed("0", Datatype::UnsignedInt),
            &Literal::int_literal("0"),
        ),
        Some(true)
    );
}

#[test]
fn adjacent_exclusive_float_bounds_certify_an_empty_binary32_interval() {
    assert_eq!(
        float_interval(Facet::MaxExclusive).known_max_cardinality(),
        Some(0)
    );
    assert_ne!(
        float_interval(Facet::MaxInclusive).known_max_cardinality(),
        Some(0)
    );
}
