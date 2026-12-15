use sroiq_syntax::datatype::constraints::{finite_value_eq, solve_finite_range};
use sroiq_syntax::datatype::{CheckerRegistry, DataRange, Datatype, Literal};

fn language(text: &str, tag: &str) -> Literal {
    Literal::typed(
        text,
        Datatype::from_iri("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"),
    )
    .with_lang(tag)
}

#[test]
fn enumeration_membership_respects_language_identity() {
    let registry = CheckerRegistry::new();
    let range = DataRange::OneOf(vec![language("hello", "en")]);
    assert!(
        !range
            .satisfies(&language("hello", "fr"), &registry)
            .unwrap()
    );
    assert!(
        range
            .satisfies(&language("hello", "EN"), &registry)
            .unwrap()
    );
    assert!(
        !range
            .satisfies(&language("Hello", "en"), &registry)
            .unwrap()
    );
    assert!(
        !range
            .satisfies(&Literal::string_literal("hello"), &registry)
            .unwrap()
    );
}

#[test]
fn finite_equality_and_canonical_identity_fold_tag_case_only() {
    let registry = CheckerRegistry::new();
    assert!(
        finite_value_eq(
            &language("hello", "EN-us"),
            &language("hello", "en-US"),
            &registry
        )
        .unwrap()
    );
    assert!(
        !finite_value_eq(
            &language("hello", "en"),
            &language("hello", "fr"),
            &registry
        )
        .unwrap()
    );
    assert!(
        !finite_value_eq(
            &language("hello", "en"),
            &Literal::string_literal("hello"),
            &registry
        )
        .unwrap()
    );
    let value = registry.canonicalize_value(&language("Hello", "EN-us"));
    assert_eq!(value.lang.as_deref(), Some("en-us"));
    assert_eq!(value.lexical, "Hello");
}

#[test]
fn datatype_membership_accepts_valid_tagged_values() {
    let registry = CheckerRegistry::new();
    let range = DataRange::Datatype(language("", "en").datatype);
    assert!(
        range
            .satisfies(&language("hello", "en"), &registry)
            .unwrap()
    );
    assert!(
        !range
            .satisfies(&Literal::string_literal("hello"), &registry)
            .unwrap()
    );
    assert!(
        !DataRange::Datatype(Datatype::String)
            .satisfies(&language("hello", "en"), &registry)
            .unwrap()
    );
    assert!(
        solve_finite_range(&range, &registry, 16).is_err(),
        "an unrestricted language domain is not finite"
    );
}

#[test]
fn malformed_tags_remain_unknown_and_plain_literal_aliases_are_certified() {
    let registry = CheckerRegistry::new();
    for value in [
        language("x", ""),
        language("x", "en--US"),
        language("\0", "en"),
        Literal::typed("\0@en", Datatype::PlainLiteral),
        Literal::typed("\0@", Datatype::PlainLiteral),
        Literal::typed("x", language("", "en").datatype),
        Literal::string_literal("x").with_lang("en"),
    ] {
        assert!(finite_value_eq(&value, &value, &registry).is_err());
        assert_eq!(registry.canonicalize_literal(&value), value);
        assert!(
            DataRange::OneOf(vec![language("x", "en")])
                .satisfies(&value, &registry)
                .is_err()
        );
    }
    let alias = Literal::typed("x@en", Datatype::PlainLiteral);
    assert!(
        DataRange::OneOf(vec![alias])
            .satisfies(&language("x", "en"), &registry)
            .unwrap()
    );
}

#[test]
fn finite_range_algebra_matches_independent_value_sets() {
    let registry = CheckerRegistry::new();
    let universe = [
        language("hello", "en"),
        language("hello", "fr"),
        language("world", "en"),
        Literal::string_literal("hello"),
    ];
    let enumeration = |mask: u32| {
        DataRange::OneOf(
            universe
                .iter()
                .enumerate()
                .filter(|(i, _)| mask & (1 << i) != 0)
                .map(|(_, value)| value.clone())
                .collect(),
        )
    };
    for left in 0u32..16 {
        for right in 0u32..16 {
            for (range, expected) in [
                (
                    DataRange::Intersection(vec![enumeration(left), enumeration(right)]),
                    left & right,
                ),
                (
                    DataRange::Union(vec![enumeration(left), enumeration(right)]),
                    left | right,
                ),
                (
                    DataRange::Intersection(vec![
                        enumeration(left),
                        DataRange::Complement(Box::new(enumeration(right))),
                    ]),
                    left & !right,
                ),
            ] {
                let solved = solve_finite_range(&range, &registry, 4).unwrap();
                let actual = solved.values().iter().fold(0u32, |mask, value| {
                    let index = universe
                        .iter()
                        .position(|candidate| candidate == value)
                        .expect("known independent value");
                    mask | (1 << index)
                });
                assert_eq!(
                    actual, expected,
                    "left={left}, right={right}, range={range:?}"
                );
            }
        }
    }
}

#[test]
fn aliases_share_the_finite_budget() {
    let registry = CheckerRegistry::new();
    for tag in ["EN-us", "x-private", "i-klingon"] {
        let literal = language("hello", tag);
        let range = DataRange::OneOf(vec![
            literal.clone(),
            language("hello", &tag.to_ascii_lowercase()),
        ]);
        let domain = solve_finite_range(&range, &registry, 1).unwrap();
        assert_eq!(domain.values().len(), 1);
        assert_eq!(domain.values()[0], literal.canonicalize(&registry));
    }
    let range = DataRange::OneOf(vec![language("hello", "en"), language("hello", "fr")]);
    assert!(solve_finite_range(&range, &registry, 1).is_err());
    let restricted = DataRange::Intersection(vec![
        range,
        DataRange::Restriction {
            base: language("", "en").datatype,
            facets: vec![(
                sroiq_syntax::datatype::Facet::Length,
                Literal::int_literal("5"),
            )],
        },
    ]);
    assert!(solve_finite_range(&restricted, &registry, 4).is_err());
}
