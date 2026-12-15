use sroiq_syntax::datatype::checker::CheckerRegistry;
use sroiq_syntax::datatype::joint::{JointDataLimits, JointDataOutcome, solve_data_constraints};
use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::{AlchReasoner, Consistency};

fn tagged(value: &str, tag: &str) -> Literal {
    Literal::typed(
        value,
        Datatype::from_iri("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"),
    )
    .with_lang(tag)
}

fn lang_range(range: &str) -> DataRange {
    DataRange::restriction(
        Datatype::PlainLiteral,
        [(Facet::LangRange, Literal::string_literal(range))],
    )
}

fn existential(range: DataRange) -> Consistency {
    let mut ontology = Ontology::new();
    let property = ontology.interner_mut().intern_data_property("p");
    let individual = ontology.interner_mut().intern_individual("a");
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(property, range),
        individual,
    ));
    AlchReasoner::new(ontology).unwrap().check_consistency()
}

#[test]
fn language_range_boolean_algebra_has_exact_witnesses_and_emptiness() {
    let en = lang_range("en");
    let en_us = lang_range("en-US");
    let fr = lang_range("fr");
    let all_tagged = lang_range("*");
    let language = DataRange::Datatype(Datatype::from_iri(
        "http://www.w3.org/1999/02/22-rdf-syntax-ns#langString",
    ));

    for range in [
        en.clone(),
        DataRange::Intersection(vec![
            en.clone(),
            DataRange::Complement(Box::new(en_us.clone())),
        ]),
        DataRange::Intersection(vec![
            DataRange::Datatype(Datatype::PlainLiteral),
            DataRange::Complement(Box::new(all_tagged.clone())),
        ]),
        DataRange::Union(vec![en.clone(), fr.clone()]),
    ] {
        assert_eq!(existential(range), Consistency::Consistent);
    }

    for range in [
        DataRange::Intersection(vec![en.clone(), fr]),
        DataRange::Intersection(vec![en_us, DataRange::Complement(Box::new(en))]),
        DataRange::Intersection(vec![language, DataRange::Complement(Box::new(all_tagged))]),
    ] {
        assert_eq!(existential(range), Consistency::Inconsistent);
    }
}

#[test]
fn one_lexical_form_supplies_many_language_tag_values_after_exclusions() {
    let range = DataRange::restriction(
        Datatype::PlainLiteral,
        [
            (Facet::Pattern, Literal::string_literal("a")),
            (Facet::LangRange, Literal::string_literal("en")),
        ],
    );
    let mut ontology = Ontology::new();
    let property = ontology.interner_mut().intern_data_property("p");
    let individual = ontology.interner_mut().intern_individual("a");
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::DataMinCardinality(3, property, range.clone()),
        individual,
    ));
    for tag in ["en", "en-us"] {
        ontology.add_axiom(Axiom::NegativeDataPropertyAssertion(
            property,
            individual,
            tagged("a", tag),
        ));
    }
    let available = DataRange::Intersection(vec![
        range,
        DataRange::Complement(Box::new(DataRange::OneOf(vec![tagged("a", "en")]))),
        DataRange::Complement(Box::new(DataRange::OneOf(vec![tagged("a", "en-us")]))),
    ]);
    assert!(matches!(
        solve_data_constraints(
            &[available.clone(), available.clone(), available],
            &[],
            &[(0, 1), (0, 2), (1, 2)],
            &CheckerRegistry::new(),
            JointDataLimits::default(),
        ),
        JointDataOutcome::Satisfiable(_)
    ));
    let mut reasoner = AlchReasoner::new(ontology).unwrap();
    let result = reasoner.check_consistency();
    assert_eq!(
        result,
        Consistency::Consistent,
        "search profile: {:#?}",
        reasoner.search_profile()
    );
}

#[test]
fn plain_literal_spellings_share_identity_with_rdf11_literals() {
    for (left, right) in [
        (
            Literal::typed("hello@", Datatype::PlainLiteral),
            Literal::string_literal("hello"),
        ),
        (
            Literal::typed("hello@EN", Datatype::PlainLiteral),
            tagged("hello", "en"),
        ),
    ] {
        let mut ontology = Ontology::new();
        let first = ontology.interner_mut().intern_data_property("p");
        let second = ontology.interner_mut().intern_data_property("q");
        let individual = ontology.interner_mut().intern_individual("a");
        ontology.add_axiom(Axiom::DisjointDataProperties(vec![first, second]));
        ontology.add_axiom(Axiom::DataPropertyAssertion(first, individual, left));
        ontology.add_axiom(Axiom::DataPropertyAssertion(second, individual, right));
        assert_eq!(
            AlchReasoner::new(ontology).unwrap().check_consistency(),
            Consistency::Inconsistent
        );
    }
}

#[test]
fn extended_filtering_skips_scripts_but_cannot_cross_singletons() {
    for (tag, expected) in [
        ("de-Latn-DE", Consistency::Consistent),
        ("de-Deva-DE", Consistency::Consistent),
        ("de-x-DE", Consistency::Inconsistent),
        ("de-a-DE", Consistency::Inconsistent),
    ] {
        assert_eq!(
            existential(DataRange::Intersection(vec![
                lang_range("de-DE"),
                DataRange::OneOf(vec![tagged("a", tag)]),
            ])),
            expected,
            "tag={tag}",
        );
    }
    // The witness must be generated from the product domain: there is no
    // enumerated literal to conceal a disagreement in the tag automaton.
    assert_eq!(
        existential(DataRange::Intersection(vec![
            lang_range("de-DE"),
            lang_range("de-Latn"),
        ])),
        Consistency::Consistent,
    );
    assert_eq!(
        existential(DataRange::Intersection(vec![
            lang_range("de-Latn-DE"),
            DataRange::Complement(Box::new(lang_range("de-DE"))),
        ])),
        Consistency::Inconsistent,
    );
}
