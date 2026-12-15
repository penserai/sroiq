use sroiq_syntax::datatype::{DataRange, Datatype, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::{AlchReasoner, Consistency};

fn rational(value: &str) -> Literal {
    Literal::typed(value, Datatype::OwlRational)
}
fn decimal(value: &str) -> Literal {
    Literal::typed(value, Datatype::Decimal)
}

#[test]
fn official_rational_alias_cardinality_counts_one_value() {
    // W3C New-Feature-Rational-002: decimal 0.5 and rational 1/2 are
    // the same value, so the universal permits at most one distinct dp value.
    for (minimum, expected) in [(1, Consistency::Consistent), (2, Consistency::Inconsistent)] {
        let mut ontology = Ontology::new();
        let a = ontology.interner_mut().intern_individual("a");
        let p = ontology.interner_mut().intern_data_property("dp");
        ontology.add_axiom(Axiom::ClassAssertion(
            Concept::DataAllValuesFrom(p, DataRange::OneOf(vec![decimal("0.5"), rational("1/2")])),
            a,
        ));
        ontology.add_axiom(Axiom::ClassAssertion(
            Concept::DataMinCardinality(minimum, p, DataRange::Datatype(Datatype::RdfsLiteral)),
            a,
        ));
        assert_eq!(
            AlchReasoner::new(ontology.clone())
                .unwrap()
                .check_consistency(),
            expected
        );
        if minimum == 2 {
            let proof = sroiq_tableau::explain_inconsistency(&ontology)
                .unwrap()
                .unwrap();
            assert_eq!(
                proof.used_axioms(),
                ontology.axioms().map(|(id, _)| id).collect()
            );
        }
    }
}

#[test]
fn rational_aliases_match_negative_assertions_and_shared_key_values() {
    for (left, right) in [
        (rational("2/4"), decimal("0.50")),
        (rational("2/6"), rational("1/3")),
    ] {
        let mut ontology = Ontology::new();
        let a = ontology.interner_mut().intern_individual("a");
        let p = ontology.interner_mut().intern_data_property("p");
        ontology.add_axiom(Axiom::DataPropertyAssertion(p, a, left.clone()));
        ontology.add_axiom(Axiom::NegativeDataPropertyAssertion(p, a, right.clone()));
        assert_eq!(
            AlchReasoner::new(ontology).unwrap().check_consistency(),
            Consistency::Inconsistent
        );

        let mut ontology = Ontology::new();
        let c = ontology.interner_mut().intern_concept("Keyed");
        let a = ontology.interner_mut().intern_individual("a");
        let b = ontology.interner_mut().intern_individual("b");
        let p = ontology.interner_mut().intern_data_property("p");
        ontology.add_axiom(Axiom::HasKey(Concept::Named(c), vec![], vec![p]));
        ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(c), a));
        ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(c), b));
        ontology.add_axiom(Axiom::DifferentIndividuals(vec![a, b]));
        ontology.add_axiom(Axiom::DataPropertyAssertion(p, a, left));
        ontology.add_axiom(Axiom::DataPropertyAssertion(p, b, right));
        assert_eq!(
            AlchReasoner::new(ontology).unwrap().check_consistency(),
            Consistency::Inconsistent
        );
    }
}

#[test]
fn nonterminating_rational_is_distinct_from_a_decimal_approximation() {
    let mut ontology = Ontology::new();
    let a = ontology.interner_mut().intern_individual("a");
    let p = ontology.interner_mut().intern_data_property("dp");
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::DataAllValuesFrom(
            p,
            DataRange::OneOf(vec![
                decimal("0.3333333333333333333333333333333333333333"),
                rational("1/3"),
            ]),
        ),
        a,
    ));
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::DataMinCardinality(2, p, DataRange::Datatype(Datatype::RdfsLiteral)),
        a,
    ));
    assert_eq!(
        AlchReasoner::new(ontology).unwrap().check_consistency(),
        Consistency::Consistent
    );
}

#[test]
fn rational_facets_generate_exact_nonterminating_witnesses() {
    let mut ontology = Ontology::new();
    let a = ontology.interner_mut().intern_individual("a");
    let p = ontology.interner_mut().intern_data_property("p");
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(
            p,
            DataRange::Restriction {
                base: Datatype::OwlRational,
                facets: vec![(sroiq_syntax::datatype::Facet::MinInclusive, rational("1/3"))],
            },
        ),
        a,
    ));
    assert_eq!(
        AlchReasoner::new(ontology).unwrap().check_consistency(),
        Consistency::Consistent
    );
}

#[test]
fn contradictory_rational_bounds_are_refuted_exactly() {
    let mut ontology = Ontology::new();
    let a = ontology.interner_mut().intern_individual("a");
    let p = ontology.interner_mut().intern_data_property("p");
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(
            p,
            DataRange::Restriction {
                base: Datatype::OwlRational,
                facets: vec![
                    (sroiq_syntax::datatype::Facet::MinExclusive, rational("1/3")),
                    (sroiq_syntax::datatype::Facet::MaxInclusive, rational("2/6")),
                ],
            },
        ),
        a,
    ));
    assert_eq!(
        AlchReasoner::new(ontology.clone())
            .unwrap()
            .check_consistency(),
        Consistency::Inconsistent
    );
    assert!(
        sroiq_tableau::explain_inconsistency(&ontology)
            .unwrap()
            .is_some()
    );
}

#[test]
fn dense_decimal_interval_supplies_many_distinct_values() {
    let mut ontology = Ontology::new();
    let a = ontology.interner_mut().intern_individual("a");
    let p = ontology.interner_mut().intern_data_property("p");
    let narrow = DataRange::Restriction {
        base: Datatype::Decimal,
        facets: vec![
            (sroiq_syntax::datatype::Facet::MinExclusive, decimal("0")),
            (
                sroiq_syntax::datatype::Facet::MaxExclusive,
                decimal("0.0000000001"),
            ),
        ],
    };
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::DataMinCardinality(12, p, narrow),
        a,
    ));
    assert_eq!(
        AlchReasoner::new(ontology).unwrap().check_consistency(),
        Consistency::Consistent
    );
}
