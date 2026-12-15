use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::{AlchReasoner, Consistency, ReasonerError, ReasonerSession};

#[test]
fn existential_respects_all_constraints_before_selecting_a_value() {
    for reverse in [false, true] {
        let mut o = Ontology::new();
        let p = o.interner_mut().intern_data_property("p");
        let a = o.interner_mut().intern_individual("a");
        let mut constraints = vec![
            Concept::DataSomeValuesFrom(p, DataRange::Datatype(Datatype::Integer)),
            Concept::DataAllValuesFrom(
                p,
                DataRange::Restriction {
                    base: Datatype::Integer,
                    facets: vec![(Facet::MinInclusive, Literal::int_literal("5"))],
                },
            ),
        ];
        if reverse {
            constraints.reverse();
        }
        for c in constraints {
            o.add_axiom(Axiom::ClassAssertion(c, a));
        }
        assert_eq!(
            AlchReasoner::new(o).unwrap().check_consistency(),
            Consistency::Consistent
        );
    }
}

#[test]
fn complementary_joint_range_has_no_witness() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let a = o.interner_mut().intern_individual("a");
    let integer = DataRange::Datatype(Datatype::Integer);
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(p, DataRange::Complement(Box::new(integer.clone()))),
        a,
    ));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataAllValuesFrom(p, integer),
        a,
    ));
    assert_eq!(
        AlchReasoner::new(o).unwrap().check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn missing_checker_does_not_satisfy_an_existential() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let a = o.interner_mut().intern_individual("a");
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(
            p,
            DataRange::Datatype(Datatype::Custom("urn:unknown".into())),
        ),
        a,
    ));
    assert_eq!(
        AlchReasoner::new(o).unwrap().check_consistency(),
        Consistency::Unknown
    );
}

#[test]
fn a_chosen_value_is_not_an_entailed_value() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let a = o.interner_mut().intern_individual("a");
    let zero = o.interner_mut().intern_concept("HasZero");
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::Named(zero),
        Concept::DataHasValue(p, Literal::int_literal("0")),
    ]));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(p, DataRange::Datatype(Datatype::Integer)),
        a,
    ));
    let session = ReasonerSession::from_ontology(o).unwrap();
    // The current witness search may prove non-entailment or report its
    // incomplete search. It must never infer HasZero from an arbitrary 0.
    assert!(matches!(
        session.is_instance_of(a, &Concept::Named(zero)),
        Ok(false) | Err(ReasonerError::IncompleteReasoning)
    ));
}
