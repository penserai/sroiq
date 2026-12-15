use sroiq_syntax::datatype::{DataRange, Datatype, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::justification::EntailmentQuery;
use sroiq_tableau::services::{SatisfiabilityResult, SubsumptionResult};
use sroiq_tableau::{Consistency, ReasonerError, ReasonerSession};

#[test]
fn a_disjunct_in_a_chosen_model_is_not_entailed() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("A");
    let b = o.interner_mut().intern_concept("B");
    let i = o.interner_mut().intern_individual("i");
    o.add_axiom(Axiom::ClassAssertion(
        Concept::or([Concept::Named(a), Concept::Named(b)]),
        i,
    ));
    let session = ReasonerSession::from_ontology(o).unwrap();
    for concept in [a, b, a, b] {
        assert!(!session.is_instance_of(i, &Concept::Named(concept)).unwrap());
    }
}

#[test]
fn unknown_is_not_a_negative_boolean_answer() {
    assert!(matches!(
        Consistency::Unknown.try_is_inconsistent(),
        Err(ReasonerError::IncompleteReasoning)
    ));
    assert!(matches!(
        SatisfiabilityResult::Unknown.try_is_satisfiable(),
        Err(ReasonerError::IncompleteReasoning)
    ));
    assert!(matches!(
        SubsumptionResult::Unknown.try_holds(),
        Err(ReasonerError::IncompleteReasoning)
    ));
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let i = o.interner_mut().intern_individual("i");
    let a = o.interner_mut().intern_concept("A");
    o.add_axiom(Axiom::DataPropertyAssertion(
        p,
        i,
        Literal::typed("7", Datatype::Integer),
    ));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataAllValuesFrom(
            p,
            DataRange::Datatype(Datatype::Custom("urn:unsupported".into())),
        ),
        i,
    ));
    let session = ReasonerSession::from_ontology(o.clone()).unwrap();
    assert_eq!(session.check_consistency(), Consistency::Unknown);
    assert!(matches!(
        session.is_instance_of(i, &Concept::Named(a)),
        Err(ReasonerError::IncompleteReasoning)
    ));
    assert!(matches!(
        EntailmentQuery::Inconsistency.evaluate(&o),
        Err(ReasonerError::IncompleteReasoning)
    ));
    assert!(matches!(
        sroiq_tableau::services::explain_inconsistency(&o),
        Err(ReasonerError::IncompleteReasoning)
    ));
    assert!(matches!(
        session.classify(),
        Err(ReasonerError::IncompleteReasoning)
    ));
    assert!(matches!(
        sroiq_tableau::services::classify(&o),
        Err(ReasonerError::IncompleteReasoning)
    ));
    assert!(matches!(
        sroiq_tableau::services::classify_with_profile_hint(&o),
        Err(ReasonerError::IncompleteReasoning)
    ));
    assert!(matches!(
        sroiq_tableau::services::realize(&o),
        Err(ReasonerError::IncompleteReasoning)
    ));
}
