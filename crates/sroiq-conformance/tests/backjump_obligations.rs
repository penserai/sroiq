use sroiq_conformance::{
    canonical::CanonicalFacts, canonical_facts_from_ontology, expected_path, ofn_path,
};
use sroiq_syntax::{Axiom, Concept};
use sroiq_tableau::{Consistency, ReasonerSession, precondition::AboxDelta};

#[test]
fn independent_obligations_match_reference_and_survive_update_replay() {
    let ontology =
        sroiq_io::ofn::parse(&std::fs::read_to_string(ofn_path("backjump-obligations")).unwrap())
            .unwrap();
    let expected = CanonicalFacts::parse_file(&expected_path("backjump-obligations")).unwrap();
    assert_eq!(canonical_facts_from_ontology(&ontology).unwrap(), expected);
    let b = ontology.interner().get_concept("urn:backjump:B").unwrap();
    let middle = ontology
        .interner()
        .get_individual("urn:backjump:middle")
        .unwrap();
    let denial = Axiom::ClassAssertion(Concept::not(Concept::Named(b)), middle);
    let mut session = ReasonerSession::from_ontology(ontology).unwrap();
    let previous = session.clone();
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![],
            removes: vec![denial.clone()],
        })
        .unwrap();
    assert_eq!(session.check_consistency(), Consistency::Consistent);
    assert!(session.is_instance_of(middle, &Concept::Named(b)).unwrap());
    assert_eq!(previous.check_consistency(), Consistency::Inconsistent);
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![denial],
            removes: vec![],
        })
        .unwrap();
    assert_eq!(
        canonical_facts_from_ontology(&session.compiled().source_ontology).unwrap(),
        expected
    );
}
