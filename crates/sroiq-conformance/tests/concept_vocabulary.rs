use sroiq_conformance::{
    canonical::CanonicalFacts, canonical_facts_from_ontology, expected_path, ofn_path,
};
use sroiq_syntax::{Axiom, Concept, IndividualName};
use sroiq_tableau::{ReasonerSession, precondition::AboxDelta};

#[test]
fn vocabulary_growth_and_retraction_preserve_reference_results() {
    for name in [
        "fixed-mixed-capacity",
        "language-finite-retry",
        "negative-role-branch-retry",
    ] {
        let ontology =
            sroiq_io::ofn::parse(&std::fs::read_to_string(ofn_path(name)).unwrap()).unwrap();
        let expected = CanonicalFacts::parse_file(&expected_path(name)).unwrap();
        assert!(ontology.interner().individual_count() > 0);
        let mut session = ReasonerSession::from_ontology(ontology).unwrap();
        let before = session.clone();
        let fresh = session.intern_concepts(&["urn:vocabulary:Fresh"])[0];
        let a = IndividualName::from_raw(0);
        let assertion = Axiom::ClassAssertion(Concept::Named(fresh), a);
        session
            .apply_abox_delta(&AboxDelta {
                adds: vec![assertion.clone()],
                removes: vec![],
            })
            .unwrap();
        assert!(session.is_instance_of(a, &Concept::Named(fresh)).unwrap());
        session
            .apply_abox_delta(&AboxDelta {
                adds: vec![],
                removes: vec![assertion],
            })
            .unwrap();
        assert!(!session.is_instance_of(a, &Concept::Named(fresh)).unwrap());
        assert_eq!(
            canonical_facts_from_ontology(&session.compiled().source_ontology).unwrap(),
            expected,
            "{name}"
        );
        assert_eq!(
            canonical_facts_from_ontology(&before.compiled().source_ontology).unwrap(),
            expected
        );
        assert!(
            before
                .compiled()
                .source_ontology
                .interner()
                .get_concept("urn:vocabulary:Fresh")
                .is_none()
        );
    }
}

#[test]
fn el_public_projection_preserves_reference_answers() {
    for name in ["alc-toy", "existentials-toy"] {
        let mut ontology =
            sroiq_io::ofn::parse(&std::fs::read_to_string(ofn_path(name)).unwrap()).unwrap();
        ontology
            .interner_mut()
            .intern_private_concept("__sroiq:concept:reserved:test");
        let fresh = ontology
            .interner_mut()
            .intern_concept("urn:vocabulary:Fresh");
        assert!(sroiq_tableau::el::classify_supported(&ontology));
        assert!(sroiq_tableau::el::realize_supported(&ontology));
        let h = sroiq_tableau::el::classify(&ontology).unwrap();
        assert!(h.concepts.contains(&fresh));
        assert!(h.concepts.iter().all(|&c| {
            !ontology
                .interner()
                .resolve_concept(c)
                .unwrap()
                .starts_with("__sroiq:concept:")
        }));
        assert_eq!(
            canonical_facts_from_ontology(&ontology).unwrap(),
            CanonicalFacts::parse_file(&expected_path(name)).unwrap(),
            "{name}"
        );
    }
}

#[test]
fn generated_looking_public_iris_survive_canonical_and_oracle_projection() {
    use sroiq_conformance::oracle::ReasonerVerdict;
    let ontology = sroiq_io::ofn::parse(
        "Ontology(SubClassOf(<urn:source:A> <__sroiq:concept:public>) \
         ClassAssertion(<urn:source:A> <__sroiq:individual:public>) \
         ClassAssertion(<__sroiq:concept:public> <urn:source:j>))",
    )
    .unwrap();
    let edge = (
        "urn:source:A".to_owned(),
        "__sroiq:concept:public".to_owned(),
    );
    let facts = canonical_facts_from_ontology(&ontology).unwrap();
    assert!(facts.subsumptions.contains(&edge));
    assert!(facts.realization.contains(&(
        "__sroiq:concept:public".to_owned(),
        "urn:source:j".to_owned()
    )));
    assert!(facts.realization.contains(&(
        "urn:source:A".to_owned(),
        "__sroiq:individual:public".to_owned()
    )));
    let session = ReasonerSession::from_ontology(ontology.clone()).unwrap();
    let hierarchy = session.classify().unwrap();
    let verdict = ReasonerVerdict::from_class_hierarchy("sroiq", &hierarchy, &ontology);
    assert!(verdict.subsumptions.contains(&edge));
}
