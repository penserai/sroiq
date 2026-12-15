use sroiq_conformance::{
    canonical::CanonicalFacts, canonical_facts_from_ontology, expected_path, ofn_path,
};
use sroiq_syntax::{Axiom, Ontology};
use sroiq_tableau::ReasonerSession;
use sroiq_tableau::precondition::AboxDelta;

#[test]
fn delta_replay_matches_independent_reference_snapshots() {
    for name in [
        "data-delta-domain",
        "language-case-negative",
        "language-distinct-negative",
        "fixed-mixed-capacity",
        "fixed-mixed-capacity-clash",
        "fixed-mixed-disjoint",
    ] {
        let source = std::fs::read_to_string(ofn_path(name)).unwrap();
        let ontology = sroiq_io::ofn::parse(&source).unwrap();
        let expected = CanonicalFacts::parse_file(&expected_path(name)).unwrap();
        let mut base = Ontology::with_interner(ontology.interner().clone());
        let mut edits = Vec::new();
        for (_, axiom) in ontology.axioms() {
            if matches!(
                axiom,
                Axiom::DataPropertyAssertion(..) | Axiom::NegativeDataPropertyAssertion(..)
            ) {
                edits.push(axiom.clone());
            } else {
                base.add_axiom(axiom.clone());
            }
        }
        let original = canonical_facts_from_ontology(&base).unwrap();
        for batched in [false, true] {
            let mut session = ReasonerSession::from_ontology(base.clone()).unwrap();
            let before = session.clone();
            if batched {
                session
                    .apply_abox_delta(&AboxDelta {
                        adds: edits.clone(),
                        removes: vec![],
                    })
                    .unwrap();
            } else {
                for axiom in &edits {
                    session
                        .apply_abox_delta(&AboxDelta {
                            adds: vec![axiom.clone()],
                            removes: vec![],
                        })
                        .unwrap();
                }
            }
            assert_eq!(
                canonical_facts_from_ontology(&session.compiled().source_ontology).unwrap(),
                expected,
                "{name} batched={batched}"
            );
            let fresh = ReasonerSession::from_ontology(ontology.clone()).unwrap();
            assert_eq!(session.check_consistency(), fresh.check_consistency());
            assert_eq!(
                session.realize().unwrap().assertions,
                fresh.realize().unwrap().assertions
            );
            assert_eq!(
                canonical_facts_from_ontology(&before.compiled().source_ontology).unwrap(),
                original
            );
            session
                .apply_abox_delta(&AboxDelta {
                    adds: vec![],
                    removes: edits.clone(),
                })
                .unwrap();
            assert_eq!(
                canonical_facts_from_ontology(&session.compiled().source_ontology).unwrap(),
                original,
                "retraction {name}"
            );
        }
    }
}
