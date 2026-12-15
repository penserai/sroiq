//! CI regression test verifying exact incremental ABox insertion & retraction
//! equivalence across LUBM-1 and UOBM-DL-1 (dynamic churn check).

use sroiq_syntax::{Axiom, Concept};
use sroiq_tableau::ReasonerSession;
use sroiq_tableau::precondition::AboxDelta;
use std::collections::BTreeSet;
use std::path::PathBuf;

fn corpus_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("corpus")
        .join("lubm-uobm")
}

#[test]
fn incremental_abox_add_and_retract_matches_baseline_on_lubm_and_uobm() {
    for file in ["lubm_1.ofn", "uobm_dl_1.ofn"] {
        let text = std::fs::read_to_string(corpus_dir().join(file)).expect("read ontology");
        let ont = sroiq_io::ofn::parse(&text).expect("parse ontology");

        // Pick a real subclass from the ontology to exercise hierarchy propagation.
        let sample_class = ont
            .axioms()
            .find_map(|(_, ax)| match ax {
                Axiom::ClassAssertion(Concept::Named(c), _) => Some(*c),
                _ => None,
            })
            .expect("at least one named ClassAssertion");

        let mut session = ReasonerSession::from_ontology(ont).expect("compile");
        let _ = session.classify().expect("classify");
        let baseline: BTreeSet<_> = session
            .realize()
            .expect("baseline realize")
            .assertions
            .into_iter()
            .collect();

        let churn_inds = session.intern_individuals(&[
            "http://churn.example.org/ind_a",
            "http://churn.example.org/ind_b",
            "http://churn.example.org/ind_c",
        ]);
        let adds: Vec<Axiom> = churn_inds
            .iter()
            .map(|&ind| Axiom::ClassAssertion(Concept::Named(sample_class), ind))
            .collect();

        let add_res = session
            .apply_abox_delta(&AboxDelta {
                adds: adds.clone(),
                removes: vec![],
            })
            .expect("apply add delta");
        assert!(
            add_res.added.len() >= churn_inds.len(),
            "{file}: expected at least {} inferred additions, got {}",
            churn_inds.len(),
            add_res.added.len()
        );

        let rm_res = session
            .apply_abox_delta(&AboxDelta {
                adds: vec![],
                removes: adds,
            })
            .expect("apply remove delta");
        assert!(
            rm_res.removed.len() >= churn_inds.len(),
            "{file}: expected at least {} retracted assertions, got {}",
            churn_inds.len(),
            rm_res.removed.len()
        );

        let restored: BTreeSet<_> = session
            .realize()
            .expect("restored realize")
            .assertions
            .into_iter()
            .filter(|(_, ind)| !churn_inds.contains(ind))
            .collect();
        assert_eq!(
            baseline, restored,
            "{file}: incremental add+remove churn must restore exact baseline realization"
        );
    }
}
