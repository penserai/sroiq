//! OWL's object domain is nonempty even when no individual is named.

use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::{AlchReasoner, Consistency, ForallMode, ReasonerSession};

#[test]
fn an_empty_abox_cannot_satisfy_top_below_bottom() {
    let mut ontology = Ontology::new();
    ontology.add_axiom(Axiom::SubClassOf(Concept::Top, Concept::Bottom));
    assert_eq!(ontology.interner().individual_count(), 0);
    assert_eq!(
        AlchReasoner::new(ontology).unwrap().check_consistency(),
        Consistency::Inconsistent,
    );
}

#[test]
fn a_satisfiable_global_gci_gets_an_anonymous_root() {
    let mut ontology = Ontology::new();
    let class = ontology
        .interner_mut()
        .intern_concept("http://example.com/A");
    ontology.add_axiom(Axiom::SubClassOf(Concept::Top, Concept::Named(class)));
    let mut reasoner = AlchReasoner::new(ontology.clone()).unwrap();
    assert_eq!(reasoner.check_consistency(), Consistency::Consistent);
    assert!(reasoner.tableau.abox.node_count() > 0);
    assert_eq!(reasoner.tableau.interner.individual_count(), 0);
    assert!(
        reasoner
            .tableau
            .abox
            .nodes()
            .all(|(_, node)| !node.is_nominal())
    );
    assert!(
        ReasonerSession::from_ontology(ontology)
            .unwrap()
            .realize()
            .unwrap()
            .assertions
            .is_empty(),
        "the domain witness must never become a named realization result",
    );
}

#[test]
fn global_existential_constraints_apply_without_named_individuals() {
    for mode in [
        ForallMode::FullBfs,
        ForallMode::Incremental,
        ForallMode::CrossCheck,
    ] {
        let mut ontology = Ontology::new();
        let class = ontology
            .interner_mut()
            .intern_concept("http://example.com/A");
        let role = Role::Atomic(ontology.interner_mut().intern_role("http://example.com/r"));
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::Top,
            Concept::exists(role, Concept::Named(class)),
        ));
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::Top,
            Concept::not(Concept::Named(class)),
        ));
        assert_eq!(ontology.interner().individual_count(), 0);
        assert_eq!(
            AlchReasoner::new(ontology)
                .unwrap()
                .with_forall_mode(mode)
                .check_consistency(),
            Consistency::Inconsistent,
            "{mode:?}",
        );
    }
}
