use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::precondition::AboxDelta;
use sroiq_tableau::{Consistency, ReasonerSession};

#[test]
fn overlay_queries_and_clones_observe_their_own_snapshot() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("A");
    let b = o.interner_mut().intern_concept("B");
    let i = o.interner_mut().intern_individual("i");
    o.add_axiom(Axiom::SubClassOf(Concept::Named(a), Concept::Named(b)));
    let mut live = ReasonerSession::from_ontology(o).unwrap();
    assert!(!live.is_instance_of(i, &Concept::Named(b)).unwrap());
    let before = live.clone();
    let assertion = Axiom::ClassAssertion(Concept::Named(a), i);
    live.apply_abox_delta(&AboxDelta {
        adds: vec![assertion.clone()],
        removes: vec![],
    })
    .unwrap();
    assert!(live.is_instance_of(i, &Concept::Named(b)).unwrap());
    assert!(!before.is_instance_of(i, &Concept::Named(b)).unwrap());
    assert_eq!(
        live.realize().unwrap().assertions,
        live.incremental_baseline().unwrap().assertions
    );
    let after_add = live.clone();
    live.apply_abox_delta(&AboxDelta {
        adds: vec![],
        removes: vec![assertion],
    })
    .unwrap();
    assert!(!live.is_instance_of(i, &Concept::Named(b)).unwrap());
    assert!(after_add.is_instance_of(i, &Concept::Named(b)).unwrap());
    assert!(!before.is_instance_of(i, &Concept::Named(b)).unwrap());
}

#[test]
fn base_removals_are_visible_to_direct_queries() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("A");
    let i = o.interner_mut().intern_individual("i");
    let assertion = Axiom::ClassAssertion(Concept::Named(a), i);
    o.add_axiom(assertion.clone());
    let mut live = ReasonerSession::from_ontology(o).unwrap();
    assert!(live.is_instance_of(i, &Concept::Named(a)).unwrap());
    live.apply_abox_delta(&AboxDelta {
        adds: vec![],
        removes: vec![assertion.clone()],
    })
    .unwrap();
    assert!(!live.is_instance_of(i, &Concept::Named(a)).unwrap());
    live.apply_abox_delta(&AboxDelta {
        adds: vec![assertion],
        removes: vec![],
    })
    .unwrap();
    assert!(live.is_instance_of(i, &Concept::Named(a)).unwrap());
}

#[test]
fn failed_update_does_not_publish_an_overlay() {
    for full_tableau in [false, true] {
        let mut o = Ontology::new();
        let i = o.interner_mut().intern_individual("i");
        if full_tableau {
            add_disjunctive_schema(&mut o);
        }
        let mut live = ReasonerSession::from_ontology(o).unwrap();
        let old = live.compiled().clone();
        let result = live.apply_abox_delta(&AboxDelta {
            adds: vec![Axiom::ClassAssertion(
                Concept::AtMost(1, Role::Top, Box::new(Concept::Top)),
                i,
            )],
            removes: vec![],
        });
        assert!(result.is_err(), "number restrictions require simple roles");
        assert!(std::sync::Arc::ptr_eq(&old, live.compiled()));
        assert!(live.incremental_baseline().is_none());
        assert_eq!(live.check_consistency(), Consistency::Consistent);
    }
}

#[test]
fn cancelling_a_later_add_keeps_earlier_base_removals_on_the_full_tableau() {
    let mut o = Ontology::new();
    add_disjunctive_schema(&mut o);
    let a = o.interner_mut().intern_concept("A");
    let b = o.interner_mut().intern_concept("B");
    let i = o.interner_mut().intern_individual("i");
    let base_assertion = Axiom::ClassAssertion(Concept::Named(a), i);
    let overlay_assertion = Axiom::ClassAssertion(Concept::Named(b), i);
    o.add_axiom(base_assertion.clone());
    let mut live = ReasonerSession::from_ontology(o).unwrap();
    live.apply_abox_delta(&AboxDelta {
        adds: vec![overlay_assertion.clone()],
        removes: vec![base_assertion],
    })
    .unwrap();
    assert!(!live.is_instance_of(i, &Concept::Named(a)).unwrap());
    assert!(live.is_instance_of(i, &Concept::Named(b)).unwrap());
    live.apply_abox_delta(&AboxDelta {
        adds: vec![],
        removes: vec![overlay_assertion],
    })
    .unwrap();
    assert!(!live.is_instance_of(i, &Concept::Named(a)).unwrap());
    assert!(!live.is_instance_of(i, &Concept::Named(b)).unwrap());
    assert_eq!(
        live.realize().unwrap().assertions,
        live.incremental_baseline().unwrap().assertions
    );
}

fn add_disjunctive_schema(o: &mut Ontology) {
    let u = o.interner_mut().intern_concept("U");
    let v = o.interner_mut().intern_concept("V");
    let w = o.interner_mut().intern_concept("W");
    o.add_axiom(Axiom::SubClassOf(
        Concept::Named(u),
        Concept::or([Concept::Named(v), Concept::Named(w)]),
    ));
}
