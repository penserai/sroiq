use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::precondition::AboxDelta;
use sroiq_tableau::{Consistency, ReasonerSession};

#[test]
fn fresh_concepts_do_not_collide_with_normalization_symbols() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_individual("a");
    let c = o.interner_mut().intern_concept("C");
    let r = Role::Atomic(o.interner_mut().intern_role("r"));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::exists(r, Concept::Named(c)),
        a,
    ));
    let mut session = ReasonerSession::from_ontology(o).unwrap();
    assert!(
        session.compiled().clausifier_state.interner.concept_count()
            > session
                .compiled()
                .source_ontology
                .interner()
                .concept_count()
    );
    let fresh = session.intern_concepts(&["Fresh"])[0];
    assert!(sroiq_tableau::el::classify_supported(
        &session.compiled().source_ontology
    ));
    assert!(sroiq_tableau::el::realize_supported(
        &session.compiled().source_ontology
    ));
    assert_eq!(
        session
            .compiled()
            .source_ontology
            .interner()
            .get_concept("Fresh"),
        Some(fresh)
    );
    assert!(!session.is_instance_of(a, &Concept::Named(fresh)).unwrap());
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::Named(fresh), a)],
            removes: vec![],
        })
        .unwrap();
    assert!(session.is_instance_of(a, &Concept::Named(fresh)).unwrap());
    assert_eq!(session.check_consistency(), Consistency::Consistent);
    assert_eq!(session.classify().unwrap().concepts, vec![c, fresh]);
}

#[test]
fn concept_ids_survive_divergent_snapshots_and_rebuilds() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_individual("a");
    let b = o.interner_mut().intern_individual("b");
    let c = o.interner_mut().intern_concept("C");
    let r = Role::Atomic(o.interner_mut().intern_role("r"));
    let original = Axiom::ClassAssertion(Concept::exists(r, Concept::Named(c)), a);
    o.add_axiom(original.clone());
    let mut session = ReasonerSession::from_ontology(o).unwrap();
    let overlay = Axiom::ClassAssertion(
        Concept::exists(r.invert(), Concept::not(Concept::Named(c))),
        b,
    );
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![overlay.clone()],
            removes: vec![],
        })
        .unwrap();
    let before = session.clone();
    let names = session.intern_concepts(&["Fresh", "C", "Fresh"]);
    let fresh = names[0];
    assert_eq!(names, [fresh, c, fresh]);
    assert!(
        before
            .compiled()
            .source_ontology
            .interner()
            .get_concept("Fresh")
            .is_none()
    );
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::Named(fresh), a)],
            removes: vec![original],
        })
        .unwrap();
    // Full recompilation allocates new internal symbols above reserved IDs.
    let later = session.intern_concepts(&["Later", "Fresh"]);
    assert_eq!(later[1], fresh);
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::Named(later[0]), b)],
            removes: vec![overlay],
        })
        .unwrap();
    assert!(session.is_instance_of(a, &Concept::Named(fresh)).unwrap());
    assert!(
        session
            .is_instance_of(b, &Concept::Named(later[0]))
            .unwrap()
    );
    assert_eq!(
        session.classify().unwrap().concepts,
        vec![c, fresh, later[0]]
    );
    let source = session.compiled().source_ontology.clone();
    let rebuilt = ReasonerSession::from_ontology((*source).clone()).unwrap();
    assert_eq!(
        session.realize().unwrap().assertions,
        rebuilt.realize().unwrap().assertions
    );
    for (iri, id) in [("C", c), ("Fresh", fresh), ("Later", later[0])] {
        assert_eq!(source.interner().get_concept(iri), Some(id));
        assert_eq!(
            session
                .compiled()
                .clausifier_state
                .interner
                .get_concept(iri),
            Some(id)
        );
    }
}

#[test]
fn growth_after_lazy_query_compilation_keeps_old_clone_answers() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_individual("a");
    let c = o.interner_mut().intern_concept("C");
    let r = Role::Atomic(o.interner_mut().intern_role("r"));
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(c), a));
    let mut session = ReasonerSession::from_ontology(o).unwrap();
    let existential = Concept::exists(r, Concept::Named(c));
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![Axiom::ClassAssertion(existential.clone(), a)],
            removes: vec![],
        })
        .unwrap();
    assert!(session.is_instance_of(a, &existential).unwrap());
    let old = session.clone();
    let fresh = session.intern_concepts(&["Fresh"])[0];
    assert!(session.intern_concepts(&[]).is_empty());
    assert!(!session.is_instance_of(a, &Concept::Named(fresh)).unwrap());
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::Named(fresh), a)],
            removes: vec![],
        })
        .unwrap();
    assert!(session.is_instance_of(a, &Concept::Named(fresh)).unwrap());
    assert!(old.is_instance_of(a, &existential).unwrap());
    assert!(
        old.compiled()
            .source_ontology
            .interner()
            .get_concept("Fresh")
            .is_none()
    );
    assert_eq!(session.classify().unwrap().concepts, vec![c, fresh]);
}

#[test]
fn growth_after_replacing_base_normalization_symbols() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_individual("a");
    let c = o.interner_mut().intern_concept("C");
    let r = Role::Atomic(o.interner_mut().intern_role("r"));
    let original = Axiom::ClassAssertion(Concept::exists(r, Concept::Named(c)), a);
    o.add_axiom(original.clone());
    let mut session = ReasonerSession::from_ontology(o).unwrap();
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![Axiom::ClassAssertion(
                Concept::exists(r.invert(), Concept::not(Concept::Named(c))),
                a,
            )],
            removes: vec![original],
        })
        .unwrap();
    let fresh = session.intern_concepts(&["Fresh"])[0];
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::Named(fresh), a)],
            removes: vec![],
        })
        .unwrap();
    assert!(session.is_instance_of(a, &Concept::Named(fresh)).unwrap());
    assert_eq!(session.classify().unwrap().concepts, vec![c, fresh]);
}
