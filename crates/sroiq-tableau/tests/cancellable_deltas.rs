use sroiq_syntax::{Axiom, Concept, IndividualName, Ontology, Role};
use sroiq_tableau::ReasonerSession;
use sroiq_tableau::precondition::AboxDelta;

fn fixture(slow: bool) -> (Ontology, Role, IndividualName, IndividualName) {
    let mut o = Ontology::new();
    let r = Role::Atomic(o.interner_mut().intern_role("r"));
    let a = o.interner_mut().intern_individual("a");
    let b = o.interner_mut().intern_individual("b");
    let c = o.interner_mut().intern_concept("C");
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(c), a));
    if slow {
        let d = o.interner_mut().intern_concept("D");
        let e = o.interner_mut().intern_concept("E");
        o.add_axiom(Axiom::SubClassOf(
            Concept::Named(d),
            Concept::Or(vec![Concept::Named(c), Concept::Named(e)]),
        ));
    }
    assert_eq!(
        sroiq_tableau::el::realize_supported(&o)
            || sroiq_tableau::rl::realize_supported(&o)
            || sroiq_tableau::ql::realize_supported(&o),
        !slow
    );
    (o, r, a, b)
}
fn edit(adds: Vec<Axiom>, removes: Vec<Axiom>) -> AboxDelta {
    AboxDelta { adds, removes }
}

#[test]
fn precancelled_updates_preserve_snapshots_and_can_be_retried() {
    for slow in [false, true] {
        let (base, _, a, b) = fixture(slow);
        let mut session = ReasonerSession::from_ontology(base).unwrap();
        session.apply_abox_delta(&AboxDelta::empty()).unwrap();
        let before = session.clone();
        let baseline = session.incremental_baseline().unwrap().assertions;
        let delta = edit(vec![Axiom::SameIndividual(vec![a, b])], vec![]);
        let token = sroiq_tableau::CancellationToken::new();
        token.cancel();
        assert!(matches!(
            session.apply_abox_delta_with_cancel(&delta, &token),
            Err(sroiq_tableau::ReasonerError::Cancelled)
        ));
        assert_eq!(session.incremental_baseline().unwrap().assertions, baseline);
        assert!(!session.is_instance_of(a, &Concept::Nominal(b)).unwrap());
        session
            .apply_abox_delta_with_cancel(&delta, &sroiq_tableau::CancellationToken::new())
            .unwrap();
        assert!(session.is_instance_of(a, &Concept::Nominal(b)).unwrap());
        assert!(!before.is_instance_of(a, &Concept::Nominal(b)).unwrap());
    }
}

#[test]
fn uncancelled_updates_match_legacy_results_across_update_tiers() {
    for slow in [false, true] {
        let (mut base, r, a, b) = fixture(slow);
        let base_edge = Axiom::ObjectPropertyAssertion(r, a, b);
        base.add_axiom(base_edge.clone());
        let mut legacy = ReasonerSession::from_ontology(base).unwrap();
        let mut cancellable = legacy.clone();
        let same = Axiom::SameIndividual(vec![a, b]);
        let negative = Axiom::NegativeObjectPropertyAssertion(r, b, a);
        let edits = [
            AboxDelta::empty(),
            edit(vec![same.clone()], vec![]),
            edit(vec![negative.clone()], vec![]),
            edit(vec![], vec![base_edge]),
            edit(vec![], vec![same, negative]),
        ];
        let token = sroiq_tableau::CancellationToken::new();
        for delta in edits {
            let expected = legacy.apply_abox_delta(&delta).unwrap();
            let actual = cancellable
                .apply_abox_delta_with_cancel(&delta, &token)
                .unwrap();
            assert_eq!(actual.added, expected.added);
            assert_eq!(actual.removed, expected.removed);
            assert_eq!(cancellable.check_consistency(), legacy.check_consistency());
            assert_eq!(
                cancellable.realize().unwrap().assertions,
                legacy.realize().unwrap().assertions
            );
            assert_eq!(
                cancellable.compiled().source_ontology.axioms_slice(),
                legacy.compiled().source_ontology.axioms_slice()
            );
        }
    }
}

#[test]
fn precancellation_preserves_uninitialized_baseline_and_precedes_validation() {
    let (base, _, _, _) = fixture(false);
    let mut session = ReasonerSession::from_ontology(base).unwrap();
    let token = sroiq_tableau::CancellationToken::new();
    token.cancel();
    for delta in [
        AboxDelta::empty(),
        edit(
            vec![Axiom::SubClassOf(Concept::Top, Concept::Bottom)],
            vec![],
        ),
    ] {
        assert!(matches!(
            session.apply_abox_delta_with_cancel(&delta, &token),
            Err(sroiq_tableau::ReasonerError::Cancelled)
        ));
        assert!(session.incremental_baseline().is_none());
    }
    session.apply_abox_delta(&AboxDelta::empty()).unwrap();
    assert!(session.incremental_baseline().is_some());
}
