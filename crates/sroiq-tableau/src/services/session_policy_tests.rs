use super::*;
use crate::precondition::AboxDelta;

#[test]
fn classification_batch_policy_preserves_explicit_overrides_and_gates_auto_mode() {
    assert_eq!(
        BatchedClassificationPolicy::from_value(None),
        BatchedClassificationPolicy::Auto
    );
    assert_eq!(
        BatchedClassificationPolicy::from_value(Some("true")),
        BatchedClassificationPolicy::Enabled
    );
    assert_eq!(
        BatchedClassificationPolicy::from_value(Some("0")),
        BatchedClassificationPolicy::Disabled
    );
    assert!(!automatic_batched_classification_shape(1_023, 128));
    assert!(!automatic_batched_classification_shape(1_024, 127));
    assert!(automatic_batched_classification_shape(1_024, 128));

    let small = ReasonerSession::from_ontology(Ontology::new()).unwrap();
    assert!(!small.classification_batching_enabled());
    assert!(
        small
            .clone()
            .with_batched_classification(true)
            .classification_batching_enabled()
    );
    assert!(
        !small
            .with_batched_classification(false)
            .classification_batching_enabled()
    );
}

fn configured(ontology: Ontology) -> ReasonerSession {
    let mut session = ReasonerSession::from_ontology(ontology).unwrap();
    session.forall_mode = ForallMode::FullBfs;
    session.population_reasoning = false;
    session.finite_models = false;
    session.countermodel_reuse = false;
    session.countermodel_edit_proposals = false;
    session.countermodel_coverage = true;
    session.conditioned_models = false;
    session.batched_countermodels = false;
    session.batched_classification = BatchedClassificationPolicy::Enabled;
    session.retained_sat = false;
    session.compact_countermodels = false;
    session.countermodel_capacity = 3;
    session.positive_implications = false;
    session
}

#[test]
fn nested_source_views_copy_every_policy_but_no_source_specific_caches() {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    let x = source.interner_mut().intern_individual("x");
    let parent = configured(source);
    let compiled = Arc::new(
        parent
            .compiled()
            .extend_with_batch_augmentation_with_source_sync(&[Axiom::ClassAssertion(
                Concept::Named(a),
                x,
            )]),
    );
    let child = parent.fork_for_compiled(compiled.clone());
    let grandchild = child.fork_for_compiled(compiled.clone());
    for view in [&child, &grandchild] {
        assert_eq!(view.policy(), parent.policy());
        assert!(Arc::ptr_eq(view.compiled(), &compiled));
        assert!(Arc::ptr_eq(&view.pool, &parent.pool));
        assert!(
            view.countermodels
                .shares_native_authority(&parent.countermodels)
        );
        assert!(!Arc::ptr_eq(&view.countermodels, &parent.countermodels));
        assert!(!Arc::ptr_eq(&view.implications, &parent.implications));
        assert!(!Arc::ptr_eq(&view.sat_cache, &parent.sat_cache));
        assert!(!Arc::ptr_eq(&view.sub_cache, &parent.sub_cache));
        assert!(!Arc::ptr_eq(
            &view.pseudo_model_cache,
            &parent.pseudo_model_cache
        ));
        assert!(!Arc::ptr_eq(&view.rl_program, &parent.rl_program));
        assert!(view.rl_program.get().is_none());
        assert!(view.incremental_realization.is_none());
        assert!(view.abox_overlay.adds.is_empty());
    }
    assert!(!Arc::ptr_eq(
        &child.countermodels,
        &grandchild.countermodels
    ));
    assert!(!Arc::ptr_eq(
        &parent.compiled().source_ontology,
        &compiled.source_ontology
    ));
}

fn edit_fixture(slow: bool) -> (ReasonerSession, Axiom, Axiom) {
    let mut source = Ontology::new();
    let [a, b, c] = ["A", "B", "C"].map(|s| source.interner_mut().intern_concept(s));
    let [x, y] = ["x", "y"].map(|s| source.interner_mut().intern_individual(s));
    source.add_axiom(Axiom::SubClassOf(
        Concept::Named(a),
        if slow {
            Concept::or([Concept::Named(b), Concept::Named(c)])
        } else {
            Concept::Named(b)
        },
    ));
    let baseline = Axiom::ClassAssertion(Concept::Named(a), y);
    source.extend_axioms([
        Axiom::ClassAssertion(Concept::Named(a), x),
        baseline.clone(),
    ]);
    let delta = Axiom::ClassAssertion(
        if slow {
            Concept::Named(c)
        } else {
            Concept::or([Concept::Named(a), Concept::Named(c)])
        },
        x,
    );
    (configured(source), delta, baseline)
}

#[test]
fn explicit_edit_workers_reach_slow_and_fast_base_complex_fallbacks() {
    for slow in [false, true] {
        let (mut session, assertion, baseline) = edit_fixture(slow);
        assert_eq!(session.base_fast_path_supported, !slow);
        let policy = session.policy();
        let original = session.clone();
        let first = session
            .apply_abox_delta_with_threads(
                &AboxDelta {
                    adds: vec![assertion.clone()],
                    removes: vec![],
                },
                2,
            )
            .unwrap();
        assert_eq!(session.pool.lock().unwrap().as_ref().unwrap().0, 2);
        assert_eq!(session.policy(), policy);
        let complete = session.realize_with_threads(2).unwrap();
        assert_eq!(first.added, complete.assertions);
        assert_ne!(
            session.compiled().source_ontology.len(),
            original.compiled().source_ontology.len()
        );
        session
            .apply_abox_delta_with_threads(
                &AboxDelta {
                    adds: vec![],
                    removes: vec![assertion],
                },
                3,
            )
            .unwrap();
        // A retracted complex assertion leaves two exact-source automorphic
        // subjects. Realization solves one representative sequentially, so it
        // does not replace the already cached two-worker pool.
        assert_eq!(session.pool.lock().unwrap().as_ref().unwrap().0, 2);
        assert_eq!(
            session.realize_with_threads(3).unwrap().assertions,
            original.realize_with_threads(3).unwrap().assertions
        );
        session
            .apply_abox_delta_with_threads(
                &AboxDelta {
                    adds: vec![],
                    removes: vec![baseline],
                },
                2,
            )
            .unwrap();
        let rebuilt = configured((*session.compiled().source_ontology).clone());
        assert_eq!(
            session.realize_with_threads(2).unwrap().assertions,
            rebuilt.realize_with_threads(2).unwrap().assertions
        );
        assert_eq!(session.policy(), policy);
    }
}

#[test]
fn cancelled_or_invalid_explicit_edits_publish_nothing() {
    for slow in [false, true] {
        let (mut session, assertion, _) = edit_fixture(slow);
        let before = session.clone();
        let token = CancellationToken::new();
        token.cancel();
        let delta = AboxDelta {
            adds: vec![assertion],
            removes: vec![],
        };
        assert!(matches!(
            session.apply_abox_delta_with_threads_and_cancel(&delta, 2, &token),
            Err(ReasonerError::Cancelled)
        ));
        assert!(matches!(
            session.apply_abox_delta_with_threads_and_cancel(&delta, 0, &token),
            Err(ReasonerError::InvalidArgument(_))
        ));
        assert!(Arc::ptr_eq(session.compiled(), before.compiled()));
        assert!(Arc::ptr_eq(&session.countermodels, &before.countermodels));
        assert!(session.incremental_realization.is_none());
        assert!(session.abox_overlay.adds.is_empty());
        assert_eq!(session.policy(), before.policy());
    }
}
