use super::*;
use crate::precondition::AboxDelta;

fn fixture() -> (
    ReasonerSession,
    IndividualName,
    ConceptName,
    ConceptName,
    ConceptName,
) {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:A");
    let b = o.interner_mut().intern_concept("urn:B");
    let t = o.interner_mut().intern_concept("urn:T");
    let i = o.interner_mut().intern_individual("urn:i");
    o.extend_axioms([
        Axiom::ClassAssertion(Concept::Or(vec![Concept::Named(a), Concept::Named(b)]), i),
        Axiom::ClassAssertion(Concept::Named(t), i),
    ]);
    let session = ReasonerSession::from_ontology(o)
        .unwrap()
        .with_finite_models(true)
        .with_countermodel_reuse(true)
        .with_conditioned_models(true)
        .with_batched_countermodels(true);
    (session, i, a, b, t)
}
fn limits() -> CandidateLimits {
    CandidateLimits {
        time: std::time::Duration::from_secs(10),
        ..CandidateLimits::default()
    }
}
fn prewarm(
    session: &ReasonerSession,
    targets: &[(IndividualName, ConceptName)],
) -> Result<usize, CandidateMiss> {
    session.prewarm_named_countermodels(targets.iter().copied(), |_, _| false, &limits(), None)
}

#[test]
fn splitting_conflicting_batches_publishes_only_models_and_ordinary_queries_check_them() {
    let (s, i, a, b, t) = fixture();
    assert_eq!(prewarm(&s, &[(i, a), (i, b)]), Ok(2));
    let stats = s.countermodel_stats();
    assert_eq!(
        (stats.batch_attempts, stats.batch_unsat, stats.batch_splits),
        (3, 1, 1)
    );
    assert_eq!(stats.batch_model_admissions, 2);
    assert!(stats.batch_propagations_reserved <= limits().propagations);
    assert_eq!(s.countermodels.solvers.load(Ordering::Acquire), 0);
    assert!(!s.is_instance_of(i, &Concept::Named(a)).unwrap());
    assert!(!s.is_instance_of(i, &Concept::Named(b)).unwrap());
    assert!(s.is_instance_of(i, &Concept::Named(t)).unwrap());
    let stats = s.countermodel_stats();
    assert_eq!(stats.conditioned_attempts, 0);
    assert_eq!(stats.instance_hits, 2);
}

#[test]
fn source_entailed_siblings_and_four_attempt_cap_supply_no_positive_answers() {
    let (s, i, a, _, t) = fixture();
    assert_eq!(prewarm(&s, &[(i, t), (i, a)]), Ok(1));
    assert!(s.is_instance_of(i, &Concept::Named(t)).unwrap());
    assert!(!s.is_instance_of(i, &Concept::Named(a)).unwrap());
    let mut o = Ontology::new();
    let i = o.interner_mut().intern_individual("urn:i");
    let names: Vec<_> = (0..32)
        .map(|k| o.interner_mut().intern_concept(&format!("urn:C{k}")))
        .collect();
    for &c in &names {
        o.add_axiom(Axiom::ClassAssertion(Concept::Named(c), i));
    }
    let s = ReasonerSession::from_ontology(o)
        .unwrap()
        .with_finite_models(true)
        .with_countermodel_reuse(true)
        .with_conditioned_models(true)
        .with_batched_countermodels(true);
    let targets: Vec<_> = names.iter().map(|&c| (i, c)).collect();
    assert_eq!(prewarm(&s, &targets), Ok(0));
    let stats = s.countermodel_stats();
    assert_eq!((stats.batch_attempts, stats.batch_unsat), (4, 4));
    assert_eq!(stats.batch_model_admissions, 0);
    assert!(s.cached_countermodels().is_empty());
    assert!(stats.batch_propagations_reserved <= limits().propagations);
    assert_eq!(s.countermodels.solvers.load(Ordering::Acquire), 0);
}

#[test]
fn selection_skips_proven_and_cached_requests_and_deduplicates_without_cartesian_storage() {
    let (s, i, a, b, t) = fixture();
    s.prepare_query_countermodel(
        ModelQuery::NotInstance(i, &Concept::Named(b)),
        &limits(),
        None,
    )
    .unwrap();
    let targets = [(i, b), (i, a), (i, a), (i, t)];
    assert_eq!(
        s.prewarm_named_countermodels(targets, |_, c| c == t, &limits(), None),
        Ok(1)
    );
    let stats = s.countermodel_stats();
    assert_eq!(
        (
            stats.batch_considered,
            stats.batch_cached_skipped,
            stats.batch_duplicates,
            stats.batch_positive_skipped
        ),
        (4, 1, 1, 1)
    );
    assert_eq!(stats.batch_denials, 1);
    assert_eq!(stats.batch_attempts, 1);
    assert!(stats.retained_bytes <= MAX_RETAINED_BYTES);
    assert!(stats.retained_program_bytes <= MAX_PROGRAM_BYTES);
}

#[test]
fn off_path_busy_slots_zero_capacity_cancellation_and_exhaustion_preserve_fallback() {
    let (s, i, a, b, _) = fixture();
    let off = s.clone().with_batched_countermodels(false);
    assert_eq!(
        off.prewarm_named_countermodels(
            std::iter::from_fn(|| panic!("off path iterated")),
            |_, _| panic!("off path checked"),
            &limits(),
            None
        ),
        Err(CandidateMiss::Unsupported)
    );
    assert_eq!(off.countermodel_stats().batch_runs, 0);
    for off in [
        s.clone().with_finite_models(false),
        s.clone().with_countermodel_reuse(false),
        s.clone().with_conditioned_models(false),
        s.clone().with_countermodel_capacity(0),
    ] {
        assert_eq!(prewarm(&off, &[(i, a)]), Err(CandidateMiss::Unsupported));
        assert!(off.cached_countermodels().is_empty());
    }
    s.countermodels
        .solvers
        .store(MAX_SOLVERS, Ordering::Release);
    assert_eq!(prewarm(&s, &[(i, a)]), Err(CandidateMiss::SolverUnknown));
    assert_eq!(s.countermodels.solvers.load(Ordering::Acquire), MAX_SOLVERS);
    s.countermodels.solvers.store(0, Ordering::Release);
    let token = CancellationToken::new();
    let miss = s.prewarm_named_countermodels(
        [(i, a), (i, b)],
        |_, _| {
            token.cancel();
            false
        },
        &limits(),
        Some(&token),
    );
    assert_eq!(miss, Err(CandidateMiss::Cancelled));
    assert!(s.cached_countermodels().is_empty());
    assert_eq!(s.countermodels.solvers.load(Ordering::Acquire), 0);
    for limit in [
        CandidateLimits {
            operations: 0,
            ..limits()
        },
        CandidateLimits {
            rust_bytes: 0,
            ..limits()
        },
        CandidateLimits {
            propagations: 0,
            ..limits()
        },
        CandidateLimits {
            time: std::time::Duration::ZERO,
            ..limits()
        },
    ] {
        assert_eq!(
            s.prewarm_named_countermodels([(i, a)], |_, _| false, &limit, None),
            Err(CandidateMiss::Budget)
        );
        assert!(s.cached_countermodels().is_empty());
        assert_eq!(s.countermodels.solvers.load(Ordering::Acquire), 0);
    }
    assert_eq!(prewarm(&s, &[(i, a)]), Ok(1));
    assert!(!s.is_instance_of(i, &Concept::Named(a)).unwrap());
}

#[test]
fn split_attempts_share_work_budget_and_model_capacity() {
    let (s, i, a, b, _) = fixture();
    let targets = [(i, a), (i, b)];
    assert_eq!(prewarm(&s, &targets), Ok(2));
    let work = s.countermodel_stats().batch_work as usize;
    for short in [false, true] {
        let (s, _, _, _, _) = fixture();
        let limit = CandidateLimits {
            operations: work - usize::from(short),
            ..limits()
        };
        let result = s.prewarm_named_countermodels(targets, |_, _| false, &limit, None);
        assert_eq!(result.is_ok(), !short);
        if let Err(miss) = result {
            assert_eq!(miss, CandidateMiss::Budget);
        }
        assert!(s.countermodel_stats().batch_work <= work as u64 + 1);
        assert!(s.countermodel_stats().batch_attempts <= MAX_BATCH_SOLVES as u64);
        assert_eq!(s.countermodels.solvers.load(Ordering::Acquire), 0);
    }
    let (s, i, a, b, _) = fixture();
    let s = s.with_countermodel_capacity(1);
    assert_eq!(prewarm(&s, &[(i, a), (i, b)]), Ok(2));
    assert_eq!(s.cached_countermodels().len(), 1);
    assert_eq!(s.countermodel_stats().evictions, 1);
    // Eviction only costs reuse: both original semantic answers still hold.
    assert!(!s.is_instance_of(i, &Concept::Named(a)).unwrap());
    assert!(!s.is_instance_of(i, &Concept::Named(b)).unwrap());
}

#[test]
fn in_flight_batch_cannot_publish_into_an_edited_or_policy_detached_snapshot() {
    use std::sync::Barrier;
    let (mut s, i, a, _, _) = fixture();
    let old = s.clone();
    let old_store = Arc::clone(&old.countermodels);
    let paused = Arc::new(Barrier::new(2));
    let resumed = Arc::new(Barrier::new(2));
    let worker = {
        let paused = Arc::clone(&paused);
        let resumed = Arc::clone(&resumed);
        std::thread::spawn(move || {
            old.prewarm_named_countermodels(
                [(i, a)],
                |_, _| {
                    paused.wait();
                    resumed.wait();
                    false
                },
                &limits(),
                None,
            )
        })
    };
    paused.wait();
    let detached = s.clone().with_batched_countermodels(false);
    assert!(!Arc::ptr_eq(&detached.countermodels, &old_store));
    s.apply_abox_delta(&AboxDelta {
        adds: vec![Axiom::ClassAssertion(Concept::Named(a), i)],
        removes: vec![],
    })
    .unwrap();
    assert!(!Arc::ptr_eq(&s.countermodels, &old_store));
    resumed.wait();
    assert_eq!(worker.join().unwrap(), Ok(1));
    assert_eq!(old_store.retained.lock().unwrap().models.len(), 1);
    assert!(s.cached_countermodels().is_empty());
    assert!(detached.cached_countermodels().is_empty());
    assert!(s.is_instance_of(i, &Concept::Named(a)).unwrap());
}

#[test]
fn realization_opt_in_and_thread_counts_preserve_exact_direct_types() {
    let (s, _, _, _, _) = fixture();
    for mode in [crate::ForallMode::FullBfs, crate::ForallMode::Incremental] {
        let baseline = s
            .clone()
            .with_forall_mode(mode)
            .with_batched_countermodels(false)
            .realize_with_threads(1)
            .unwrap();
        for threads in [1, 2] {
            let current = s
                .clone()
                .with_forall_mode(mode)
                .with_batched_countermodels(true);
            let realized = current.realize_with_threads(threads).unwrap();
            assert_eq!(realized.assertions, baseline.assertions);
            assert_eq!(current.countermodel_stats().batch_runs, 1);
            assert_eq!(current.countermodels.solvers.load(Ordering::Acquire), 0);
        }
    }
}

#[test]
fn request_selection_stops_at_the_declared_cap_without_consuming_the_rest() {
    let mut o = Ontology::new();
    let i = o.interner_mut().intern_individual("urn:i");
    let classes: Vec<_> = (0..MAX_INSTANCE_DENIALS)
        .map(|k| {
            o.interner_mut()
                .intern_concept(&format!("urn:unconstrained{k}"))
        })
        .collect();
    let s = ReasonerSession::from_ontology(o)
        .unwrap()
        .with_finite_models(true)
        .with_countermodel_reuse(true)
        .with_conditioned_models(true)
        .with_batched_countermodels(true);
    let requests = classes
        .iter()
        .map(|&c| (i, c))
        .chain(std::iter::once_with(|| {
            panic!("selection exceeded its bounded prefix")
        }));
    assert_eq!(
        s.prewarm_named_countermodels(requests, |_, _| false, &limits(), None),
        Ok(MAX_INSTANCE_DENIALS)
    );
    let stats = s.countermodel_stats();
    assert_eq!(stats.batch_considered, MAX_INSTANCE_DENIALS as u64);
    assert_eq!(stats.batch_denials, MAX_INSTANCE_DENIALS as u64);
    assert_eq!(stats.batch_attempts, 1);
    assert_eq!(stats.batch_witnesses, MAX_INSTANCE_DENIALS as u64);
}
