use super::*;
use crate::precondition::AboxDelta;
fn fixture() -> (ReasonerSession, ConceptName, ConceptName, IndividualName) {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:A");
    let b = o.interner_mut().intern_concept("urn:B");
    let i = o.interner_mut().intern_individual("urn:i");
    o.add_axiom(Axiom::ClassAssertion(
        Concept::Or(vec![Concept::Named(a), Concept::Named(b)]),
        i,
    ));
    (
        ReasonerSession::from_ontology(o)
            .unwrap()
            .with_checked_type_extensions(false)
            .with_finite_models(true)
            .with_countermodel_reuse(true)
            .with_conditioned_models(true)
            .with_batched_classification(true),
        a,
        b,
        i,
    )
}
fn limits() -> CandidateLimits {
    CandidateLimits {
        time: std::time::Duration::from_secs(10),
        ..CandidateLimits::default()
    }
}
fn prewarm(s: &ReasonerSession, t: &[(ConceptName, ConceptName)]) -> Result<usize, CandidateMiss> {
    s.prewarm_subsumption_countermodels(t.iter().copied(), |_, _| false, &limits(), None)
}
#[test]
fn coverage_never_promotes_uncovered_subsumptions_and_ordinary_queries_check_witnesses() {
    let (s, a, b, _) = fixture();
    assert_eq!(prewarm(&s, &[(a, b), (b, a)]), Ok(1));
    let c = s.countermodel_stats().classification_batch;
    assert_eq!(
        (c.attempts, c.unsat, c.splits, c.models, c.witnesses),
        (2, 1, 1, 1, 1)
    );
    assert!(c.propagations_reserved <= limits().propagations);
    assert_eq!(
        s.is_subsumed_by(&Concept::Named(a), &Concept::Named(b))
            .unwrap(),
        SubsumptionResult::NotSubsumed
    );
    assert_eq!(
        s.is_subsumed_by(&Concept::Named(b), &Concept::Named(a))
            .unwrap(),
        SubsumptionResult::NotSubsumed
    );
    assert_eq!(s.countermodel_stats().conditioned_attempts, 1);
    assert_eq!(s.countermodels.solvers.load(Ordering::Acquire), 0);
}
#[test]
fn off_policies_do_not_consume_iterators_and_busy_or_cancelled_work_cannot_publish() {
    let (s, a, b, _) = fixture();
    for off in [
        s.clone().with_batched_classification(false),
        s.clone().with_finite_models(false),
        s.clone().with_countermodel_reuse(false),
        s.clone().with_conditioned_models(false),
        s.clone().with_countermodel_capacity(0),
    ] {
        assert_eq!(
            off.prewarm_subsumption_countermodels(
                std::iter::from_fn(|| panic!("off iterator consumed")),
                |_, _| panic!("off predicate called"),
                &limits(),
                None
            ),
            Err(CandidateMiss::Unsupported)
        );
        assert_eq!(off.countermodel_stats().classification_batch.runs, 0);
    }
    s.countermodels
        .solvers
        .store(MAX_SOLVERS, Ordering::Release);
    assert_eq!(prewarm(&s, &[(a, b)]), Err(CandidateMiss::SolverUnknown));
    s.countermodels.solvers.store(0, Ordering::Release);
    let token = CancellationToken::new();
    assert_eq!(
        s.prewarm_subsumption_countermodels(
            [(a, b)],
            |_, _| {
                token.cancel();
                false
            },
            &limits(),
            Some(&token)
        ),
        Err(CandidateMiss::Cancelled)
    );
    assert!(s.cached_countermodels().is_empty());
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
            s.prewarm_subsumption_countermodels([(a, b)], |_, _| false, &limit, None),
            Err(CandidateMiss::Budget)
        );
        assert!(s.cached_countermodels().is_empty());
    }
    assert_eq!(prewarm(&s, &[(a, b)]), Ok(1));
}
#[test]
fn selection_deduplicates_and_skips_known_cached_targets_and_stops_at_the_cap() {
    let (s, a, b, _) = fixture();
    s.prepare_query_countermodel(
        ModelQuery::NotSubsumed(&Concept::Named(a), &Concept::Named(b)),
        &limits(),
        None,
    )
    .unwrap();
    assert_eq!(
        s.prewarm_subsumption_countermodels(
            [(a, b), (b, a), (b, a), (a, a)],
            |_, _| false,
            &limits(),
            None
        ),
        Ok(1)
    );
    let c = s.countermodel_stats().classification_batch;
    assert_eq!(
        (
            c.considered,
            c.cached_skipped,
            c.duplicates,
            c.known_skipped,
            c.selected
        ),
        (4, 1, 1, 1, 1)
    );
    let mut o = Ontology::new();
    let b = o.interner_mut().intern_concept("urn:B");
    let names: Vec<_> = (0..MAX_CLASSIFICATION_TARGETS)
        .map(|k| o.interner_mut().intern_concept(&format!("urn:C{k}")))
        .collect();
    let s = ReasonerSession::from_ontology(o)
        .unwrap()
        .with_finite_models(true)
        .with_countermodel_reuse(true)
        .with_conditioned_models(true)
        .with_batched_classification(true);
    let requests = names
        .iter()
        .map(|&a| (a, b))
        .chain(std::iter::once_with(|| panic!("cap exceeded")));
    assert_eq!(
        s.prewarm_subsumption_countermodels(requests, |_, _| false, &limits(), None),
        Ok(MAX_CLASSIFICATION_TARGETS)
    );
    assert_eq!(s.countermodel_stats().classification_batch.selected, 64);
}
#[test]
fn splits_share_one_work_allowance_and_eviction_only_costs_reuse() {
    let (s, a, b, _) = fixture();
    assert_eq!(prewarm(&s, &[(a, b), (b, a)]), Ok(1));
    let work = s.countermodel_stats().classification_batch.work as usize;
    for short in [false, true] {
        let (s, a, b, _) = fixture();
        let lim = CandidateLimits {
            operations: work - usize::from(short),
            ..limits()
        };
        let result =
            s.prewarm_subsumption_countermodels([(a, b), (b, a)], |_, _| false, &lim, None);
        assert_eq!(result.is_ok(), !short);
        assert!(s.countermodel_stats().classification_batch.attempts <= 4);
        assert_eq!(s.countermodels.solvers.load(Ordering::Acquire), 0);
    }
    let (s, a, b, _) = fixture();
    let s = s.with_countermodel_capacity(1);
    assert_eq!(prewarm(&s, &[(a, b)]), Ok(1));
    assert_eq!(prewarm(&s, &[(b, a)]), Ok(1));
    assert_eq!(s.cached_countermodels().len(), 1);
    assert_eq!(s.countermodel_stats().evictions, 1);
}
#[test]
fn classification_modes_and_thread_counts_preserve_complete_hierarchies() {
    let (s, _, _, _) = fixture();
    for mode in [crate::ForallMode::FullBfs, crate::ForallMode::Incremental] {
        let old = s
            .clone()
            .with_batched_classification(false)
            .with_forall_mode(mode)
            .classify_with_threads(1)
            .unwrap();
        for threads in [1, 2] {
            let n = s
                .clone()
                .with_batched_classification(true)
                .with_forall_mode(mode);
            let h = n.classify_with_threads(threads).unwrap();
            assert_eq!(h.direct_subsumptions, old.direct_subsumptions);
            assert_eq!(h.unsatisfiable, old.unsatisfiable);
            assert_eq!(h.equivalence_classes, old.equivalence_classes);
            assert_eq!(n.countermodel_stats().classification_batch.runs, 1);
        }
    }
}
#[test]
fn barriers_keep_in_flight_models_owned_by_the_old_source_and_policy() {
    use std::sync::Barrier;
    let (mut s, a, b, i) = fixture();
    let old = s.clone();
    let store = Arc::clone(&s.countermodels);
    let paused = Arc::new(Barrier::new(2));
    let resumed = Arc::new(Barrier::new(2));
    let worker = {
        let paused = Arc::clone(&paused);
        let resumed = Arc::clone(&resumed);
        std::thread::spawn(move || {
            old.prewarm_subsumption_countermodels(
                [(a, b)],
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
    let off = s.clone().with_batched_classification(false);
    s.apply_abox_delta(&AboxDelta {
        adds: vec![Axiom::ClassAssertion(Concept::Named(b), i)],
        removes: vec![],
    })
    .unwrap();
    resumed.wait();
    assert_eq!(worker.join().unwrap(), Ok(1));
    assert_eq!(store.retained.lock().unwrap().models.len(), 1);
    assert!(!Arc::ptr_eq(&s.countermodels, &store));
    assert!(s.cached_countermodels().is_empty());
    assert!(off.cached_countermodels().is_empty());
}
#[test]
fn shape_counters_partition_every_conditioned_cost_without_a_query_history() {
    for kind in 0..3 {
        let (s, a, b, i) = fixture();
        let ca = Concept::Named(a);
        let cb = Concept::Named(b);
        let query = match kind {
            0 => ModelQuery::Satisfiable(&ca),
            1 => ModelQuery::NotSubsumed(&ca, &cb),
            _ => ModelQuery::NotInstance(i, &ca),
        };
        s.prepare_query_countermodel(query, &limits(), None)
            .unwrap();
        let c = s.countermodel_stats();
        let shapes = [
            c.conditioned_satisfiable,
            c.conditioned_subsumption,
            c.conditioned_instance,
        ];
        assert_eq!(shapes[kind].queries, 1);
        for shape in shapes {
            assert_eq!(shape.costs.total_ns() + shape.other_ns, shape.ns);
        }
        assert!(shapes[kind].costs.native_load_ns > 0);
        assert!(shapes[kind].costs.native_search_ns > 0);
        assert!(shapes[kind].costs.validation_ns > 0);
        assert!(shapes[kind].costs.query_check_ns > 0);
        assert_eq!(
            shapes.iter().map(|s| s.attempts).sum::<u64>(),
            c.conditioned_attempts
        );
        assert_eq!(
            shapes.iter().map(|s| s.witnesses).sum::<u64>(),
            c.conditioned_witnesses
        );
        assert_eq!(
            shapes.iter().map(|s| s.misses).sum::<u64>(),
            c.conditioned_misses
        );
        assert_eq!(
            shapes.iter().map(|s| s.bounded_unsat).sum::<u64>(),
            c.bounded_unsat_misses
        );
        assert_eq!(shapes.iter().map(|s| s.ns).sum::<u64>(), c.conditioned_ns);
        assert_eq!(
            shapes.iter().map(|s| s.work).sum::<u64>(),
            c.conditioned_work
        );
        assert_eq!(
            shapes.iter().map(|s| s.copied_cnf_bytes).sum::<u64>(),
            c.copied_cnf_bytes
        );
    }
}

#[test]
fn four_total_failed_joint_searches_never_admit_a_positive_answer() {
    let mut o = Ontology::new();
    let b = o.interner_mut().intern_concept("urn:B");
    let names: Vec<_> = (0..64)
        .map(|k| o.interner_mut().intern_concept(&format!("urn:A{k}")))
        .collect();
    for &a in &names {
        o.add_axiom(Axiom::SubClassOf(Concept::Named(a), Concept::Named(b)));
    }
    let s = ReasonerSession::from_ontology(o)
        .unwrap()
        .with_finite_models(true)
        .with_countermodel_reuse(true)
        .with_conditioned_models(true)
        .with_batched_classification(true);
    assert_eq!(
        s.prewarm_subsumption_countermodels(
            names.iter().map(|&a| (a, b)),
            |_, _| false,
            &limits(),
            None
        ),
        Ok(0)
    );
    let c = s.countermodel_stats().classification_batch;
    assert_eq!((c.attempts, c.unsat, c.models), (4, 4, 0));
    assert!(c.propagations_reserved <= limits().propagations);
    assert!(s.cached_countermodels().is_empty());
    assert_eq!(s.countermodels.solvers.load(Ordering::Acquire), 0);
}

#[test]
fn failed_conditioned_attempts_keep_disjoint_phase_costs() {
    let (s, a, _, _) = fixture();
    let c = Concept::Named(a);
    assert_eq!(
        s.prepare_query_countermodel(ModelQuery::NotSubsumed(&c, &c), &limits(), None)
            .unwrap_err(),
        CandidateMiss::BoundedUnsat
    );
    let stats = s.countermodel_stats().conditioned_subsumption;
    assert_eq!((stats.witnesses, stats.misses), (0, 1));
    assert!(stats.bounded_unsat > 0);
    assert_eq!(stats.costs.total_ns() + stats.other_ns, stats.ns);
    assert!(stats.costs.native_load_ns > 0);
    assert!(stats.costs.native_search_ns > 0);
    assert!(stats.costs.native_teardown_ns > 0);
    assert_eq!(stats.costs.native_extract_ns, 0);
    assert_eq!(stats.costs.validation_ns, 0);
    assert_eq!(stats.costs.query_check_ns, 0);
}
