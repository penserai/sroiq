//! Integration tests for unified process-wide CPU and memory admission across
//! Rust reasoning engines, session caches, parallel Rayon workers, and native
//! PicoSAT candidate solvers.

use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::precondition::AboxDelta;
use sroiq_tableau::services::{EntailmentResult, SatisfiabilityResult, SubsumptionResult};
use sroiq_tableau::{
    AllocationDomain, CancellationReason, CancellationToken, Consistency, EntailmentQuery,
    IncompletenessReason, ProcessAdmission, ProcessAdmissionPolicy, ReasonerError, ReasonerSession,
    ResourceLimitKind,
};
use std::sync::{Arc, Barrier};
use std::time::{Duration, Instant};

fn build_el_ontology() -> Ontology {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:adm:el:A");
    let b = o.interner_mut().intern_concept("urn:adm:el:B");
    let c = o.interner_mut().intern_concept("urn:adm:el:C");
    let r = o.interner_mut().intern_role("urn:adm:el:r");
    let x = o.interner_mut().intern_individual("urn:adm:el:x");
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(a),
        Concept::exists(Role::Atomic(r), Concept::named(b)),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::exists(Role::Atomic(r), Concept::named(b)),
        Concept::named(c),
    ));
    o.add_axiom(Axiom::ClassAssertion(Concept::named(a), x));
    assert!(sroiq_tableau::el::classify_supported(&o));
    o
}

fn build_rl_ontology() -> Ontology {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_concept("urn:adm:rl:Person");
    let a = o.interner_mut().intern_concept("urn:adm:rl:Agent");
    let r = o.interner_mut().intern_role("urn:adm:rl:knows");
    let x = o.interner_mut().intern_individual("urn:adm:rl:x");
    let y = o.interner_mut().intern_individual("urn:adm:rl:y");
    o.add_axiom(Axiom::SymmetricObjectProperty(Role::Atomic(r)));
    o.add_axiom(Axiom::ObjectPropertyDomain(
        Role::Atomic(r),
        Concept::named(p),
    ));
    o.add_axiom(Axiom::SubClassOf(Concept::named(p), Concept::named(a)));
    o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), x, y));
    assert!(!sroiq_tableau::el::classify_supported(&o));
    assert!(sroiq_tableau::rl::classify_supported(&o));
    o
}

fn build_ql_ontology() -> Ontology {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:adm:ql:A");
    let b = o.interner_mut().intern_concept("urn:adm:ql:B");
    let r = o.interner_mut().intern_role("urn:adm:ql:r");
    let s = o.interner_mut().intern_role("urn:adm:ql:s");
    let x = o.interner_mut().intern_individual("urn:adm:ql:x");
    let y = o.interner_mut().intern_individual("urn:adm:ql:y");
    o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
    o.add_axiom(Axiom::InverseObjectProperties(
        Role::Atomic(r),
        Role::Atomic(s),
    ));
    o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Inverse(r), x, y));
    o.add_axiom(Axiom::ClassAssertion(Concept::named(a), x));
    assert!(!sroiq_tableau::el::classify_supported(&o));
    assert!(!sroiq_tableau::rl::classify_supported(&o));
    assert!(sroiq_tableau::ql::classify_supported(&o));
    o
}

fn build_expressive_sroiq_ontology(width: usize) -> Ontology {
    let mut o = Ontology::new();
    let r = Role::Atomic(o.interner_mut().intern_role("urn:adm:sroiq:r"));
    let root = o.interner_mut().intern_concept("urn:adm:sroiq:Root");
    let target = o.interner_mut().intern_concept("urn:adm:sroiq:Target");
    let left = o.interner_mut().intern_concept("urn:adm:sroiq:Left");
    let right = o.interner_mut().intern_concept("urn:adm:sroiq:Right");
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(root),
        Concept::or([Concept::named(left), Concept::named(right)]),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(left),
        Concept::exists(r, Concept::named(target)),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(right),
        Concept::exists(r, Concept::named(target)),
    ));
    o.add_axiom(Axiom::ObjectPropertyRange(r, Concept::named(target)));
    for idx in 0..width {
        let cls = o
            .interner_mut()
            .intern_concept(&format!("urn:adm:sroiq:Branch{idx}"));
        let ind = o
            .interner_mut()
            .intern_individual(&format!("urn:adm:sroiq:i{idx}"));
        o.add_axiom(Axiom::SubClassOf(Concept::named(cls), Concept::named(root)));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(cls), ind));
    }
    o
}

#[test]
fn zero_cpu_or_memory_admission_preserves_uncertainty_and_recovers_cleanly() {
    let zero_cpu = ProcessAdmission::new(
        ProcessAdmissionPolicy::new(0, 64 * 1024 * 1024).with_wait_timeout(Duration::ZERO),
    );
    let zero_mem =
        ProcessAdmission::new(ProcessAdmissionPolicy::new(4, 0).with_wait_timeout(Duration::ZERO));
    let healthy = ProcessAdmission::new(
        ProcessAdmissionPolicy::new(4, 64 * 1024 * 1024)
            .with_wait_timeout(Duration::from_millis(100)),
    );

    for base in [
        build_el_ontology(),
        build_rl_ontology(),
        build_ql_ontology(),
        build_expressive_sroiq_ontology(4),
    ] {
        let first_concept = sroiq_syntax::ConceptName::from_raw(0);
        let second_concept = sroiq_syntax::ConceptName::from_raw(1);
        let first_ind = sroiq_syntax::IndividualName::from_raw(0);

        for (authority, expected_kind) in [
            (&zero_cpu, ResourceLimitKind::ProcessCpu),
            (&zero_mem, ResourceLimitKind::ProcessMemory),
        ] {
            let mut session = ReasonerSession::from_ontology(base.clone())
                .unwrap()
                .with_process_admission(Arc::clone(authority));

            assert_eq!(session.check_consistency(), Consistency::Unknown);
            let report = session.check_consistency_report();
            assert_eq!(report.verdict, Consistency::Unknown);
            assert!(
                report
                    .incompleteness_reasons
                    .contains(&IncompletenessReason::ResourceLimit(expected_kind)),
                "expected {expected_kind:?}, got {:?}",
                report.incompleteness_reasons
            );

            let sat_report = session
                .is_satisfiable_report(&Concept::named(first_concept))
                .unwrap();
            assert_eq!(sat_report.verdict, SatisfiabilityResult::Unknown);
            assert!(
                sat_report
                    .incompleteness_reasons
                    .contains(&IncompletenessReason::ResourceLimit(expected_kind))
            );

            let sub_report = session
                .is_subsumed_by_report(
                    &Concept::named(first_concept),
                    &Concept::named(second_concept),
                )
                .unwrap();
            assert_eq!(sub_report.verdict, SubsumptionResult::Unknown);

            let inst_report = session
                .is_instance_of_report(first_ind, &Concept::named(first_concept))
                .unwrap();
            assert_eq!(inst_report.verdict, EntailmentResult::Unknown);

            assert!(matches!(
                session.is_instance_of(first_ind, &Concept::named(first_concept)),
                Err(ReasonerError::IncompleteReasoning)
            ));
            assert!(matches!(
                session.classify(),
                Err(ReasonerError::IncompleteReasoning)
            ));
            assert!(matches!(
                session.realize(),
                Err(ReasonerError::IncompleteReasoning)
            ));
            assert!(matches!(
                session.explain_named_subsumption(first_concept, second_concept),
                Err(ReasonerError::IncompleteReasoning)
            ));
            assert!(matches!(
                session.find_one_minimal_justification(&EntailmentQuery::NamedSubsumption {
                    sub: first_concept,
                    sup: second_concept,
                }),
                Err(ReasonerError::IncompleteReasoning)
            ));

            let before_len = session.current_ontology().len();
            let delta = AboxDelta {
                adds: vec![Axiom::ClassAssertion(
                    Concept::named(second_concept),
                    first_ind,
                )],
                removes: vec![],
            };
            assert!(matches!(
                session.apply_abox_delta(&delta),
                Err(ReasonerError::IncompleteReasoning)
            ));
            assert_eq!(session.current_ontology().len(), before_len);
            assert!(session.incremental_baseline().is_none());

            // Rebinding to a healthy authority must recover full completeness
            // without carrying over cached `Unknown` verdicts.
            let mut recovered = session.with_process_admission(Arc::clone(&healthy));
            assert_eq!(recovered.check_consistency(), Consistency::Consistent);
            let hierarchy = recovered.classify().unwrap();
            assert!(!hierarchy.concepts.is_empty());
            let realization = recovered.realize().unwrap();
            assert!(!realization.assertions.is_empty());
            let applied = recovered.apply_abox_delta(&delta).unwrap();
            let _ = applied;
            assert!(recovered.incremental_baseline().is_some());
        }
    }

    assert!(zero_cpu.stats().cpu_rejections > 0);
    assert!(zero_mem.stats().memory_rejections > 0);
    assert_eq!(healthy.stats().active_cpu_permits, 0);
    assert_eq!(healthy.stats().reserved_bytes, 0);
}

#[test]
fn concurrent_callers_and_rayon_workers_respect_cpu_cap_and_fifo_cancellation() {
    const CALLERS: usize = 6;
    const CPU_CAP: usize = 2;

    // Give enough memory for two concurrent 256 MiB native solver reservations
    // plus Rust tableau/session working sets so this test isolates CPU gating.
    let policy = ProcessAdmissionPolicy::new(CPU_CAP, 1024 * 1024 * 1024)
        .with_wait_timeout(Duration::from_secs(5))
        .with_max_waiters(64);
    let admission = ProcessAdmission::new(policy);

    let ontology = build_expressive_sroiq_ontology(8);
    let reference = ReasonerSession::from_ontology(ontology.clone()).unwrap();
    let expected_hierarchy = reference.classify_with_threads(1).unwrap();
    let expected_realization = reference.realize_with_threads(1).unwrap();

    let barrier = Arc::new(Barrier::new(CALLERS));
    let mut handles = Vec::new();
    for idx in 0..CALLERS {
        let admission = Arc::clone(&admission);
        let ontology = ontology.clone();
        let barrier = Arc::clone(&barrier);
        handles.push(std::thread::spawn(move || {
            let session = ReasonerSession::from_ontology(ontology)
                .unwrap()
                .with_process_admission(admission);
            barrier.wait();
            let h = session.classify_with_threads((idx % 3) + 1).unwrap();
            let r = session.realize_with_threads((idx % 3) + 1).unwrap();
            (h, r)
        }));
    }

    for handle in handles {
        let (h, r) = handle.join().unwrap();
        assert_eq!(
            h.direct_subsumptions,
            expected_hierarchy.direct_subsumptions
        );
        assert_eq!(h.unsatisfiable, expected_hierarchy.unsatisfiable);
        assert_eq!(r.assertions, expected_realization.assertions);
    }

    let stats = admission.stats();
    assert!(
        stats.peak_cpu_permits <= CPU_CAP,
        "peak_cpu_permits={} exceeded CPU_CAP={CPU_CAP}",
        stats.peak_cpu_permits
    );
    assert_eq!(stats.active_cpu_permits, 0);
    assert_eq!(stats.cpu_rejections, 0);

    // Hold all CPU permits across distinct OS threads (since same-thread
    // acquisitions are reentrant) and verify both explicit cancellation and
    // deadline expiry wake cleanly from the waiter queue without mutating state.
    let main_holder = admission.admit_cpu(None).unwrap();
    let (release_tx, release_rx) = std::sync::mpsc::channel::<()>();
    let (ready_tx, ready_rx) = std::sync::mpsc::channel::<()>();
    let helper_admission = Arc::clone(&admission);
    let helper_holder = std::thread::spawn(move || {
        let _permit = helper_admission.admit_cpu(None).unwrap();
        ready_tx.send(()).unwrap();
        let _ = release_rx.recv();
    });
    ready_rx.recv().unwrap();
    assert_eq!(admission.stats().active_cpu_permits, CPU_CAP);

    let session = ReasonerSession::from_ontology(ontology)
        .unwrap()
        .with_process_admission(Arc::clone(&admission));

    let explicit_token = CancellationToken::new();
    let worker_token = explicit_token.clone();
    let worker_session = session.clone();
    let cancellable = std::thread::spawn(move || {
        worker_session.classify_with_threads_and_cancel(2, &worker_token)
    });
    let wait_until = Instant::now() + Duration::from_secs(2);
    while admission.stats().cpu_waiting_requests < 1 {
        assert!(Instant::now() < wait_until);
        std::thread::yield_now();
    }
    explicit_token.cancel();
    assert!(matches!(
        cancellable.join().unwrap(),
        Err(ReasonerError::Cancelled)
    ));
    assert_eq!(
        explicit_token.cancellation_reason(),
        Some(CancellationReason::Explicit)
    );

    let deadline_token =
        CancellationToken::with_deadline(Instant::now() + Duration::from_millis(10));
    let deadline_session = session.clone();
    let deadline_clone = deadline_token.clone();
    let timed = std::thread::spawn(move || {
        deadline_session.realize_with_threads_and_cancel(2, &deadline_clone)
    });
    assert!(matches!(
        timed.join().unwrap(),
        Err(ReasonerError::Cancelled)
    ));
    assert_eq!(
        deadline_token.cancellation_reason(),
        Some(CancellationReason::DeadlineExceeded)
    );

    drop(main_holder);
    let _ = release_tx.send(());
    helper_holder.join().unwrap();
    // Once capacity is released, the session succeeds immediately.
    let recovered = session.classify_with_threads(2).unwrap();
    assert_eq!(
        recovered.direct_subsumptions,
        expected_hierarchy.direct_subsumptions
    );
    assert_eq!(admission.stats().active_cpu_permits, 0);
}

#[test]
fn unified_memory_pool_reclaims_session_caches_and_native_reservations_under_pressure() {
    // Tight 300 MiB ceiling: a single 256 MiB native PicoSAT reservation fits,
    // and session caches fit, but a second 256 MiB reservation requires
    // reclaiming idle retained memory from the first session.
    let cap_bytes = 300 * 1024 * 1024;
    let policy =
        ProcessAdmissionPolicy::new(4, cap_bytes).with_wait_timeout(Duration::from_millis(200));
    let admission = ProcessAdmission::new(policy);

    let session_a = ReasonerSession::from_ontology(build_expressive_sroiq_ontology(6))
        .unwrap()
        .with_process_admission(Arc::clone(&admission));
    let _ = session_a.classify_with_threads(2).unwrap();
    let c0 = sroiq_syntax::ConceptName::from_raw(0);
    let c1 = sroiq_syntax::ConceptName::from_raw(1);
    assert_eq!(
        session_a.is_satisfiable(&Concept::named(c0)).unwrap(),
        SatisfiabilityResult::Satisfiable
    );
    let _ = session_a.is_named_subsumed_by(c0, c1).unwrap();
    assert!(session_a.satisfiability_cache_stats().entries > 0);
    assert!(session_a.subsumption_cache_stats().entries > 0);
    let after_a = admission.stats();
    assert!(
        after_a.peak_reserved_bytes > 0 && after_a.peak_reserved_bytes <= cap_bytes,
        "unexpected stats after session A: {after_a:?}"
    );
    assert!(after_a.rust_reserved_bytes > 0);

    // Reserve nearly the entire budget in the Native domain (leaving only 64 B,
    // smaller than one cached entry); `ProcessAdmission` must evict session A's
    // retained Rust caches and any idle native solvers so the reservation
    // succeeds without exceeding `cap_bytes`.
    let big_native = admission
        .reserve_memory(AllocationDomain::Native, cap_bytes - 64, None)
        .unwrap();
    let during_native = admission.stats();
    assert!(during_native.reserved_bytes <= cap_bytes);
    assert!(during_native.idle_reclaimed >= 1);
    assert_eq!(session_a.satisfiability_cache_stats().entries, 0);
    assert_eq!(session_a.subsumption_cache_stats().entries, 0);

    // While `big_native` holds `cap_bytes - 4_096`, a new Rust session requiring
    // more than 4_096 bytes cannot fit and must report `IncompleteReasoning`
    // rather than exceeding `cap_bytes`.
    let session_b = ReasonerSession::from_ontology(build_el_ontology())
        .unwrap()
        .with_process_admission(Arc::clone(&admission));
    let fast_reject_policy =
        ProcessAdmissionPolicy::new(4, 2_048).with_wait_timeout(Duration::ZERO);
    let tight_b = session_b
        .clone()
        .with_process_admission(ProcessAdmission::new(fast_reject_policy));
    assert!(matches!(
        tight_b.classify(),
        Err(ReasonerError::IncompleteReasoning)
    ));

    drop(big_native);
    // After releasing the large native reservation, `session_b` succeeds cleanly.
    let h_b = session_b.classify().unwrap();
    assert_eq!(h_b.direct_subsumptions.len(), 1);
    assert!(admission.stats().peak_reserved_bytes <= cap_bytes);
}

#[test]
fn requested_threads_above_cpu_cap_do_not_self_starve() {
    let ontology = build_expressive_sroiq_ontology(8);
    let admission = ProcessAdmission::new(
        ProcessAdmissionPolicy::new(2, 1024 * 1024 * 1024)
            .with_wait_timeout(Duration::from_millis(1)),
    );
    let session = ReasonerSession::from_ontology(ontology)
        .unwrap()
        .with_process_admission(Arc::clone(&admission));
    let _h = session.classify_with_threads(4).unwrap();
    let _r = session.realize_with_threads(4).unwrap();
    let stats = admission.stats();
    assert!(stats.peak_cpu_permits <= 2);
    assert_eq!(stats.cpu_rejections, 0);
}
