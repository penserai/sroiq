use super::*;
use crate::finite_model::{CandidateLimits, Phase};
use sroiq_syntax::{Axiom, Concept, ConceptName};
use std::sync::{Barrier, mpsc};

fn wait_for_process_waiters(process: &Admission, expected: usize) {
    let deadline = Instant::now() + Duration::from_secs(2);
    loop {
        let actual = process
            .usage
            .lock()
            .unwrap_or_else(|p| p.into_inner())
            .waiters
            .len();
        if actual == expected {
            return;
        }
        assert!(
            Instant::now() < deadline,
            "expected {expected} queued waiters, observed {actual}"
        );
        std::thread::yield_now();
    }
}

fn fixture() -> (Arc<Ontology>, Arc<PreparedCandidate>, ConceptName) {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:A");
    let b = o.interner_mut().intern_concept("urn:B");
    let i = o.interner_mut().intern_individual("urn:i");
    o.add_axiom(Axiom::ClassAssertion(
        Concept::Or(vec![Concept::Named(a), Concept::Named(b)]),
        i,
    ));
    let source = Arc::new(o);
    let l = CandidateLimits::default();
    let base = PreparedCandidate::prepare(Arc::clone(&source), &l, None).unwrap();
    let m = base.find_model(&source, &l, None).unwrap();
    let p = PreparedCandidate::prepare_with_fresh_objects(Arc::clone(&source), 1, &l, None)
        .unwrap()
        .specialize_prefix(&m, &l, None)
        .unwrap();
    (source, Arc::new(p), a)
}

#[test]
fn process_configuration_uses_documented_defaults_for_missing_or_malformed_values() {
    let defaults = configured_process_limits(|_| None);
    assert_eq!(
        defaults,
        (
            DEFAULT_PROCESS_OWNERS,
            DEFAULT_PROCESS_BYTES,
            Duration::from_millis(DEFAULT_PROCESS_WAIT_MS),
        )
    );
    assert_eq!(
        configured_process_limits(|_| Some("not-a-number".to_owned())),
        defaults
    );
}

#[test]
fn process_configuration_preserves_zero_disable_values() {
    assert_eq!(
        configured_process_limits(|_| Some("0".to_owned())),
        (0, 0, Duration::ZERO)
    );
}

#[test]
fn process_configuration_clamps_every_external_limit() {
    let (owners, bytes, wait) = configured_process_limits(|name| {
        Some(match name {
            "SROIQ_NATIVE_PROCESS_OWNERS" => usize::MAX.to_string(),
            _ => u64::MAX.to_string(),
        })
    });
    assert_eq!(owners, MAX_PROCESS_OWNERS);
    assert_eq!(
        u64::try_from(bytes).unwrap_or(u64::MAX),
        MAX_PROCESS_BYTES_U64
    );
    assert_eq!(wait, Duration::from_millis(MAX_PROCESS_WAIT_MS));
}

#[test]
fn owner_cap_includes_idle_leased_fallback_and_overlapping_generations() {
    let (source, program, a) = fixture();
    let l = CandidateLimits::default();
    let pool = NativePool::default();
    pool.install(0, Some(Arc::clone(&program)));
    pool.witness(
        0,
        &program,
        &source,
        ModelQuery::Satisfiable(&Concept::Named(a)),
        &Budget::new(&l, None),
    )
    .unwrap();
    let s = pool.snapshot();
    assert_eq!((s.owners, s.idle, s.reserved_bytes), (1, 1, l.sat_bytes));
    let (key, mut e) = pool.lease(0, &program, &Budget::new(&l, None)).unwrap();
    assert_eq!(pool.snapshot().idle, 0);
    let fallbacks: Vec<_> = (1..OWNERS)
        .map(|_| pool.admit(l.sat_bytes).unwrap())
        .collect();
    assert_eq!(pool.snapshot().owners, OWNERS);
    assert_eq!(pool.admit(1).unwrap_err(), CandidateMiss::SolverUnknown);
    assert!(pool.reset() > 0);
    assert_eq!(pool.snapshot().owners, OWNERS);
    let budget = Budget::new(&l, None);
    e.witness(
        &source,
        ModelQuery::Satisfiable(&Concept::Named(a)),
        &budget,
    )
    .0
    .unwrap();
    pool.recycle(key, e);
    assert_eq!(pool.snapshot().owners, OWNERS - 1);
    assert_eq!(pool.snapshot().idle, 0);
    drop(fallbacks);
    assert_eq!(pool.snapshot().owners, 0);
    assert_eq!(pool.admit(BYTES + 1).unwrap_err(), CandidateMiss::Budget);
    let one = pool.admit(BYTES - 1).unwrap();
    assert_eq!(pool.admit(2).unwrap_err(), CandidateMiss::SolverUnknown);
    drop(one);
}

#[test]
fn independent_pools_share_bounded_process_admission_under_contention() {
    const WORKERS: usize = 12;
    const PROCESS_CAP: usize = 3;
    let process = Arc::new(Admission::new(PROCESS_CAP, 3 * (BYTES / 4)));
    let start = Arc::new(Barrier::new(WORKERS + 1));
    let release = Arc::new(Barrier::new(WORKERS + 1));
    let (send, receive) = mpsc::channel();
    let mut workers = Vec::new();
    for _ in 0..WORKERS {
        let pool = NativePool::with_process_admission(Arc::clone(&process));
        assert!(!pool.shares_admission(&NativePool::default()));
        let start = Arc::clone(&start);
        let release = Arc::clone(&release);
        let send = send.clone();
        workers.push(std::thread::spawn(move || {
            start.wait();
            let ticket = pool.admit_stateless(BYTES / 4, false);
            send.send((ticket.is_ok(), pool.snapshot())).unwrap();
            release.wait();
            drop(ticket);
            pool.snapshot()
        }));
    }
    drop(send);
    start.wait();
    let snapshots: Vec<_> = (0..WORKERS).map(|_| receive.recv().unwrap()).collect();
    assert_eq!(snapshots.iter().filter(|(ok, _)| *ok).count(), PROCESS_CAP);
    assert!(snapshots.iter().all(|(_, stats)| {
        stats.process_owners <= PROCESS_CAP
            && stats.process_reserved_bytes <= 3 * (BYTES / 4)
            && stats.owners <= 1
    }));
    assert_eq!(
        process.usage.lock().unwrap().owners,
        PROCESS_CAP,
        "successful tickets remain live until the release barrier"
    );
    release.wait();
    for worker in workers {
        let stats = worker.join().unwrap();
        assert_eq!((stats.owners, stats.reserved_bytes), (0, 0));
    }
    let usage = process.usage.lock().unwrap();
    assert_eq!((usage.owners, usage.bytes), (0, 0));
    assert_eq!(
        (usage.peak_owners, usage.peak_bytes),
        (PROCESS_CAP, 3 * (BYTES / 4))
    );
}

#[test]
fn process_waiters_are_admitted_in_fifo_order_without_exceeding_the_cap() {
    const WAITERS: usize = 3;
    let process = Arc::new(Admission::with_wait(1, 1, Duration::from_secs(2)));
    let holder = admit_process_with(Arc::clone(&process), 1).unwrap();
    let (acquired_send, acquired_receive) = mpsc::channel();
    let mut releases = Vec::new();
    let mut workers = Vec::new();

    for id in 0..WAITERS {
        let worker_process = Arc::clone(&process);
        let acquired_send = acquired_send.clone();
        let (release_send, release_receive) = mpsc::channel();
        releases.push(release_send);
        workers.push(std::thread::spawn(move || {
            let limits = CandidateLimits {
                sat_bytes: 1,
                time: Duration::from_secs(5),
                ..CandidateLimits::default()
            };
            let budget = Budget::new(&limits, None);
            let ticket = admit_process_with_budget(worker_process, 1, &budget).unwrap();
            acquired_send.send(id).unwrap();
            release_receive.recv().unwrap();
            drop(ticket);
        }));
        wait_for_process_waiters(&process, id + 1);
    }
    drop(acquired_send);

    drop(holder);
    for (expected, release) in releases.into_iter().enumerate() {
        assert_eq!(
            acquired_receive
                .recv_timeout(Duration::from_secs(2))
                .unwrap(),
            expected
        );
        assert_eq!(process.usage.lock().unwrap().owners, 1);
        release.send(()).unwrap();
    }
    for worker in workers {
        worker.join().unwrap();
    }
    let usage = process.usage.lock().unwrap();
    assert_eq!((usage.owners, usage.bytes, usage.waiters.len()), (0, 0, 0));
    assert_eq!(
        (usage.queued, usage.wait_admitted),
        (WAITERS as u64, WAITERS as u64)
    );
    assert_eq!((usage.wait_timed_out, usage.busy), (0, 0));
    assert!(usage.wait_ns > 0);
}

#[test]
fn cancelled_fifo_head_is_removed_and_wakes_the_next_request() {
    let process = Arc::new(Admission::with_wait(1, 1, Duration::from_secs(2)));
    let holder = admit_process_with(Arc::clone(&process), 1).unwrap();
    let cancel = crate::CancellationToken::new();
    let (send, receive) = mpsc::channel();

    let head = {
        let process = Arc::clone(&process);
        let cancel = cancel.clone();
        let send = send.clone();
        std::thread::spawn(move || {
            let limits = CandidateLimits {
                sat_bytes: 1,
                time: Duration::from_secs(5),
                ..CandidateLimits::default()
            };
            let budget = Budget::new(&limits, Some(&cancel));
            send.send((0, admit_process_with_budget(process, 1, &budget).map(drop)))
                .unwrap();
        })
    };
    wait_for_process_waiters(&process, 1);
    let follower = {
        let process = Arc::clone(&process);
        let send = send.clone();
        std::thread::spawn(move || {
            let limits = CandidateLimits {
                sat_bytes: 1,
                time: Duration::from_secs(5),
                ..CandidateLimits::default()
            };
            let budget = Budget::new(&limits, None);
            send.send((1, admit_process_with_budget(process, 1, &budget).map(drop)))
                .unwrap();
        })
    };
    drop(send);
    wait_for_process_waiters(&process, 2);

    cancel.cancel();
    assert_eq!(
        receive.recv_timeout(Duration::from_secs(2)).unwrap(),
        (0, Err(CandidateMiss::Cancelled))
    );
    wait_for_process_waiters(&process, 1);
    drop(holder);
    assert_eq!(
        receive.recv_timeout(Duration::from_secs(2)).unwrap(),
        (1, Ok(()))
    );
    head.join().unwrap();
    follower.join().unwrap();
    let usage = process.usage.lock().unwrap();
    assert_eq!(usage.waiters.len(), 0);
    assert_eq!(
        (usage.queued, usage.wait_admitted, usage.wait_cancelled),
        (2, 1, 1)
    );
    assert_eq!((usage.owners, usage.bytes), (0, 0));
}

#[test]
fn bounded_wait_timeout_is_an_inconclusive_miss_and_leaves_no_queue_entry() {
    let process = Arc::new(Admission::with_wait(1, 1, Duration::from_millis(5)));
    let holder = admit_process_with(Arc::clone(&process), 1).unwrap();
    let limits = CandidateLimits {
        sat_bytes: 1,
        time: Duration::from_secs(1),
        ..CandidateLimits::default()
    };
    let budget = Budget::new(&limits, None);
    let started = Instant::now();
    assert_eq!(
        admit_process_with_budget(Arc::clone(&process), 1, &budget).unwrap_err(),
        CandidateMiss::SolverUnknown
    );
    assert!(started.elapsed() >= Duration::from_millis(5));
    assert!(started.elapsed() < Duration::from_secs(1));
    let usage = process.usage.lock().unwrap();
    assert_eq!(usage.waiters.len(), 0);
    assert_eq!((usage.queued, usage.wait_timed_out, usage.busy), (1, 1, 1));
    drop(usage);
    drop(holder);
}

#[test]
fn caller_budget_expiry_removes_waiter_without_counting_process_busy() {
    let process = Arc::new(Admission::with_wait(1, 1, Duration::from_secs(1)));
    let holder = admit_process_with(Arc::clone(&process), 1).unwrap();
    let limits = CandidateLimits {
        sat_bytes: 1,
        time: Duration::from_millis(3),
        ..CandidateLimits::default()
    };
    let budget = Budget::new(&limits, None);
    assert_eq!(
        admit_process_with_budget(Arc::clone(&process), 1, &budget).unwrap_err(),
        CandidateMiss::Budget
    );
    let usage = process.usage.lock().unwrap();
    assert_eq!(usage.waiters.len(), 0);
    assert_eq!(
        (
            usage.queued,
            usage.wait_budget_exhausted,
            usage.wait_timed_out,
            usage.busy,
        ),
        (1, 1, 0, 0)
    );
    drop(usage);
    drop(holder);
}

#[test]
fn process_wait_queue_has_a_hard_request_bound() {
    let process = Arc::new(Admission::with_wait(1, 1, Duration::from_secs(1)));
    let holder = admit_process_with(Arc::clone(&process), 1).unwrap();
    {
        let mut usage = process.usage.lock().unwrap();
        usage.waiters.extend(0..MAX_PROCESS_WAITERS as u64);
        usage.next_waiter = MAX_PROCESS_WAITERS as u64;
    }
    let limits = CandidateLimits {
        sat_bytes: 1,
        time: Duration::from_secs(1),
        ..CandidateLimits::default()
    };
    let budget = Budget::new(&limits, None);
    assert_eq!(
        admit_process_with_budget(Arc::clone(&process), 1, &budget).unwrap_err(),
        CandidateMiss::SolverUnknown
    );
    let mut usage = process.usage.lock().unwrap();
    assert_eq!(usage.waiters.len(), MAX_PROCESS_WAITERS);
    assert_eq!((usage.wait_queue_full, usage.busy), (1, 1));
    usage.waiters.clear();
    process.note_change(&mut usage);
    drop(usage);
    process.available.notify_all();
    drop(holder);
}

#[test]
fn lineage_exhaustion_never_occupies_the_process_wait_queue() {
    let process = Arc::new(Admission::with_wait(8, BYTES, Duration::from_secs(1)));
    let pool = NativePool::with_process_admission(Arc::clone(&process));
    let first = pool.admit(BYTES / 2).unwrap();
    let second = pool.admit(BYTES / 2).unwrap();
    let limits = CandidateLimits {
        sat_bytes: 1,
        time: Duration::from_secs(1),
        ..CandidateLimits::default()
    };
    let budget = Budget::new(&limits, None);
    assert_eq!(
        pool.admit_stateless_with_budget(1, false, &budget)
            .unwrap_err(),
        CandidateMiss::SolverUnknown
    );
    let usage = process.usage.lock().unwrap();
    assert_eq!((usage.waiters.len(), usage.queued), (0, 0));
    assert_eq!(usage.busy, 0);
    drop(usage);
    drop(first);
    drop(second);
}

#[test]
fn retained_lineage_waits_for_recycled_owner_instead_of_reporting_unknown() {
    let (source, program, a) = fixture();
    let pool = Arc::new(NativePool::default());
    pool.install(0, Some(Arc::clone(&program)));
    let limits = CandidateLimits {
        time: Duration::from_secs(2),
        ..CandidateLimits::default()
    };
    let mut leases: Vec<_> = (0..OWNERS)
        .map(|_| {
            pool.lease(0, &program, &Budget::new(&limits, None))
                .unwrap()
        })
        .collect();
    let (first_key, first) = leases.pop().unwrap();
    let (send, receive) = mpsc::channel();
    let worker = {
        let pool = Arc::clone(&pool);
        let program = Arc::clone(&program);
        let source = Arc::clone(&source);
        std::thread::spawn(move || {
            let limits = CandidateLimits {
                time: Duration::from_secs(2),
                ..CandidateLimits::default()
            };
            let budget = Budget::new(&limits, None);
            let result = pool
                .lease(0, &program, &budget)
                .and_then(|(key, mut execution)| {
                    execution
                        .witness(
                            &source,
                            ModelQuery::Satisfiable(&Concept::Named(a)),
                            &budget,
                        )
                        .0?;
                    pool.recycle(key, execution);
                    Ok(())
                });
            send.send(result).unwrap();
        })
    };
    assert_eq!(
        receive.recv_timeout(Duration::from_millis(20)),
        Err(mpsc::RecvTimeoutError::Timeout)
    );
    pool.recycle(first_key, first);
    assert_eq!(
        receive.recv_timeout(Duration::from_secs(2)).unwrap(),
        Ok(())
    );
    worker.join().unwrap();
    for (key, execution) in leases {
        pool.recycle(key, execution);
    }
    assert_eq!(
        (pool.snapshot().owners, pool.snapshot().idle),
        (OWNERS, OWNERS)
    );
}

#[test]
fn retained_lineage_wait_observes_cancellation_without_leaking_owners() {
    let (_, program, _) = fixture();
    let pool = Arc::new(NativePool::default());
    pool.install(0, Some(Arc::clone(&program)));
    let limits = CandidateLimits::default();
    let mut leases: Vec<_> = (0..OWNERS)
        .map(|_| {
            pool.lease(0, &program, &Budget::new(&limits, None))
                .unwrap()
        })
        .collect();
    let cancel = crate::CancellationToken::new();
    let worker = {
        let pool = Arc::clone(&pool);
        let program = Arc::clone(&program);
        let cancel = cancel.clone();
        std::thread::spawn(move || {
            let limits = CandidateLimits {
                time: Duration::from_secs(2),
                ..CandidateLimits::default()
            };
            pool.lease(0, &program, &Budget::new(&limits, Some(&cancel)))
                .map(drop)
        })
    };
    std::thread::sleep(Duration::from_millis(10));
    cancel.cancel();
    assert_eq!(worker.join().unwrap(), Err(CandidateMiss::Cancelled));
    assert_eq!((pool.snapshot().owners, pool.snapshot().idle), (OWNERS, 0));
    for (key, execution) in leases.drain(..) {
        pool.recycle(key, execution);
    }
    assert_eq!(
        (pool.snapshot().owners, pool.snapshot().idle),
        (OWNERS, OWNERS)
    );
}

#[test]
fn session_waiter_uses_released_process_capacity_without_crossing_lineage_caps() {
    let process = Arc::new(Admission::with_wait(1, 7, Duration::from_secs(2)));
    let holder_pool = NativePool::with_process_admission(Arc::clone(&process));
    let waiting_pool = NativePool::with_process_admission(Arc::clone(&process));
    let holder = holder_pool.admit(7).unwrap();
    let worker = std::thread::spawn(move || {
        let limits = CandidateLimits {
            sat_bytes: 7,
            time: Duration::from_secs(5),
            ..CandidateLimits::default()
        };
        let budget = Budget::new(&limits, None);
        let ticket = waiting_pool
            .admit_stateless_with_budget(7, false, &budget)
            .unwrap();
        let stats = waiting_pool.snapshot();
        drop(ticket);
        stats
    });
    wait_for_process_waiters(&process, 1);
    drop(holder);
    let stats = worker.join().unwrap();
    assert_eq!((stats.owners, stats.process_owners), (1, 1));
    assert_eq!(
        (stats.process_wait_limit_ms, stats.process_waiter_limit),
        (2_000, MAX_PROCESS_WAITERS)
    );
    let usage = process.usage.lock().unwrap();
    assert_eq!((usage.owners, usage.bytes, usage.waiters.len()), (0, 0, 0));
    assert_eq!((usage.queued, usage.wait_admitted), (1, 1));
}

#[test]
fn queue_fairness_does_not_discard_an_unneeded_idle_lineage_owner() {
    let (source, program, a) = fixture();
    let limits = CandidateLimits {
        time: Duration::from_secs(5),
        ..CandidateLimits::default()
    };
    let unit = limits.sat_bytes;
    let process = Arc::new(Admission::with_wait(3, 10 * unit, Duration::from_secs(2)));
    let cached = Arc::new(NativePool::with_process_admission(Arc::clone(&process)));
    cached.install(0, Some(Arc::clone(&program)));
    cached
        .witness(
            0,
            &program,
            &source,
            ModelQuery::Satisfiable(&Concept::Named(a)),
            &Budget::new(&limits, None),
        )
        .unwrap();
    assert_eq!(cached.snapshot().idle, 1);
    // Isolate the local-lineage eviction path. Cross-pool reclamation is
    // covered separately and would otherwise consume this owner first.
    process.idle_pools.lock().unwrap().clear();

    let holder = admit_process_with(Arc::clone(&process), 5 * unit).unwrap();
    let (head_acquired_send, head_acquired_receive) = mpsc::channel();
    let (head_release_send, head_release_receive) = mpsc::channel();
    let head = {
        let process = Arc::clone(&process);
        std::thread::spawn(move || {
            let head_limits = CandidateLimits {
                sat_bytes: 5 * unit,
                time: Duration::from_secs(5),
                ..CandidateLimits::default()
            };
            let budget = Budget::new(&head_limits, None);
            let ticket = admit_process_with_budget(process, 5 * unit, &budget).unwrap();
            head_acquired_send.send(()).unwrap();
            head_release_receive.recv().unwrap();
            drop(ticket);
        })
    };
    wait_for_process_waiters(&process, 1);

    let (follower_send, follower_receive) = mpsc::channel();
    let follower = {
        let cached = Arc::clone(&cached);
        std::thread::spawn(move || {
            let budget = Budget::new(&limits, None);
            let ticket = cached
                .admit_stateless_with_budget(unit, true, &budget)
                .unwrap();
            follower_send.send(cached.snapshot()).unwrap();
            drop(ticket);
        })
    };
    wait_for_process_waiters(&process, 2);
    assert_eq!(cached.snapshot().idle, 1);

    drop(holder);
    head_acquired_receive
        .recv_timeout(Duration::from_secs(2))
        .unwrap();
    let follower_stats = follower_receive
        .recv_timeout(Duration::from_secs(2))
        .unwrap();
    assert_eq!(follower_stats.idle, 1);
    head_release_send.send(()).unwrap();
    head.join().unwrap();
    follower.join().unwrap();
    assert_eq!(cached.release_idle(), 1);
    let usage = process.usage.lock().unwrap();
    assert_eq!((usage.owners, usage.bytes, usage.waiters.len()), (0, 0, 0));
    assert_eq!((usage.queued, usage.wait_admitted), (2, 2));
}

#[test]
fn fifo_head_reclaims_owner_that_becomes_idle_after_it_queued() {
    let (_, program, _) = fixture();
    let limits = CandidateLimits {
        sat_bytes: 7,
        time: Duration::from_secs(5),
        ..CandidateLimits::default()
    };
    let process = Arc::new(Admission::with_wait(1, 7, Duration::from_secs(2)));
    let pool = NativePool::with_process_admission(Arc::clone(&process));
    pool.install(0, Some(Arc::clone(&program)));
    let (key, active) = pool
        .lease(0, &program, &Budget::new(&limits, None))
        .unwrap();
    let (send, receive) = mpsc::channel();
    let waiter = {
        let process = Arc::clone(&process);
        let waiter_limits = limits.clone();
        std::thread::spawn(move || {
            let budget = Budget::new(&waiter_limits, None);
            let ticket = admit_process_with_budget(process, 7, &budget);
            send.send(ticket.map(drop)).unwrap();
        })
    };
    wait_for_process_waiters(&process, 1);

    pool.recycle(key, active);
    // The queued FIFO waiter may immediately wake and reclaim the newly-idle
    // owner between `recycle` and `snapshot`, so the owner is either still idle
    // or already evicted by that waiter.
    let mid = pool.snapshot();
    assert_eq!((mid.idle as u64) + mid.process_idle_evicted, 1);
    assert_eq!(
        receive.recv_timeout(Duration::from_secs(2)).unwrap(),
        Ok(())
    );
    waiter.join().unwrap();
    let stats = pool.snapshot();
    assert_eq!(
        (
            stats.idle,
            stats.process_owners,
            stats.process_idle_evicted,
            stats.process_wait_admitted,
        ),
        (0, 0, 1, 1)
    );
}

#[test]
fn process_byte_limit_rejects_before_reserving_either_authority() {
    let process = Arc::new(Admission::new(4, 7));
    let left = NativePool::with_process_admission(Arc::clone(&process));
    let right = NativePool::with_process_admission(Arc::clone(&process));
    assert!(left.shares_process_admission(&right));
    assert!(!left.shares_admission(&right));
    assert_eq!(left.admit(8).unwrap_err(), CandidateMiss::Budget);
    assert_eq!(
        (left.snapshot().owners, left.snapshot().process_owners),
        (0, 0)
    );
    let ticket = left.admit(7).unwrap();
    assert_eq!(right.admit(1).unwrap_err(), CandidateMiss::SolverUnknown);
    assert_eq!(
        (
            right.snapshot().owners,
            right.snapshot().process_owners,
            right.snapshot().process_reserved_bytes,
            right.snapshot().process_busy,
        ),
        (0, 1, 7, 1)
    );
    drop(ticket);
    let ticket = right.admit(1).unwrap();
    drop(ticket);
    assert_eq!(
        (
            left.snapshot().process_owners,
            left.snapshot().process_reserved_bytes,
            left.snapshot().process_peak_owners,
            left.snapshot().process_peak_reserved_bytes,
            left.snapshot().process_owner_limit,
            left.snapshot().process_byte_limit,
        ),
        (0, 0, 1, 7, 4, 7)
    );
}

#[test]
fn direct_and_session_solves_compete_for_the_same_process_authority() {
    let process = Arc::new(Admission::new(1, 7));
    let pool = NativePool::with_process_admission(Arc::clone(&process));
    let direct = admit_process_with(Arc::clone(&process), 7).unwrap();
    assert_eq!(pool.admit(1).unwrap_err(), CandidateMiss::SolverUnknown);
    assert_eq!(pool.snapshot().process_busy, 1);
    drop(direct);
    let session = pool.admit(7).unwrap();
    assert_eq!(
        admit_process_with(process, 1).unwrap_err(),
        CandidateMiss::SolverUnknown
    );
    assert_eq!(pool.snapshot().process_busy, 2);
    drop(session);
    assert_eq!(
        (
            pool.snapshot().process_owners,
            pool.snapshot().process_reserved_bytes,
        ),
        (0, 0)
    );
}

#[test]
fn independent_session_reclaims_retained_idle_owner_before_busy_miss() {
    let (source, program, a) = fixture();
    let limits = CandidateLimits::default();
    let process = Arc::new(Admission::new(1, limits.sat_bytes));
    let retained = NativePool::with_process_admission(Arc::clone(&process));
    let contender = NativePool::with_process_admission(process);
    retained.install(0, Some(Arc::clone(&program)));
    retained
        .witness(
            0,
            &program,
            &source,
            ModelQuery::Satisfiable(&Concept::Named(a)),
            &Budget::new(&limits, None),
        )
        .unwrap();
    assert_eq!(
        (retained.snapshot().owners, retained.snapshot().idle),
        (1, 1)
    );

    let ticket = contender.admit(limits.sat_bytes).unwrap();
    let retained_stats = retained.snapshot();
    assert_eq!(
        (
            retained_stats.owners,
            retained_stats.idle,
            retained_stats.evicted,
            retained_stats.process_idle_evicted,
            retained_stats.process_busy,
        ),
        (0, 0, 1, 1, 0)
    );
    assert_eq!(
        (
            contender.snapshot().owners,
            contender.snapshot().process_owners,
        ),
        (1, 1)
    );
    drop(ticket);
    assert_eq!(contender.snapshot().process_owners, 0);
}

#[test]
fn idle_registry_prunes_dead_session_entries_during_churn() {
    let process = Arc::new(Admission::new(2, BYTES));
    for _ in 0..128 {
        drop(NativePool::with_process_admission(Arc::clone(&process)));
    }
    let survivor = NativePool::with_process_admission(Arc::clone(&process));
    assert_eq!(process.idle_pools.lock().unwrap().len(), 1);
    drop(survivor);
    let contender = NativePool::with_process_admission(Arc::clone(&process));
    assert_eq!(process.idle_pools.lock().unwrap().len(), 1);
    drop(contender);
}

#[test]
fn concurrent_contenders_reclaim_only_idle_owners_and_preserve_exact_cap() {
    const PROCESS_CAP: usize = 3;
    const CONTENDERS: usize = 12;
    let (source, program, a) = fixture();
    let limits = CandidateLimits::default();
    let process = Arc::new(Admission::new(PROCESS_CAP, PROCESS_CAP * limits.sat_bytes));
    let retained: Vec<_> = (0..PROCESS_CAP)
        .map(|_| {
            let pool = NativePool::with_process_admission(Arc::clone(&process));
            pool.install(0, Some(Arc::clone(&program)));
            pool.witness(
                0,
                &program,
                &source,
                ModelQuery::Satisfiable(&Concept::Named(a)),
                &Budget::new(&limits, None),
            )
            .unwrap();
            pool
        })
        .collect();
    assert_eq!(process.usage.lock().unwrap().owners, PROCESS_CAP);

    let start = Arc::new(Barrier::new(CONTENDERS + 1));
    let release = Arc::new(Barrier::new(CONTENDERS + 1));
    let (send, receive) = mpsc::channel();
    let mut workers = Vec::new();
    for _ in 0..CONTENDERS {
        let pool = NativePool::with_process_admission(Arc::clone(&process));
        let start = Arc::clone(&start);
        let release = Arc::clone(&release);
        let send = send.clone();
        let bytes = limits.sat_bytes;
        workers.push(std::thread::spawn(move || {
            start.wait();
            let ticket = pool.admit(bytes);
            send.send((ticket.is_ok(), pool.snapshot())).unwrap();
            release.wait();
            drop(ticket);
        }));
    }
    drop(send);
    start.wait();
    let snapshots: Vec<_> = (0..CONTENDERS).map(|_| receive.recv().unwrap()).collect();
    assert_eq!(
        snapshots.iter().filter(|(admitted, _)| *admitted).count(),
        PROCESS_CAP
    );
    assert!(snapshots.iter().all(|(_, stats)| {
        stats.process_owners <= PROCESS_CAP
            && stats.process_reserved_bytes <= PROCESS_CAP * limits.sat_bytes
    }));
    assert_eq!(
        retained
            .iter()
            .map(|pool| pool.snapshot().idle)
            .sum::<usize>(),
        0
    );
    assert_eq!(
        process.idle_evicted.load(Ordering::Relaxed),
        PROCESS_CAP as u64
    );
    assert_eq!(process.usage.lock().unwrap().owners, PROCESS_CAP);

    release.wait();
    for worker in workers {
        worker.join().unwrap();
    }
    let usage = process.usage.lock().unwrap();
    assert_eq!((usage.owners, usage.bytes), (0, 0));
}

#[test]
fn direct_pressure_reclaims_idle_pools_in_round_robin_order() {
    let (source, program, a) = fixture();
    let limits = CandidateLimits::default();
    let process = Arc::new(Admission::new(2, 2 * limits.sat_bytes));
    let left = NativePool::with_process_admission(Arc::clone(&process));
    let right = NativePool::with_process_admission(Arc::clone(&process));
    for pool in [&left, &right] {
        pool.install(0, Some(Arc::clone(&program)));
        pool.witness(
            0,
            &program,
            &source,
            ModelQuery::Satisfiable(&Concept::Named(a)),
            &Budget::new(&limits, None),
        )
        .unwrap();
    }
    assert_eq!((left.snapshot().idle, right.snapshot().idle), (1, 1));

    let direct = admit_process_with(Arc::clone(&process), limits.sat_bytes).unwrap();
    assert_eq!((left.snapshot().idle, right.snapshot().idle), (0, 1));
    drop(direct);
    left.witness(
        0,
        &program,
        &source,
        ModelQuery::Satisfiable(&Concept::Named(a)),
        &Budget::new(&limits, None),
    )
    .unwrap();
    assert_eq!((left.snapshot().idle, right.snapshot().idle), (1, 1));

    let direct = admit_process_with(process, limits.sat_bytes).unwrap();
    assert_eq!((left.snapshot().idle, right.snapshot().idle), (1, 0));
    assert_eq!(left.snapshot().process_idle_evicted, 2);
    assert_eq!(left.snapshot().process_busy, 0);
    drop(direct);
    left.release_idle();
    assert_eq!(left.snapshot().process_owners, 0);
}

#[test]
fn idle_eviction_and_smaller_later_limits_respect_one_admission() {
    let (source, program, a) = fixture();
    let pool = NativePool::default();
    pool.install(0, Some(Arc::clone(&program)));
    let l = CandidateLimits::default();
    for _ in 0..3 {
        pool.witness(
            0,
            &program,
            &source,
            ModelQuery::Satisfiable(&Concept::Named(a)),
            &Budget::new(&l, None),
        )
        .unwrap();
    }
    assert_eq!(pool.snapshot().reused, 2);
    let tickets: Vec<_> = (0..OWNERS)
        .map(|_| pool.admit(l.sat_bytes).unwrap())
        .collect();
    assert_eq!((pool.snapshot().owners, pool.snapshot().idle), (OWNERS, 0));
    assert_eq!(pool.snapshot().evicted, 1);
    drop(tickets);
    pool.witness(
        0,
        &program,
        &source,
        ModelQuery::Satisfiable(&Concept::Named(a)),
        &Budget::new(&l, None),
    )
    .unwrap();
    let small = CandidateLimits {
        sat_bytes: 0,
        ..l.clone()
    };
    assert_eq!(
        pool.witness(
            0,
            &program,
            &source,
            ModelQuery::Satisfiable(&Concept::Named(a)),
            &Budget::new(&small, None)
        )
        .unwrap_err(),
        CandidateMiss::Budget
    );
    // The larger idle owner was not illegally reused under the zero-byte cap.
    assert_eq!(pool.snapshot().idle, 1);
    pool.reset();
    assert_eq!(pool.snapshot().owners, 0);
}
#[test]
fn reset_and_program_replacement_reject_barrier_delayed_returns() {
    for source_reset in [false, true] {
        let (source, program, a) = fixture();
        let pool = Arc::new(NativePool::default());
        pool.install(0, Some(Arc::clone(&program)));
        let barrier = Arc::new(Barrier::new(2));
        let worker = {
            let pool = Arc::clone(&pool);
            let barrier = Arc::clone(&barrier);
            let source = Arc::clone(&source);
            let program = Arc::clone(&program);
            std::thread::spawn(move || {
                let l = CandidateLimits::default();
                let (key, mut e) = pool.lease(0, &program, &Budget::new(&l, None)).unwrap();
                barrier.wait();
                barrier.wait();
                e.witness(
                    &source,
                    ModelQuery::Satisfiable(&Concept::Named(a)),
                    &Budget::new(&l, None),
                )
                .0
                .unwrap();
                pool.recycle(key, e);
            })
        };
        barrier.wait();
        if source_reset {
            pool.reset();
        } else {
            pool.install(0, None);
        }
        barrier.wait();
        worker.join().unwrap();
        assert_eq!((pool.snapshot().owners, pool.snapshot().idle), (0, 0));
        assert_eq!(pool.snapshot().stale, 1);
    }
}
#[test]
fn exact_program_owner_and_request_budget_precede_c_work() {
    let (source, p, a) = fixture();
    let pool = NativePool::default();
    pool.install(0, Some(Arc::clone(&p)));
    let l = CandidateLimits::default();
    let other = Arc::new(p.reduce_clauses(&l, None).unwrap());
    assert_eq!(
        pool.witness(
            0,
            &other,
            &source,
            ModelQuery::Satisfiable(&Concept::Named(a)),
            &Budget::new(&l, None)
        )
        .unwrap_err(),
        CandidateMiss::Unsupported
    );
    assert_eq!(pool.snapshot().created, 0);
    let zero = CandidateLimits {
        operations: 0,
        ..l.clone()
    };
    assert!(
        pool.witness(
            0,
            &p,
            &source,
            ModelQuery::Satisfiable(&Concept::Named(a)),
            &Budget::new(&zero, None)
        )
        .is_err()
    );
    assert_eq!(pool.snapshot().owners, 0);
    let budget = Budget::new(&l, None);
    {
        let _timer = budget.phase(Phase::Overlay);
    }
    pool.witness(
        0,
        &p,
        &source,
        ModelQuery::Satisfiable(&Concept::Named(a)),
        &budget,
    )
    .unwrap();
    assert_eq!((pool.snapshot().owners, pool.snapshot().idle), (1, 1));
    pool.reset();
    assert_eq!(pool.snapshot().owners, 0);
}

#[test]
fn guarded_slot_and_private_variable_caps_rebuild_without_leaking_owners() {
    let (source, program, a) = fixture();
    let pool = NativePool::default();
    pool.install(0, Some(Arc::clone(&program)));
    let l = CandidateLimits::default();
    for _ in 0..129 {
        pool.witness(
            0,
            &program,
            &source,
            ModelQuery::Satisfiable(&Concept::Named(a)),
            &Budget::new(&l, None),
        )
        .unwrap();
    }
    assert_eq!(pool.snapshot().rebuilt, 1);
    assert_eq!((pool.snapshot().owners, pool.snapshot().idle), (1, 1));
    pool.reset();
    assert_eq!(pool.snapshot().owners, 0);
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:A");
    let b = o.interner_mut().intern_concept("urn:B");
    let individuals = (0..256)
        .map(|k| o.interner_mut().intern_individual(&format!("urn:i{k}")))
        .collect();
    o.add_axiom(Axiom::DifferentIndividuals(individuals));
    let source = Arc::new(o);
    let program = Arc::new(PreparedCandidate::prepare(Arc::clone(&source), &l, None).unwrap());
    let pool = NativePool::default();
    pool.install(0, Some(Arc::clone(&program)));
    for _ in 0..128 {
        pool.witness(
            0,
            &program,
            &source,
            ModelQuery::NotSubsumed(&Concept::Named(a), &Concept::Named(b)),
            &Budget::new(&l, None),
        )
        .unwrap();
    }
    assert_eq!(pool.snapshot().rebuilt, 1);
    assert_eq!(pool.snapshot().owners, 1);
}
#[test]
fn speculative_stateless_probes_cannot_evict_retained_learned_state() {
    let (source, program, a) = fixture();
    let pool = NativePool::default();
    pool.install(0, Some(Arc::clone(&program)));
    let l = CandidateLimits::default();
    pool.witness(
        0,
        &program,
        &source,
        ModelQuery::Satisfiable(&Concept::Named(a)),
        &Budget::new(&l, None),
    )
    .unwrap();
    let tickets: Vec<_> = (1..OWNERS)
        .map(|_| pool.admit(l.sat_bytes).unwrap())
        .collect();
    assert_eq!(
        pool.admit_stateless(l.sat_bytes, false).unwrap_err(),
        CandidateMiss::SolverUnknown
    );
    assert_eq!(
        (
            pool.snapshot().owners,
            pool.snapshot().idle,
            pool.snapshot().evicted
        ),
        (OWNERS, 1, 0)
    );
    drop(tickets);
    pool.witness(
        0,
        &program,
        &source,
        ModelQuery::Satisfiable(&Concept::Named(a)),
        &Budget::new(&l, None),
    )
    .unwrap();
    assert_eq!(pool.snapshot().reused, 1);
}

#[test]
fn exhausted_epochs_never_make_a_stale_owner_eligible_again() {
    for exhausted in 0..3 {
        let (source, program, a) = fixture();
        let pool = NativePool::default();
        pool.install(0, Some(Arc::clone(&program)));
        let limits = CandidateLimits::default();
        pool.witness(
            0,
            &program,
            &source,
            ModelQuery::Satisfiable(&Concept::Named(a)),
            &Budget::new(&limits, None),
        )
        .unwrap();
        assert_eq!(pool.snapshot().idle, 1);
        if exhausted == 0 {
            pool.state.lock().unwrap().source_epoch = Some(u64::MAX);
            pool.reset();
        } else {
            pool.state.lock().unwrap().program_epoch = u64::MAX;
            if exhausted == 1 {
                pool.install(0, None);
            } else {
                pool.release_idle();
            }
        }
        assert_eq!(pool.snapshot().owners, 0);
        for epoch in [0, u64::MAX] {
            pool.install(epoch, Some(Arc::clone(&program)));
            assert_eq!(
                pool.witness(
                    epoch,
                    &program,
                    &source,
                    ModelQuery::Satisfiable(&Concept::Named(a)),
                    &Budget::new(&limits, None)
                )
                .unwrap_err(),
                CandidateMiss::Unsupported
            );
        }
        assert_eq!(pool.snapshot().owners, 0);
    }
}

#[test]
fn releasing_idle_search_preserves_program_eligibility_and_source() {
    let (source, program, a) = fixture();
    let limits = CandidateLimits::default();
    let pool = NativePool::default();
    pool.install(0, Some(Arc::clone(&program)));
    let query = Concept::Named(a);
    pool.witness(
        0,
        &program,
        &source,
        ModelQuery::Satisfiable(&query),
        &Budget::new(&limits, None),
    )
    .unwrap();
    assert_eq!(pool.release_idle(), 1);
    let stats = pool.snapshot();
    assert_eq!((stats.owners, stats.idle, stats.reserved_bytes), (0, 0, 0));
    assert_eq!(stats.evicted, 1);
    assert_eq!(pool.state.lock().unwrap().source_epoch, Some(0));
    assert!(Arc::ptr_eq(
        pool.state.lock().unwrap().program.as_ref().unwrap(),
        &program
    ));
    pool.witness(
        0,
        &program,
        &source,
        ModelQuery::Satisfiable(&query),
        &Budget::new(&limits, None),
    )
    .unwrap();
    assert_eq!(pool.snapshot().created, 2);
    assert_eq!(pool.snapshot().idle, 1);
}

#[test]
fn releasing_idle_search_rejects_a_delayed_active_return() {
    let (source, program, a) = fixture();
    let limits = CandidateLimits::default();
    let pool = NativePool::default();
    pool.install(0, Some(Arc::clone(&program)));
    let query = Concept::Named(a);
    let (key, mut active) = pool
        .lease(0, &program, &Budget::new(&limits, None))
        .unwrap();
    assert_eq!(pool.release_idle(), 0);
    assert_eq!(pool.snapshot().owners, 1);
    active
        .witness(
            &source,
            ModelQuery::Satisfiable(&query),
            &Budget::new(&limits, None),
        )
        .0
        .unwrap();
    pool.recycle(key, active);
    assert_eq!((pool.snapshot().owners, pool.snapshot().idle), (0, 0));
    assert_eq!(pool.snapshot().stale, 1);
    pool.witness(
        0,
        &program,
        &source,
        ModelQuery::Satisfiable(&query),
        &Budget::new(&limits, None),
    )
    .unwrap();
    assert_eq!(pool.snapshot().idle, 1);
}

#[test]
fn source_forks_preserve_parent_program_and_native_eligibility() {
    let (source, program, a) = fixture();
    let (other_source, other_program, other_a) = fixture();
    let limits = CandidateLimits::default();
    let parent = NativePool::default();
    parent.install(0, Some(Arc::clone(&program)));
    parent
        .witness(
            0,
            &program,
            &source,
            ModelQuery::Satisfiable(&Concept::Named(a)),
            &Budget::new(&limits, None),
        )
        .unwrap();
    let child = parent.fork_source();
    let child_epoch = child.reset();
    assert!(parent.shares_admission(&child));
    assert_eq!(parent.state.lock().unwrap().source_epoch, Some(0));
    assert!(Arc::ptr_eq(
        parent.state.lock().unwrap().program.as_ref().unwrap(),
        &program
    ));
    assert_eq!(parent.snapshot().idle, 0);
    child.install(child_epoch, Some(Arc::clone(&other_program)));
    child
        .witness(
            child_epoch,
            &other_program,
            &other_source,
            ModelQuery::Satisfiable(&Concept::Named(other_a)),
            &Budget::new(&limits, None),
        )
        .unwrap();
    for _ in 0..3 {
        parent
            .witness(
                0,
                &program,
                &source,
                ModelQuery::Satisfiable(&Concept::Named(a)),
                &Budget::new(&limits, None),
            )
            .unwrap();
    }
    assert_eq!(parent.snapshot().stale, 0);
    assert_eq!(parent.snapshot().reused, 2);
    assert_eq!(parent.snapshot().owners, 2);
    assert_eq!(child.snapshot().owners, 2);
    assert_eq!(parent.snapshot().idle, 1);
    assert_eq!(child.snapshot().idle, 1);
    assert_eq!(
        child
            .witness(
                child_epoch,
                &program,
                &source,
                ModelQuery::Satisfiable(&Concept::Named(a)),
                &Budget::new(&limits, None)
            )
            .unwrap_err(),
        CandidateMiss::Unsupported
    );
    drop(child);
    assert_eq!(parent.snapshot().owners, 1);
    parent.release_idle();
    assert_eq!(parent.snapshot().reserved_bytes, 0);
}

#[test]
fn source_fork_caps_include_parent_active_leases_and_stateless_fallbacks() {
    let (source, program, a) = fixture();
    let limits = CandidateLimits::default();
    let parent = NativePool::default();
    parent.install(0, Some(Arc::clone(&program)));
    let (key, mut active) = parent
        .lease(0, &program, &Budget::new(&limits, None))
        .unwrap();
    let fallbacks: Vec<_> = (1..OWNERS)
        .map(|_| parent.admit(limits.sat_bytes).unwrap())
        .collect();
    let child = parent.fork_source();
    let epoch = child.reset();
    child.install(epoch, Some(Arc::clone(&program)));
    assert_eq!(
        child.admit(limits.sat_bytes).unwrap_err(),
        CandidateMiss::SolverUnknown
    );
    assert_eq!(child.snapshot().owners, OWNERS);
    assert!(child.snapshot().reserved_bytes <= BYTES);
    drop(fallbacks);
    child
        .witness(
            epoch,
            &program,
            &source,
            ModelQuery::Satisfiable(&Concept::Named(a)),
            &Budget::new(&limits, None),
        )
        .unwrap();
    assert_eq!(parent.snapshot().owners, 2);
    active
        .witness(
            &source,
            ModelQuery::Satisfiable(&Concept::Named(a)),
            &Budget::new(&limits, None),
        )
        .0
        .unwrap();
    parent.recycle(key, active);
    assert_eq!(parent.snapshot().owners, 1);
    assert_eq!(parent.snapshot().idle, 0);
    assert_eq!(parent.snapshot().stale, 1); // delayed parent lease was deliberately retired
    parent
        .witness(
            0,
            &program,
            &source,
            ModelQuery::Satisfiable(&Concept::Named(a)),
            &Budget::new(&limits, None),
        )
        .unwrap();
    assert_eq!(parent.snapshot().owners, 2);
    child.release_idle();
    parent.release_idle();
    assert_eq!(parent.snapshot().owners, 0);
}

#[test]
fn nested_source_forks_share_one_admission_without_sharing_state() {
    let parent = NativePool::default();
    let child = parent.fork_source();
    let grandchild = child.fork_source();
    assert!(parent.shares_admission(&grandchild));
    let a = parent.admit(BYTES / 2).unwrap();
    let b = child.admit(BYTES / 2).unwrap();
    assert_eq!(
        grandchild.admit(1).unwrap_err(),
        CandidateMiss::SolverUnknown
    );
    assert_eq!(grandchild.snapshot().owners, 2);
    drop(b);
    let c = grandchild.admit(BYTES / 2).unwrap();
    assert_eq!(parent.snapshot().reserved_bytes, BYTES);
    drop(a);
    drop(c);
    assert_eq!(child.snapshot().reserved_bytes, 0);
}

#[test]
fn source_forks_preserve_checked_epoch_exhaustion() {
    for program_exhausted in [false, true] {
        let parent = NativePool::default();
        if program_exhausted {
            parent.state.lock().unwrap().program_epoch = u64::MAX;
        } else {
            parent.state.lock().unwrap().source_epoch = Some(u64::MAX);
        }
        let child = parent.fork_source();
        assert_eq!(child.reset(), u64::MAX);
        assert!(child.state.lock().unwrap().source_epoch.is_none());
        let grandchild = child.fork_source();
        assert_eq!(grandchild.reset(), u64::MAX);
        assert!(grandchild.state.lock().unwrap().source_epoch.is_none());
        assert_eq!(parent.snapshot().owners, 0);
    }
}
