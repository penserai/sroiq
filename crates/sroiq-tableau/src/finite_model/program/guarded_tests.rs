use super::*;
use sroiq_syntax::{Axiom, ConceptName};

fn holds(flat: &[i32], mask: usize) -> bool {
    let truth = |l: i32| {
        if l == 1 {
            true
        } else if l == -1 {
            false
        } else {
            (mask & (1 << (l.unsigned_abs() - 2)) != 0) == (l > 0)
        }
    };
    flat.split_inclusive(|&l| l == 0)
        .all(|clause| clause[..clause.len() - 1].iter().any(|&l| truth(l)))
}
#[test]
fn every_disabled_overlay_is_conservative_over_every_prior_assignment() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:A");
    let b = o.interner_mut().intern_concept("urn:B");
    o.add_axiom(Axiom::SubClassOf(Concept::Named(a), Concept::Top));
    let source = Arc::new(o);
    let limits = CandidateLimits::default();
    let p = PreparedCandidate::prepare(Arc::clone(&source), &limits, None).unwrap();
    let concepts = [
        Concept::Top,
        Concept::Bottom,
        Concept::Named(a),
        Concept::Named(b),
    ];
    let query = |n: usize| {
        if n < 4 {
            ModelQuery::Satisfiable(&concepts[n])
        } else {
            ModelQuery::NotSubsumed(&concepts[(n - 4) / 4], &concepts[(n - 4) % 4])
        }
    };
    let scalar = |c: usize, mask: usize| match c {
        0 => true,
        1 => false,
        2 => {
            let l = p.data.classes[a.as_u32() as usize][0];
            (mask & (1 << (l.unsigned_abs() - 2)) != 0) == (l > 0)
        }
        _ => {
            let l = p.data.classes[b.as_u32() as usize][0];
            (mask & (1 << (l.unsigned_abs() - 2)) != 0) == (l > 0)
        }
    };
    let mut checked = 0;
    for first in 0..20 {
        let (v, c, l) = p.base_shape();
        let budget = Budget::new(&limits, None);
        let old = p.guarded_overlay(v, c, l, query(first), &budget).unwrap();
        let mut prefix = p.base_clauses().to_vec();
        prefix.extend(&old.flat);
        for second in 0..20 {
            let budget = Budget::new(&limits, None);
            let new = p
                .guarded_overlay(
                    old.variables,
                    old.clauses,
                    old.literals,
                    query(second),
                    &budget,
                )
                .unwrap();
            assert!(new.guard > old.variables as i32);
            for before in 0..1usize << (old.variables - 1) {
                if !holds(&prefix, before) {
                    continue;
                }
                let expected = if second < 4 {
                    scalar(second, before)
                } else {
                    scalar((second - 4) / 4, before) && !scalar((second - 4) % 4, before)
                };
                for enabled in [false, true] {
                    let extends = (0..1usize << (new.variables - old.variables)).any(|fresh| {
                        let full = before | (fresh << (old.variables - 1));
                        let guard = (full & (1 << (new.guard - 2))) != 0;
                        guard == enabled && holds(&new.flat, full)
                    });
                    assert_eq!(
                        extends,
                        !enabled || expected,
                        "first={first} second={second} prior={before} enabled={enabled}"
                    );
                    checked += 1;
                }
            }
        }
    }
    assert!(checked >= 4000, "checked={checked}");
}
#[test]
fn appended_guarded_queries_match_stateless_complete_existential_models() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:A");
    let b = o.interner_mut().intern_concept("urn:B");
    let i = o.interner_mut().intern_individual("urn:i");
    let j = o.interner_mut().intern_individual("urn:j");
    o.add_axiom(Axiom::DifferentIndividuals(vec![i, j]));
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(a), i));
    o.add_axiom(Axiom::ClassAssertion(Concept::not(Concept::Named(a)), j));
    let source = Arc::new(o);
    let l = CandidateLimits::default();
    let p = Arc::new(PreparedCandidate::prepare(Arc::clone(&source), &l, None).unwrap());
    let pool = super::super::native::NativePool::default();
    pool.install(0, Some(Arc::clone(&p)));
    let concepts = [
        Concept::Top,
        Concept::Bottom,
        Concept::Named(a),
        Concept::Named(b),
    ];
    // Cross the retained owner's guarded-slot boundary. This used to be five
    // rounds for the 64-slot owner; the qualified owner now retains 128.
    for _ in 0..9 {
        for a in &concepts {
            for b in &concepts {
                let q = ModelQuery::NotSubsumed(a, b);
                let expected = p.find_witness(&source, q, &l, None);
                let result = pool.witness(0, &p, &source, q, &Budget::new(&l, None));
                assert_eq!(result.is_ok(), expected.is_ok());
                if let Err(miss) = result {
                    assert_eq!(miss, CandidateMiss::BoundedUnsat);
                }
            }
        }
    }
    assert!(pool.snapshot().reused > 60);
    assert_eq!(pool.snapshot().rebuilt, 1);
    let foreign = Arc::new((*source).clone());
    let before = pool.snapshot();
    assert_eq!(
        pool.witness(
            0,
            &p,
            &foreign,
            ModelQuery::Satisfiable(&Concept::Top),
            &Budget::new(&l, None)
        )
        .unwrap_err(),
        CandidateMiss::Rejected
    );
    let after = pool.snapshot();
    // Process telemetry is intentionally shared with parallel tests and may
    // change between these snapshots. The rejected foreign source must leave
    // this exact pool's lineage counters and ownership unchanged.
    assert_eq!(
        after,
        super::super::native::NativeReuseStats {
            process_busy: after.process_busy,
            process_idle_evicted: after.process_idle_evicted,
            process_waiting: after.process_waiting,
            process_wait_limit_ms: after.process_wait_limit_ms,
            process_waiter_limit: after.process_waiter_limit,
            process_queued: after.process_queued,
            process_wait_admitted: after.process_wait_admitted,
            process_wait_timed_out: after.process_wait_timed_out,
            process_wait_cancelled: after.process_wait_cancelled,
            process_wait_budget_exhausted: after.process_wait_budget_exhausted,
            process_wait_lineage_busy: after.process_wait_lineage_busy,
            process_wait_queue_full: after.process_wait_queue_full,
            process_wait_ns: after.process_wait_ns,
            process_owners: after.process_owners,
            process_reserved_bytes: after.process_reserved_bytes,
            process_peak_owners: after.process_peak_owners,
            process_peak_reserved_bytes: after.process_peak_reserved_bytes,
            process_owner_limit: after.process_owner_limit,
            process_byte_limit: after.process_byte_limit,
            ..before
        }
    );
    assert_eq!(
        pool.witness(
            0,
            &p,
            &source,
            ModelQuery::Satisfiable(&Concept::Named(ConceptName::from_raw(999))),
            &Budget::new(&l, None)
        )
        .unwrap_err(),
        CandidateMiss::Unsupported
    );
}

#[test]
fn native_assignments_cannot_bypass_original_source_validation() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:A");
    let b = o.interner_mut().intern_concept("urn:B");
    let i = o.interner_mut().intern_individual("urn:i");
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(a), i));
    o.add_axiom(Axiom::DisjointClasses(vec![
        Concept::Named(a),
        Concept::Named(b),
    ]));
    let source = Arc::new(o);
    let l = CandidateLimits::default();
    let p = PreparedCandidate::prepare(Arc::clone(&source), &l, None).unwrap();
    let (v, c, _) = p.base_shape();
    let assignment = vec![1i8; v + 1];
    for corrupted in [&assignment[..], &assignment[..v]] {
        assert_eq!(
            p.accept_native_assignment(
                &source,
                ModelQuery::Satisfiable(&Concept::Top),
                corrupted,
                v,
                c,
                std::time::Duration::ZERO,
                &Budget::new(&l, None)
            )
            .unwrap_err(),
            CandidateMiss::Rejected
        );
    }
}
