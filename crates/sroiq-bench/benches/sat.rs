//! Per-fixture sat / subsumption micro-benches.
//!
//! Isolates the augmentation + saturation + verdict path from
//! compile cost: the [`ReasonerSession`] is built once outside the
//! `iter` loop, and each iteration runs exactly one query.
//!
//! Two groups:
//! - `sat/is_satisfiable` — `session.is_satisfiable(&Concept::Top)`
//!   per iteration. Augments with `ClassAssertion(Top, probe)` for
//!   a fresh probe individual, then runs consistency on the
//!   extended compile. The verdict is trivially Satisfiable for
//!   every fixture (none of the toy fixtures are inconsistent), but
//!   the work the engine does to reach that verdict is the hot
//!   path Phase 12 was about.
//! - `sat/is_subsumed_by_top_top` —
//!   `session.is_subsumed_by(&Concept::Top, &Concept::Top)`. The
//!   reduction is `Top ⊓ ¬Top` ⇒ trivially Subsumed (the
//!   counterexample is unsatisfiable by structure). Tests the
//!   subsumption reduction wiring without exercising any
//!   ontology-specific logic.
//!
//! Phase 15 chunk 1 — scaffolding only. No assertions; the cargo
//! bench numbers are the contribution.

use criterion::{Criterion, criterion_group, criterion_main};
use sroiq_bench::fixtures;
use sroiq_syntax::Concept;
use sroiq_tableau::ReasonerSession;

fn bench_is_satisfiable(c: &mut Criterion) {
    let mut group = c.benchmark_group("sat/is_satisfiable");
    for (name, build) in fixtures() {
        let session = ReasonerSession::from_ontology(build()).expect("fixture must compile");
        // `Concept::Top` is `Copy`-cheap (a unit variant) but we
        // build it once outside the iter to keep the loop body
        // strictly the query call.
        let top = Concept::Top;
        group.bench_function(name, |b| {
            b.iter(|| {
                session
                    .is_satisfiable(&top)
                    .expect("is_satisfiable must succeed");
            });
        });
    }
    group.finish();
}

fn bench_is_subsumed_top_top(c: &mut Criterion) {
    let mut group = c.benchmark_group("sat/is_subsumed_by_top_top");
    for (name, build) in fixtures() {
        let session = ReasonerSession::from_ontology(build()).expect("fixture must compile");
        let top = Concept::Top;
        group.bench_function(name, |b| {
            b.iter(|| {
                session
                    .is_subsumed_by(&top, &top)
                    .expect("is_subsumed_by must succeed");
            });
        });
    }
    group.finish();
}

criterion_group!(benches, bench_is_satisfiable, bench_is_subsumed_top_top);
criterion_main!(benches);
