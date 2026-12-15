//! Classify benches — both the session-bound and the free-function
//! entry points.
//!
//! Two criterion groups:
//! - `classify/session` — build a [`ReasonerSession`] once, call
//!   [`ReasonerSession::classify`] per iteration. Compile cost is
//!   amortised across runs.
//! - `classify/legacy` — call the free function
//!   [`sroiq_tableau::classify`], which internally builds a fresh
//!   session each call. Compile cost lives inside the measured loop.
//!
//! After Phase 12 v2 chunks 4+5, the free function already routes
//! through a session, so per-call costs converge: the session-bound
//! variant should win by roughly the compile cost (which is what
//! `compile.rs` measures in isolation). The pizza fixture is full
//! SROIQ — both paths pay the per-pair sat-query cost there. The
//! other three fixtures are EL and route through the polynomial-time
//! completion classifier (Phase 12.6).

use criterion::{Criterion, criterion_group, criterion_main};
use sroiq_bench::fixtures;
use sroiq_tableau::{ReasonerSession, classify};

fn bench_classify_session(c: &mut Criterion) {
    let mut group = c.benchmark_group("classify/session");
    for (name, build) in fixtures() {
        // Compile once and keep the session alive across iterations.
        // `classify()` does NOT mutate the session, so this is sound.
        let session = ReasonerSession::from_ontology(build()).expect("fixture must compile");
        group.bench_function(name, |b| {
            b.iter(|| {
                session.classify().expect("classify must succeed");
            });
        });
    }
    group.finish();
}

fn bench_classify_legacy(c: &mut Criterion) {
    let mut group = c.benchmark_group("classify/legacy");
    for (name, build) in fixtures() {
        // The free function takes `&Ontology` and re-compiles
        // internally. Keep one ontology around per fixture and pass
        // a borrow on every iteration; this matches how a typical
        // caller uses the legacy entry point.
        let ontology = build();
        group.bench_function(name, |b| {
            b.iter(|| {
                classify(&ontology).expect("classify must succeed");
            });
        });
    }
    group.finish();
}

criterion_group!(benches, bench_classify_session, bench_classify_legacy);
criterion_main!(benches);
