//! Compile bench — `ReasonerSession::from_ontology` cost per fixture.
//!
//! Isolates the one-time compile cost (clausifier + RBox + matcher
//! plan) from query cost. The session built here is dropped each
//! iteration; no query is run. Compare against the `sat` /
//! `classify` benches to see how much of a query's wall-clock is
//! compile vs. saturation.
//!
//! Phase 15 chunk 1 — scaffolding only. The absolute numbers from
//! `cargo bench` are the deliverable; no regression baseline is
//! enforced.

use criterion::{Criterion, criterion_group, criterion_main};
use sroiq_bench::fixtures;
use sroiq_tableau::ReasonerSession;

fn bench_compile(c: &mut Criterion) {
    let mut group = c.benchmark_group("compile");
    for (name, build) in fixtures() {
        group.bench_function(name, |b| {
            b.iter_with_setup(build, |o| {
                // We deliberately discard the result — the bench
                // measures the compile path itself. `unwrap` is
                // appropriate in bench code: a panic here means the
                // fixture broke, not that the bench is misbehaving.
                ReasonerSession::from_ontology(o).expect("fixture must compile");
            });
        });
    }
    group.finish();
}

criterion_group!(benches, bench_compile);
criterion_main!(benches);
