//! Realize benches — exercises the Phase 16b lower-bound batching
//! on existentials-toy, baseline-only on the rest.
//!
//! Two criterion groups, mirroring `classify`:
//! - `realize/session` — single compile, repeated `.realize()` calls.
//!   Phase 16b's saturated-named-labels lower bound runs inside
//!   `realize`; the per-C `is_instance_of` augment loop only fires
//!   for concepts not already in the lower bound.
//! - `realize/legacy` — free function rebuilds the session each
//!   call.
//!
//! The pizza fixtures have no named individuals, so realize there is
//! a baseline (consistency check + empty per-individual walk). The
//! existentials-toy fixture has three named individuals; that's the
//! one where the Phase 16b counter
//! ([`sroiq_tableau::realize_call_counts`]) shows fewer per-C
//! augment calls than the legacy path. Criterion gives the
//! wall-clock; the counter (which we do not assert on here) gives
//! the structural confirmation.

use criterion::{Criterion, criterion_group, criterion_main};
use sroiq_bench::fixtures;
use sroiq_tableau::{ReasonerSession, realize};

fn bench_realize_session(c: &mut Criterion) {
    let mut group = c.benchmark_group("realize/session");
    for (name, build) in fixtures() {
        let session = ReasonerSession::from_ontology(build()).expect("fixture must compile");
        group.bench_function(name, |b| {
            b.iter(|| {
                session.realize().expect("realize must succeed");
            });
        });
    }
    group.finish();
}

fn bench_realize_legacy(c: &mut Criterion) {
    let mut group = c.benchmark_group("realize/legacy");
    for (name, build) in fixtures() {
        let ontology = build();
        group.bench_function(name, |b| {
            b.iter(|| {
                realize(&ontology).expect("realize must succeed");
            });
        });
    }
    group.finish();
}

criterion_group!(benches, bench_realize_session, bench_realize_legacy);
criterion_main!(benches);
