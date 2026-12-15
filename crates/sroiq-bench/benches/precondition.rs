//! Phase 16b chunk 4 — per-step precondition oracle bench.
//!
//! [PLAN.md §16](../../../docs/design/sroiq-reasoner/PLAN.md) sets the
//! per-step budget: "10ms for a delta of ≤16 atoms, EL fast path".
//! This bench measures the time `ReasonerSession::evaluate_precondition`
//! takes for varying delta sizes (0, 1, 4, 16 ground adds) on the
//! workspace's small fixtures, so the nightly perf regression gate
//! flags any drift past the budget.
//!
//! # Why these inputs?
//!
//! - **Fixtures with named individuals only.** Class atoms need an
//!   individual to attach to; the bench uses the first interned
//!   individual in each fixture. `alc-toy` and `existentials-toy`
//!   both ship two and three named individuals respectively; the
//!   `pizza-toy` and `pizza` fixtures have none, so they're skipped.
//! - **Delta shape.** Each add is a `ClassAssertion(Top, individual)`
//!   — TBox-trivial but exercises the same clausifier-resume +
//!   absorption + plan-extension path real action effects would. The
//!   cost we want to measure is the augmentation chain, not the
//!   ontology-specific reasoning cost.
//! - **Atom shape.** A class atom of `Concept::Top` against the first
//!   interned individual: trivially entailed in every consistent
//!   ontology, so the verdict path is constant-time once the
//!   augmented compile is built. What varies is the augmentation
//!   chain length and the saturation cost it induces.
//!
//! Phase 15 chunk 1 / 4 wired up the regression-gate: `>10%` slowdown
//! in any bench's mean fails the nightly. The mean numbers established
//! here become tomorrow night's baseline.

use criterion::{BenchmarkId, Criterion, criterion_group, criterion_main};
use sroiq_bench::fixtures;
use sroiq_syntax::{Axiom, Concept, IndividualName, Ontology};
use sroiq_tableau::{AboxDelta, PreconditionAtom, ReasonerSession};

/// Pick the first named individual from `o`'s interner, or `None` if
/// none are interned. Used to skip individual-less fixtures (pizza,
/// pizza-toy) without panicking.
fn first_named_individual(o: &Ontology) -> Option<IndividualName> {
    let interner = o.interner();
    if interner.individual_count() == 0 {
        return None;
    }
    Some(IndividualName::from_raw(0))
}

/// Build a delta with `n` `ClassAssertion(Top, ind)` adds.
fn synthesize_delta(ind: IndividualName, n: usize) -> AboxDelta {
    AboxDelta {
        adds: (0..n)
            .map(|_| Axiom::ClassAssertion(Concept::Top, ind))
            .collect(),
        removes: vec![],
    }
}

fn bench_evaluate_precondition(c: &mut Criterion) {
    let mut group = c.benchmark_group("precondition/evaluate");
    // Phase 16b chunk 4 budget: 10ms for delta ≤ 16 atoms. The bench
    // sweeps delta sizes that bracket the budget; sizes are chosen so
    // criterion's mean numbers can be linearly interpolated across the
    // 0 / 1 / 4 / 16 range to spot non-linearities (clausifier-resume
    // is meant to be sub-linear in delta size for repeated extensions).
    const DELTA_SIZES: [usize; 4] = [0, 1, 4, 16];

    for (fixture_name, build) in fixtures() {
        let ontology = build();
        let Some(individual) = first_named_individual(&ontology) else {
            // pizza / pizza-toy have no named individuals; the
            // precondition path requires one. Skip silently — bench
            // group remains coherent (only fixtures with the right
            // shape contribute samples).
            continue;
        };
        let session = ReasonerSession::from_ontology(ontology).expect("fixture must compile");

        // Atom: `Top(individual)` — trivially entailed; the bench
        // measures everything around the verdict, not the verdict
        // itself.
        let atom = PreconditionAtom::Class {
            individual,
            concept: Concept::Top,
        };

        for n in DELTA_SIZES {
            let delta = synthesize_delta(individual, n);
            let id = BenchmarkId::new(fixture_name, format!("delta_{n:02}"));
            group.bench_with_input(id, &delta, |b, delta| {
                b.iter(|| {
                    let verdict = session
                        .evaluate_precondition(&atom, delta)
                        .expect("evaluate_precondition must succeed");
                    // Top is entailed of every individual in a
                    // consistent ontology — sanity-check the verdict
                    // doesn't silently flip to false (which would
                    // indicate the augmentation accidentally made the
                    // ontology inconsistent).
                    assert!(verdict, "Top must be entailed of every individual");
                });
            });
        }
    }

    group.finish();
}

criterion_group!(benches, bench_evaluate_precondition);
criterion_main!(benches);
