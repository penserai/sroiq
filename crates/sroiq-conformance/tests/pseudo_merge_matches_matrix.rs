//! Soundness gate for the pseudo-model merge subsumption fast-path
//! (`docs/design/sroiq-reasoner/PSEUDO_MODEL_MERGING.md`). With merging ON the
//! classification MUST be byte-identical to the matrix (ground truth): the
//! fast-path is only an accelerator, never a verdict change. A false `Mergable`
//! (unsound) would drop a real subsumption and this test would catch it — as
//! would the per-hit debug cross-check inside `try_pseudo_merge` (every
//! Mergable is re-verified against a full tableau probe in debug builds).
//!
//! `classify_with_algo_forall_merge` forces the full SROIQ engine (bypassing
//! EL/RL/QL) so the merge oracle actually runs on every fixture, under both
//! algorithms and both ∀ modes.

use sroiq_conformance::ofn_path;
use sroiq_tableau::{
    ClassHierarchy, ClassifyAlgo, CompiledOntology, ForallMode, ReasonerSession, pseudo_merge_stats,
};
use std::sync::Arc;

const FIXTURES: [&str; 4] = ["alc-toy", "existentials-toy", "pizza-toy", "pizza"];

fn assert_same(fixture: &str, label: &str, ground: &ClassHierarchy, got: &ClassHierarchy) {
    assert_eq!(
        got.concepts, ground.concepts,
        "{fixture}/{label}: concept set diverged"
    );
    assert_eq!(
        got.unsatisfiable, ground.unsatisfiable,
        "{fixture}/{label}: unsatisfiable set diverged"
    );
    assert_eq!(
        got.direct_subsumptions,
        ground.direct_subsumptions,
        "{fixture}/{label}: direct-subsumption DAG diverged (pseudo-merge UNSOUND)\n  matrix-only: {:?}\n  merge-only: {:?}",
        ground
            .direct_subsumptions
            .difference(&got.direct_subsumptions)
            .collect::<Vec<_>>(),
        got.direct_subsumptions
            .difference(&ground.direct_subsumptions)
            .collect::<Vec<_>>(),
    );
    assert_eq!(
        got.equivalence_classes, ground.equivalence_classes,
        "{fixture}/{label}: equivalence classes diverged"
    );
}

#[test]
fn pseudo_merge_matches_matrix_on_corpus() {
    let (mut hits, mut misses) = (0, 0);
    for fixture in FIXTURES {
        let src = std::fs::read_to_string(ofn_path(fixture))
            .unwrap_or_else(|e| panic!("read {fixture}: {e}"));
        let o = sroiq_io::ofn::parse(&src).unwrap_or_else(|e| panic!("parse {fixture}: {e:?}"));

        for eliminate in [false, true] {
            for forall in [ForallMode::FullBfs, ForallMode::Incremental] {
                let classify = |algo, merge| {
                    ReasonerSession::from_compiled(Arc::new(
                        CompiledOntology::compile_with_definition_elimination(o.clone(), eliminate)
                            .unwrap(),
                    ))
                    .with_forall_mode(forall)
                    // This is a route-coverage gate: checked finite models and
                    // harvested countermodels can correctly answer every
                    // candidate before merging runs.
                    .with_finite_models(false)
                    .with_countermodel_reuse(false)
                    .classify_with_algo_and_merge(algo, merge)
                };
                // Ground truth: matrix, merge OFF.
                let ground = classify(ClassifyAlgo::Matrix, false)
                    .unwrap_or_else(|e| panic!("matrix/{forall:?} {fixture}: {e:?}"));
                // Matrix, merge ON — isolates the fast-path's effect on the oracle.
                let matrix_merge = classify(ClassifyAlgo::Matrix, true)
                    .unwrap_or_else(|e| panic!("matrix+merge/{forall:?} {fixture}: {e:?}"));
                assert_same(
                    fixture,
                    &format!("matrix+merge/{forall:?}"),
                    &ground,
                    &matrix_merge,
                );
                // ET, merge ON — the real classify path.
                let et_merge = classify(ClassifyAlgo::EnhancedTraversal, true)
                    .unwrap_or_else(|e| panic!("et+merge/{forall:?} {fixture}: {e:?}"));
                assert_same(fixture, &format!("et+merge/{forall:?}"), &ground, &et_merge);
                // Each classification resets the process counters. Aggregate before
                // the next run, including the unreduced path that offers merging.
                let (run_hits, run_misses) = pseudo_merge_stats();
                hits += run_hits;
                misses += run_misses;
            }
        }
    }
    // Sanity: the fast-path actually fired somewhere on the corpus (else the
    // test would pass vacuously). Cumulative across the run.
    assert!(
        hits > 0,
        "pseudo-merge never fired on the corpus (hits=0, misses={misses})"
    );
    eprintln!("pseudo-merge corpus totals: hits={hits} misses={misses}");
}
