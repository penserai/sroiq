//! Differential: Enhanced Traversal must produce the IDENTICAL class
//! hierarchy as the all-pairs subsumption matrix on every corpus fixture.
//!
//! This is the correctness gate for the ET classifier (the adversarial
//! review's required change #1: the matrix is ground truth until ET earns
//! parity on the full conformance corpus + GALEN). `classify_with_algo`
//! bypasses the EL/RL/QL fast paths so BOTH algorithms run through the full
//! SROIQ engine on the same ontology — including the EL-shaped fixtures,
//! which gives ET coverage on told-dense TBoxes it would otherwise never
//! exercise (the normal `classify` would route those to the EL fast path).
//!
//! In debug builds the ET path ALSO self-cross-checks against the matrix
//! inside `run_with_policy_and_cancel` via `debug_assert_eq!`, so a
//! divergence trips two independent ways.

use sroiq_conformance::ofn_path;
use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::{
    ClassifyAlgo, ForallMode, classify_with_algo, classify_with_algo_and_forall,
    classify_with_algo_and_threads,
};

const FIXTURES: [&str; 4] = ["alc-toy", "existentials-toy", "pizza-toy", "pizza"];

/// A wide multi-inheritance told DAG: each concept Ci has up to two told
/// parents (C⌊i/2⌋, C⌊i/3⌋), creating diamonds. The width makes top-search
/// wavefronts and bottom-search candidate sets exceed the parallel threshold
/// (>= 2), so the parallel frontier-probe path actually fires; the diamonds
/// exercise the BFS visited-dedup that the parallel top-search relies on.
fn wide_dag(n: u32) -> Ontology {
    let mut o = Ontology::new();
    let ids: Vec<_> = (0..n)
        .map(|i| o.interner_mut().intern_concept(&format!("C{i}")))
        .collect();
    for i in 1..n as usize {
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(ids[i]),
            Concept::named(ids[i / 2]),
        ));
        if i / 3 != i / 2 {
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(ids[i]),
                Concept::named(ids[i / 3]),
            ));
        }
    }
    o
}

#[test]
fn enhanced_traversal_matches_matrix_on_the_corpus() {
    for fixture in FIXTURES {
        let src = std::fs::read_to_string(ofn_path(fixture))
            .unwrap_or_else(|e| panic!("read {fixture}: {e}"));
        let ontology =
            sroiq_io::ofn::parse(&src).unwrap_or_else(|errs| panic!("parse {fixture}: {errs:?}"));

        let matrix = classify_with_algo(&ontology, ClassifyAlgo::Matrix)
            .unwrap_or_else(|e| panic!("matrix classify {fixture}: {e:?}"));
        let et = classify_with_algo(&ontology, ClassifyAlgo::EnhancedTraversal)
            .unwrap_or_else(|e| panic!("ET classify {fixture}: {e:?}"));

        assert_eq!(
            matrix.concepts, et.concepts,
            "{fixture}: named-concept set diverged"
        );
        assert_eq!(
            matrix.unsatisfiable, et.unsatisfiable,
            "{fixture}: unsatisfiable set diverged"
        );
        assert_eq!(
            matrix.direct_subsumptions,
            et.direct_subsumptions,
            "{fixture}: direct-subsumption DAG diverged\n  matrix-only: {:?}\n  et-only: {:?}",
            matrix
                .direct_subsumptions
                .difference(&et.direct_subsumptions)
                .collect::<Vec<_>>(),
            et.direct_subsumptions
                .difference(&matrix.direct_subsumptions)
                .collect::<Vec<_>>(),
        );
        assert_eq!(
            matrix.equivalence_classes, et.equivalence_classes,
            "{fixture}: equivalence classes diverged"
        );
    }
}

/// GALEN's actual regime: ET with **completion-reuse** under **Incremental**
/// ∀-propagation must still equal the matrix (from-seed) ground truth. ET and
/// matrix run on SEPARATE sessions (independent `sub_cache`s), so this is a
/// genuine reuse-vs-from-seed differential, not a cache read-back — and unlike
/// the in-classify `debug_assert_eq!` (where ET seeds the cache the matrix then
/// reads), it independently recomputes every pair. `pizza` carries the ∀-heavy
/// vegetarian-pizza definitions that drive the ∀-token store completion-reuse
/// must restore across delta probes.
#[test]
fn enhanced_traversal_with_completion_reuse_matches_matrix_under_incremental_forall() {
    for fixture in FIXTURES {
        let src = std::fs::read_to_string(ofn_path(fixture))
            .unwrap_or_else(|e| panic!("read {fixture}: {e}"));
        let ontology =
            sroiq_io::ofn::parse(&src).unwrap_or_else(|errs| panic!("parse {fixture}: {errs:?}"));

        let matrix =
            classify_with_algo_and_forall(&ontology, ClassifyAlgo::Matrix, ForallMode::Incremental)
                .unwrap_or_else(|e| panic!("matrix/incremental classify {fixture}: {e:?}"));
        let et = classify_with_algo_and_forall(
            &ontology,
            ClassifyAlgo::EnhancedTraversal,
            ForallMode::Incremental,
        )
        .unwrap_or_else(|e| panic!("ET/incremental classify {fixture}: {e:?}"));

        assert_eq!(
            matrix.concepts, et.concepts,
            "{fixture}: concept set diverged"
        );
        assert_eq!(
            matrix.unsatisfiable, et.unsatisfiable,
            "{fixture}: unsatisfiable set diverged"
        );
        assert_eq!(
            matrix.direct_subsumptions,
            et.direct_subsumptions,
            "{fixture}: direct-subsumption DAG diverged (ET-reuse/incremental vs matrix/incremental)\n  matrix-only: {:?}\n  et-only: {:?}",
            matrix
                .direct_subsumptions
                .difference(&et.direct_subsumptions)
                .collect::<Vec<_>>(),
            et.direct_subsumptions
                .difference(&matrix.direct_subsumptions)
                .collect::<Vec<_>>(),
        );
        assert_eq!(
            matrix.equivalence_classes, et.equivalence_classes,
            "{fixture}: equivalence classes diverged"
        );
    }
}

/// The parallelization contract: Enhanced Traversal output must be
/// byte-identical for EVERY thread count (and set-equal to the matrix). ET
/// parallelizes its frontier probes, so this is what proves the
/// parallelization didn't perturb the result. `threads == 0` is the global
/// pool; 1 is the sequential fast path; 2/4/8 force the cached parallel pool.
#[test]
fn enhanced_traversal_is_deterministic_across_thread_counts() {
    let o = wide_dag(160);

    let matrix = classify_with_algo(&o, ClassifyAlgo::Matrix).expect("matrix classify");
    let baseline = classify_with_algo_and_threads(&o, ClassifyAlgo::EnhancedTraversal, 1)
        .expect("ET(1) classify");

    // ET (sequential) == matrix.
    assert_eq!(
        baseline.direct_subsumptions, matrix.direct_subsumptions,
        "ET(1) direct subsumptions != matrix"
    );
    assert_eq!(baseline.equivalence_classes, matrix.equivalence_classes);
    assert_eq!(baseline.unsatisfiable, matrix.unsatisfiable);
    assert_eq!(baseline.concepts, matrix.concepts);
    // Sanity: the DAG is non-trivial (real subsumption work happened).
    assert!(
        baseline.direct_subsumptions.len() >= 100,
        "expected a non-trivial hierarchy, got {} edges",
        baseline.direct_subsumptions.len()
    );

    // Byte-identical across thread counts (0 = global pool, which on this
    // host has >1 worker so the parallel path fires).
    for threads in [2usize, 4, 8, 0] {
        let h = classify_with_algo_and_threads(&o, ClassifyAlgo::EnhancedTraversal, threads)
            .unwrap_or_else(|e| panic!("ET(threads={threads}) classify: {e:?}"));
        assert_eq!(
            h.direct_subsumptions, baseline.direct_subsumptions,
            "ET threads={threads}: direct subsumptions diverged from ET(1)"
        );
        assert_eq!(
            h.equivalence_classes, baseline.equivalence_classes,
            "ET threads={threads}: equivalence classes diverged"
        );
        assert_eq!(
            h.unsatisfiable, baseline.unsatisfiable,
            "ET threads={threads}: unsatisfiable diverged"
        );
        assert_eq!(
            h.concepts, baseline.concepts,
            "ET threads={threads}: concept order diverged"
        );
    }
}
