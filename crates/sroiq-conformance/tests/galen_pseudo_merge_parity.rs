//! Soundness gate for the pseudo-model merge fast-path on REAL GALEN — the
//! corpus (`pseudo_merge_matches_matrix`) is byte-identical but lacks the
//! inverse + functional roles that GALEN (ALEHIF+) leans on, which is exactly
//! where keeping inverses in the model (rather than marking them
//! `unmergeable`) could be unsound. This asserts merge-ON produces the
//! IDENTICAL class hierarchy as merge-OFF on GALEN, i.e. the fast-path is a
//! pure accelerator there too.
//!
//! Why it's sound despite inverses: the pseudo-model is read AFTER full
//! saturation, so any `∀R⁻` constraint a successor back-propagates onto the
//! root is already in the root's label; gate 2 (`∃R`/`∀S` under the role
//! closure) handles the cross-model forward interaction. This test is the
//! empirical proof of that argument on an inverse-heavy ontology.
//!
//! `#[ignore]` — needs the downloaded GALEN bundle. Run:
//!   cargo test -p sroiq-conformance --test galen_pseudo_merge_parity -- --ignored --nocapture

use sroiq_tableau::{ClassifyAlgo, ForallMode, classify_with_algo_forall_merge};

#[test]
#[ignore = "needs the downloaded GALEN bundle; manual"]
fn galen_pseudo_merge_matches_no_merge() {
    let path = format!(
        "{}/../../corpus/.konclude/Konclude-v0.7.0-1138-OSX-x64-Clang-Static-Qt5.12.10/Tests/galen.owl.xml",
        env!("CARGO_MANIFEST_DIR")
    );
    let text = std::fs::read_to_string(&path).expect("read galen");
    let o = sroiq_io::xml::parse_owlxml(&text).expect("parse galen");

    let off = classify_with_algo_forall_merge(
        &o,
        ClassifyAlgo::EnhancedTraversal,
        ForallMode::Incremental,
        false,
    )
    .expect("classify merge-off");
    let on = classify_with_algo_forall_merge(
        &o,
        ClassifyAlgo::EnhancedTraversal,
        ForallMode::Incremental,
        true,
    )
    .expect("classify merge-on");

    // DIAGNOSTIC: name the symmetric-difference edges.
    let name = |c: sroiq_syntax::ConceptName| {
        o.interner()
            .resolve_concept(c)
            .map(|s| s.rsplit(['#', '/']).next().unwrap_or(s).to_string())
            .unwrap_or_else(|| format!("{c:?}"))
    };
    for (s, p) in off.direct_subsumptions.difference(&on.direct_subsumptions) {
        eprintln!("DROPPED by merge: {} ⊑ {}", name(*s), name(*p));
    }

    assert_eq!(off.concepts, on.concepts, "GALEN: concept set diverged");
    assert_eq!(
        off.unsatisfiable, on.unsatisfiable,
        "GALEN: unsatisfiable diverged"
    );
    assert_eq!(
        off.direct_subsumptions,
        on.direct_subsumptions,
        "GALEN: pseudo-merge UNSOUND — direct-subsumption DAG diverged\n  merge-off-only (DROPPED by merge): {:?}\n  merge-on-only: {:?}",
        off.direct_subsumptions
            .difference(&on.direct_subsumptions)
            .take(20)
            .collect::<Vec<_>>(),
        on.direct_subsumptions
            .difference(&off.direct_subsumptions)
            .take(20)
            .collect::<Vec<_>>(),
    );
    assert_eq!(
        off.equivalence_classes, on.equivalence_classes,
        "GALEN: equivalence classes diverged"
    );
    eprintln!(
        "GALEN pseudo-merge parity OK: {} direct subsumptions identical merge-on vs merge-off",
        off.direct_subsumptions.len()
    );
}
