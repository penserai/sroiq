//! Diagnostic: probe Cobalamin≡VitaminB12 on the REAL GALEN (galen-oracle found
//! sroiq missing GALEN's synonym equivalences though the minimal case works).
//! `#[ignore]` — depends on the downloaded GALEN bundle. Run manually:
//!   cargo test -p sroiq-conformance --test galen_synonym -- --ignored --nocapture
//! Toggle `SROIQ_BINARY_ABSORPTION=0` to test the binary-absorption hypothesis.

use sroiq_tableau::{
    ClassifyAlgo, ForallMode, SubsumptionResult, classify_with_algo_and_forall,
    is_named_subsumed_by,
};

#[test]
#[ignore = "needs the downloaded GALEN bundle; manual"]
fn galen_cobalamin_vitaminb12_equivalence() {
    let path = format!(
        "{}/../../corpus/.konclude/Konclude-v0.7.0-1138-OSX-x64-Clang-Static-Qt5.12.10/Tests/galen.owl.xml",
        env!("CARGO_MANIFEST_DIR")
    );
    let text = std::fs::read_to_string(&path).expect("read galen");
    let o = sroiq_io::xml::parse_owlxml(&text).expect("parse galen");
    let find = |frag: &str| -> sroiq_syntax::ConceptName {
        let interner = o.interner();
        (0..interner.concept_count())
            .map(|i| sroiq_syntax::ConceptName::from_raw(i as u32))
            .find(|&c| {
                interner
                    .resolve_concept(c)
                    .is_some_and(|s| s.ends_with(frag))
            })
            .unwrap_or_else(|| panic!("{frag} not found"))
    };
    let (cob, b12) = (find("#Cobalamin"), find("#VitaminB12"));

    // (1) Standalone subsumption probes — known to return Subsumed both ways.
    let fwd = is_named_subsumed_by(&o, cob, b12).unwrap();
    let rev = is_named_subsumed_by(&o, b12, cob).unwrap();
    eprintln!("standalone probe: Cobalamin⊑VitaminB12 = {fwd:?}; VitaminB12⊑Cobalamin = {rev:?}");

    // (2) Full classify — does its equivalence grouping capture the pair?
    let h =
        classify_with_algo_and_forall(&o, ClassifyAlgo::EnhancedTraversal, ForallMode::Incremental)
            .unwrap();
    let grouped = h
        .equivalence_classes
        .iter()
        .any(|c| c.contains(&cob) && c.contains(&b12));
    let direct =
        h.direct_subsumptions.contains(&(cob, b12)) || h.direct_subsumptions.contains(&(b12, cob));
    eprintln!(
        "classify: equivalence-grouped={grouped}; direct-edge-present={direct}; \
         cob-class-size={:?}",
        h.equivalence_classes
            .iter()
            .find(|c| c.contains(&cob))
            .map(|c| c.len())
    );

    assert_eq!(
        fwd,
        SubsumptionResult::Subsumed,
        "probe Cobalamin ⊑ VitaminB12"
    );
    assert_eq!(
        rev,
        SubsumptionResult::Subsumed,
        "probe VitaminB12 ⊑ Cobalamin"
    );
    assert!(
        grouped,
        "classify must group Cobalamin ≡ VitaminB12 (probes say Subsumed both ways)"
    );
}
