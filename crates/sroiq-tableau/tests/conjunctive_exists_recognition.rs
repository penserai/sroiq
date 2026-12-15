//! Repro for GALEN's `MirrorImagedBodyStructure ≡ BodyStructure ⊓
//! ∃isPairedOrUnpaired.mirrorImaged` recognition gap: a concept that entails the
//! conjunctive-∃ body of a definition must be recognised as the definiendum.
//! galen-oracle found sroiq missing `CapsuleOfKnee ⊑ MirrorImagedBodyStructure`.

use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::{
    ClassifyAlgo, SubsumptionResult, classify, classify_with_algo, is_named_subsumed_by,
};

/// X ≡ C ⊓ ∃R.D ; Sub ⊑ C ; Sub ⊑ ∃R.D. Expect Sub ⊑ X (recognition).
fn build() -> (
    Ontology,
    sroiq_syntax::ConceptName,
    sroiq_syntax::ConceptName,
) {
    let mut o = Ontology::new();
    let x = o.interner_mut().intern_concept("X");
    let c = o.interner_mut().intern_concept("C");
    let d = o.interner_mut().intern_concept("D");
    let sub = o.interner_mut().intern_concept("Sub");
    let r = Role::Atomic(o.interner_mut().intern_role("R"));
    let body = Concept::and([Concept::named(c), Concept::exists(r, Concept::named(d))]);
    o.add_axiom(Axiom::EquivalentClasses(vec![Concept::named(x), body]));
    o.add_axiom(Axiom::SubClassOf(Concept::named(sub), Concept::named(c)));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(sub),
        Concept::exists(r, Concept::named(d)),
    ));
    (o, sub, x)
}

#[test]
fn conjunctive_exists_recognition_probe() {
    let (o, sub, x) = build();
    assert_eq!(
        is_named_subsumed_by(&o, sub, x).unwrap(),
        SubsumptionResult::Subsumed,
        "Sub ⊑ X should hold (Sub satisfies C ⊓ ∃R.D)"
    );
}

#[test]
fn conjunctive_exists_recognition_classify_el_and_sroiq() {
    let (o, sub, x) = build();
    // EL fast path (this tiny ontology is EL).
    let el = classify(&o).unwrap();
    let el_ok = el.direct_subsumptions.contains(&(sub, x))
        || el
            .equivalence_classes
            .iter()
            .any(|cl| cl.contains(&sub) && cl.contains(&x));
    // Forced SROIQ engine (the path GALEN takes).
    for algo in [ClassifyAlgo::Matrix, ClassifyAlgo::EnhancedTraversal] {
        let h = classify_with_algo(&o, algo).unwrap();
        let ok = h.direct_subsumptions.contains(&(sub, x))
            || h.equivalence_classes
                .iter()
                .any(|cl| cl.contains(&sub) && cl.contains(&x));
        assert!(
            ok,
            "{algo:?}: Sub ⊑ X recognition lost (EL path got it: {el_ok})"
        );
    }
}
