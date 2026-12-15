//! Regression: a bare `EquivalentClasses(A, B)` between two NAMED classes must
//! be recognised as a mutual subsumption (A ≡ B). GALEN encodes ~1398 synonym
//! pairs this way (e.g. Cobalamin ≡ VitaminB12); the galen-oracle found sroiq
//! missing them. This isolates whether the gap reproduces on the minimal shape.

use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::{
    ClassifyAlgo, SubsumptionResult, classify, classify_with_algo, is_named_subsumed_by,
};

fn named_eq(
    extra: &[(&str, &str)],
) -> (
    Ontology,
    sroiq_syntax::ConceptName,
    sroiq_syntax::ConceptName,
) {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("A");
    let b = o.interner_mut().intern_concept("B");
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(a),
        Concept::named(b),
    ]));
    for (sub, sup) in extra {
        let s = o.interner_mut().intern_concept(sub);
        let p = o.interner_mut().intern_concept(sup);
        o.add_axiom(Axiom::SubClassOf(Concept::named(s), Concept::named(p)));
    }
    (o, a, b)
}

#[test]
fn bare_equivalent_named_classes_are_mutually_subsumed() {
    let (o, a, b) = named_eq(&[]);
    assert_eq!(
        is_named_subsumed_by(&o, a, b).unwrap(),
        SubsumptionResult::Subsumed,
        "A ⊑ B"
    );
    assert_eq!(
        is_named_subsumed_by(&o, b, a).unwrap(),
        SubsumptionResult::Subsumed,
        "B ⊑ A"
    );
    let h = classify(&o).unwrap();
    assert!(
        h.equivalence_classes
            .iter()
            .any(|cls| cls.contains(&a) && cls.contains(&b)),
        "A and B should share an equivalence class; got {:?}",
        h.equivalence_classes
    );
}

#[test]
fn equivalent_named_classes_via_sroiq_engine() {
    // The minimal EL ontology above takes the EL fast path. GALEN is non-EL, so
    // its synonyms go through the full SROIQ engine. `classify_with_algo`
    // bypasses EL/RL/QL — this is the path that actually drops Cobalamin≡VitaminB12.
    let (o, a, b) = named_eq(&[("A", "C")]);
    for algo in [ClassifyAlgo::Matrix, ClassifyAlgo::EnhancedTraversal] {
        let h = classify_with_algo(&o, algo).unwrap();
        assert!(
            h.equivalence_classes
                .iter()
                .any(|cls| cls.contains(&a) && cls.contains(&b)),
            "{algo:?}: A≡B lost; equivalence_classes={:?}",
            h.equivalence_classes
        );
    }
}

#[test]
fn equivalent_named_classes_with_a_super_galen_shape() {
    // GALEN shape: A ≡ B, and A ⊑ C (a named super). sroiq derives A ⊑ C but
    // the galen-oracle suggests it drops A ≡ B in this combination.
    let (o, a, b) = named_eq(&[("A", "C")]);
    assert_eq!(
        is_named_subsumed_by(&o, a, b).unwrap(),
        SubsumptionResult::Subsumed,
        "A ⊑ B"
    );
    assert_eq!(
        is_named_subsumed_by(&o, b, a).unwrap(),
        SubsumptionResult::Subsumed,
        "B ⊑ A"
    );
}
