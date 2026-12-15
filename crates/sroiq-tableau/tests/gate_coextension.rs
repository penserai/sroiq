//! Gate/engine coextension regressions (EVALUATION_2026-06.md §5.2):
//! every fast-path gate must reject what its engine drops, and every
//! axiom shape a gate accepts must actually be consumed by the engine.
//! Each test here failed (wrong hierarchy / missed inconsistency) before
//! the coextension fixes.

use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::{Consistency, classify, compute_reasoning_summary};

/// `⊤ ⊑ C` was silently dropped by the EL/SHIF normaliser while both
/// gates accepted it — an incomplete hierarchy on a legal EL input.
/// Now it routes to a complete engine: `⊤ ⊑ B` with `A` in the
/// signature must yield `A ⊑ B`.
#[test]
fn top_lhs_gci_is_not_dropped() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("A");
    let b = o.interner_mut().intern_concept("B");
    o.add_axiom(Axiom::SubClassOf(Concept::Top, Concept::named(b)));
    // Mention A so it participates in classification.
    o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::Top));
    let h = classify(&o).expect("classify");
    assert!(
        h.direct_subsumptions.contains(&(a, b))
            || h.equivalence_classes
                .iter()
                .any(|c| c.contains(&a) && c.contains(&b)),
        "⊤ ⊑ B must make every named concept (here A) a subclass of B; got {:?}",
        h.direct_subsumptions
    );
}

#[test]
fn top_equivalence_reaches_declaration_only_module_roots() {
    let mut ontology = Ontology::new();
    let a = ontology.interner_mut().intern_concept("urn:test:A");
    let b = ontology.interner_mut().intern_concept("urn:test:B");
    let c = ontology.interner_mut().intern_concept("urn:test:C");
    ontology.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::Top,
        Concept::named(b),
    ]));

    let session = sroiq_tableau::ReasonerSession::from_ontology(ontology.clone()).unwrap();
    for hierarchy in [classify(&ontology).unwrap(), session.classify().unwrap()] {
        for root in [a, c] {
            assert!(
                hierarchy.direct_subsumptions.contains(&(root, b)),
                "declaration-only root must inherit the universal superclass"
            );
        }
        assert!(!hierarchy.direct_subsumptions.contains(&(a, c)));
        assert!(!hierarchy.direct_subsumptions.contains(&(c, a)));
        assert!(
            hierarchy
                .equivalence_classes
                .iter()
                .all(|group| group.len() <= 1)
        );
    }
}

/// `EquivalentObjectProperties` had no normaliser arm — `r ≡ s` was
/// swallowed by the catch-all while the gates accepted it. The EL
/// engine now feeds both inclusion directions into the role hierarchy:
/// `r ≡ s`, `A ⊑ ∃r.B`, `∃s.B ⊑ C` must yield `A ⊑ C`.
#[test]
fn equivalent_object_properties_entail_through_el() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("A");
    let b = o.interner_mut().intern_concept("B");
    let c = o.interner_mut().intern_concept("C");
    let r = o.interner_mut().intern_role("r");
    let s = o.interner_mut().intern_role("s");
    o.add_axiom(Axiom::EquivalentObjectProperties(vec![
        Role::Atomic(r),
        Role::Atomic(s),
    ]));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(a),
        Concept::exists(Role::Atomic(r), Concept::named(b)),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::exists(Role::Atomic(s), Concept::named(b)),
        Concept::named(c),
    ));
    let h = classify(&o).expect("classify");
    assert!(
        h.direct_subsumptions.contains(&(a, c)),
        "r ≡ s must propagate ∃r.B under ∃s.B ⊑ C; got {:?}",
        h.direct_subsumptions
    );
}

/// The QL closure accepted `AsymmetricObjectProperty` as a no-op, so a
/// QL-profile ontology whose inconsistency hinges on it was reported
/// consistent. It must now route to the tableau and be detected.
#[test]
fn asymmetric_inconsistency_is_detected_not_ignored() {
    let mut o = Ontology::new();
    let r = o.interner_mut().intern_role("r");
    let alice = o.interner_mut().intern_individual("alice");
    let bob = o.interner_mut().intern_individual("bob");
    o.add_axiom(Axiom::AsymmetricObjectProperty(Role::Atomic(r)));
    o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), alice, bob));
    o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), bob, alice));
    let summary = compute_reasoning_summary(&o).expect("summary");
    assert_eq!(
        summary.consistency,
        Consistency::Inconsistent,
        "Asym(r) + r(a,b) + r(b,a) is inconsistent"
    );
}

/// Same for a contradicted `NegativeObjectPropertyAssertion`.
#[test]
fn contradicted_negative_assertion_is_detected() {
    let mut o = Ontology::new();
    let r = o.interner_mut().intern_role("r");
    let alice = o.interner_mut().intern_individual("alice");
    let bob = o.interner_mut().intern_individual("bob");
    o.add_axiom(Axiom::NegativeObjectPropertyAssertion(
        Role::Atomic(r),
        alice,
        bob,
    ));
    o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), alice, bob));
    let summary = compute_reasoning_summary(&o).expect("summary");
    assert_eq!(summary.consistency, Consistency::Inconsistent);
}

/// `InverseFunctionalObjectProperty(r)` with a DECLARED inverse is now
/// expressed in the saturation as `Functional(s)`; with NO declared
/// inverse it must be residue (previously: silently dropped). The
/// tableau detects the merge-clash either way: `IFP(r)`, `r(a,c)`,
/// `r(b,c)`, `A(a)`, `¬A(b)`... is beyond the probes here — instead we
/// pin the cheap observable: the fragment fraction counts it correctly.
#[test]
fn undeclared_inverse_ifp_is_residue() {
    let mut o = Ontology::new();
    let r = o.interner_mut().intern_role("r");
    let s = o.interner_mut().intern_role("s");
    let t = o.interner_mut().intern_role("t");
    o.add_axiom(Axiom::InverseFunctionalObjectProperty(Role::Atomic(r)));
    o.add_axiom(Axiom::InverseFunctionalObjectProperty(Role::Atomic(s)));
    o.add_axiom(Axiom::InverseObjectProperties(
        Role::Atomic(s),
        Role::Atomic(t),
    ));
    let (in_frag, total) = sroiq_tableau::shif::shif_horn_fraction(&o);
    assert_eq!(total, 3);
    // IFP(s) is expressible (declared inverse t); IFP(r) is not.
    assert_eq!(in_frag, 2, "IFP without a declared inverse must be residue");
}

/// Same ⊤-LHS contract at the core-engine level (Matrix algo, fast
/// paths bypassed): the probe/successor nodes must receive `⊤ ⊑ C`
/// via the per-node unit-clause injection.
#[test]
fn top_lhs_gci_reaches_probe_nodes_in_matrix() {
    use sroiq_tableau::{ClassifyAlgo, classify_with_algo};
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("A");
    let b = o.interner_mut().intern_concept("B");
    o.add_axiom(Axiom::SubClassOf(Concept::Top, Concept::named(b)));
    o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::Top));
    let h = classify_with_algo(&o, ClassifyAlgo::Matrix).expect("matrix");
    assert!(h.direct_subsumptions.contains(&(a, b)));
}

#[test]
fn data_restriction_modules_preserve_ranges_and_property_hierarchies() {
    use sroiq_syntax::datatype::{DataRange, Datatype, Literal};
    for common_value in [false, true] {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let utility = o.interner_mut().intern_concept("Utility");
        let property = o.interner_mut().intern_data_property("format");
        let parent = o.interner_mut().intern_data_property("parent-format");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::named(utility),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::DataMinCardinality(1, property, DataRange::Datatype(Datatype::RdfsLiteral)),
        ));
        o.add_axiom(Axiom::SubDataPropertyOf(property, parent));
        o.add_axiom(Axiom::DataPropertyRange(
            property,
            DataRange::OneOf(vec![Literal::string_literal("InChI")]),
        ));
        o.add_axiom(Axiom::DataPropertyRange(
            parent,
            DataRange::OneOf(vec![Literal::string_literal(if common_value {
                "InChI"
            } else {
                "InChi"
            })]),
        ));
        let session = sroiq_tableau::ReasonerSession::from_ontology(o.clone()).unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        for h in [classify(&o).unwrap(), session.classify().unwrap()] {
            assert_eq!(h.unsatisfiable.contains(&a), !common_value);
            assert!(!h.unsatisfiable.contains(&utility));
        }
    }
}

#[test]
fn data_restriction_modules_preserve_all_max_and_has_value_interactions() {
    use sroiq_syntax::datatype::{DataRange, Datatype, Literal};
    for mode in 0..3 {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let utility = o.interner_mut().intern_concept("Utility");
        let property = o.interner_mut().intern_data_property("p");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::named(utility),
        ));
        let all = DataRange::Datatype(Datatype::RdfsLiteral);
        let left = DataRange::OneOf(vec![Literal::string_literal("left")]);
        let right = DataRange::OneOf(vec![Literal::string_literal("right")]);
        let restrictions = match mode {
            0 => vec![
                Concept::DataSomeValuesFrom(property, left),
                Concept::DataAllValuesFrom(property, right),
            ],
            1 => vec![
                Concept::DataMinCardinality(1, property, all.clone()),
                Concept::DataMaxCardinality(0, property, all),
            ],
            _ => {
                o.add_axiom(Axiom::DataPropertyRange(property, right));
                vec![Concept::DataHasValue(
                    property,
                    Literal::string_literal("left"),
                )]
            }
        };
        for restriction in restrictions {
            o.add_axiom(Axiom::SubClassOf(Concept::named(a), restriction));
        }
        let session = sroiq_tableau::ReasonerSession::from_ontology(o.clone()).unwrap();
        for h in [classify(&o).unwrap(), session.classify().unwrap()] {
            assert!(
                h.unsatisfiable.contains(&a),
                "missing datatype clash for mode {mode}"
            );
        }
    }
}
