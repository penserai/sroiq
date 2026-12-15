use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::{AlchReasoner, Consistency};

fn triangle_case(include_third_obligation: bool) -> Ontology {
    let mut ontology = Ontology::new();
    let root = ontology.interner_mut().intern_concept("urn:test:Root");
    let a = ontology.interner_mut().intern_concept("urn:test:A");
    let b = ontology.interner_mut().intern_concept("urn:test:B");
    let c = ontology.interner_mut().intern_concept("urn:test:C");
    let individual = ontology.interner_mut().intern_individual("urn:test:i");

    ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(root), individual));
    ontology.add_axiom(Axiom::DisjointClasses(vec![
        Concept::Named(a),
        Concept::Named(b),
        Concept::Named(c),
    ]));
    ontology.add_axiom(Axiom::SubClassOf(
        Concept::Named(root),
        Concept::or([Concept::Named(a), Concept::Named(b)]),
    ));
    ontology.add_axiom(Axiom::SubClassOf(
        Concept::Named(root),
        Concept::or([Concept::Named(a), Concept::Named(c)]),
    ));
    if include_third_obligation {
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::Named(root),
            Concept::or([Concept::Named(b), Concept::Named(c)]),
        ));
    }
    ontology
}

#[test]
fn exact_unary_refutation_is_explainable() {
    let ontology = triangle_case(true);
    assert_eq!(
        AlchReasoner::new(ontology.clone())
            .unwrap()
            .check_consistency(),
        Consistency::Inconsistent
    );
    let proof = sroiq_tableau::services::explain_inconsistency(&ontology)
        .unwrap()
        .expect("the unary refutation must retain its proof");
    assert_eq!(proof.used_axioms().len(), ontology.len());
    assert!(
        proof
            .render()
            .contains("exact finite unary class refutation")
    );
}

#[test]
fn removing_one_obligation_preserves_a_countermodel() {
    assert_eq!(
        AlchReasoner::new(triangle_case(false))
            .unwrap()
            .check_consistency(),
        Consistency::Consistent
    );
}
