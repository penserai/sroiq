use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::{AlchReasoner, Consistency};

fn capacity_ontology(narrow_properties: usize, narrow_upper: u32) -> Ontology {
    let mut ontology = Ontology::new();
    let a = ontology.interner_mut().intern_individual("a");
    let properties: Vec<_> = (0..narrow_properties + 2)
        .map(|i| {
            ontology
                .interner_mut()
                .intern_data_property(&format!("p{i}"))
        })
        .collect();
    for (i, &property) in properties.iter().enumerate() {
        let (lower, upper) = if i < narrow_properties {
            (0, narrow_upper)
        } else {
            (narrow_upper + 1, narrow_upper + 10)
        };
        ontology.add_axiom(Axiom::ClassAssertion(
            Concept::DataSomeValuesFrom(
                property,
                DataRange::Restriction {
                    base: Datatype::Integer,
                    facets: vec![
                        (Facet::MinInclusive, Literal::int_literal(lower.to_string())),
                        (Facet::MaxInclusive, Literal::int_literal(upper.to_string())),
                    ],
                },
            ),
            a,
        ));
    }
    ontology.add_axiom(Axiom::DisjointDataProperties(properties));
    ontology
}

#[test]
fn finite_hall_deficit_is_refuted_before_any_concrete_choice() {
    // Twelve pairwise-disjoint witnesses need twelve distinct values in an
    // eleven-value subset. Two unrelated domains make global union size ample.
    for reverse in [false, true] {
        let original = capacity_ontology(12, 10);
        let ontology = if reverse {
            let mut reordered = Ontology::with_interner(original.interner().clone());
            reordered.extend_axioms(original.axioms_slice().iter().rev().cloned());
            reordered
        } else {
            original
        };
        let mut reasoner = AlchReasoner::new(ontology).unwrap();
        assert_eq!(reasoner.check_consistency(), Consistency::Inconsistent);
        assert_eq!(reasoner.tableau.next_branch_id, 0);
        assert!(!reasoner.tableau.had_datatype_choice);
        assert!(
            reasoner
                .tableau
                .proof
                .iter()
                .all(|(_, proof)| proof.depth == 0)
        );
    }
}

#[test]
fn satisfiable_preflight_preserves_finite_witness_completion() {
    let ontology = capacity_ontology(11, 10);
    let a = ontology.interner().get_individual("a").unwrap();
    let properties: Vec<_> = (0..13)
        .map(|i| {
            ontology
                .interner()
                .get_data_property(&format!("p{i}"))
                .unwrap()
        })
        .collect();
    let mut reasoner = AlchReasoner::new(ontology).unwrap();
    assert_eq!(reasoner.check_consistency(), Consistency::Consistent);
    assert!(!reasoner.tableau.had_datatype_choice);
    let node = reasoner.tableau.abox.node_for_individual(a).unwrap();
    for property in properties {
        assert_eq!(
            reasoner
                .tableau
                .index
                .data_values_for(node, property)
                .count(),
            1
        );
    }
}

#[test]
fn finite_hall_explanation_replays_and_required_premises_can_be_removed() {
    let ontology = capacity_ontology(12, 10);
    let proof = sroiq_tableau::explain_inconsistency(&ontology)
        .unwrap()
        .unwrap();
    let used = proof.used_axioms();
    let mut replay = Ontology::with_interner(ontology.interner().clone());
    replay.extend_axioms(
        ontology
            .axioms()
            .filter(|(id, _)| used.contains(id))
            .map(|(_, axiom)| axiom.clone()),
    );
    assert_eq!(
        AlchReasoner::new(replay).unwrap().check_consistency(),
        Consistency::Inconsistent
    );
    // Each narrow existential and the disjointness axiom is necessary. The
    // two unrelated requirements are permitted in this nonminimal proof.
    for (removed, axiom) in ontology.axioms() {
        if removed.as_u32() >= 12 && !matches!(axiom, Axiom::DisjointDataProperties(_)) {
            continue;
        }
        assert!(used.contains(&removed));
        let mut reduced = Ontology::with_interner(ontology.interner().clone());
        reduced.extend_axioms(
            ontology
                .axioms()
                .filter(|(id, _)| *id != removed)
                .map(|(_, axiom)| axiom.clone()),
        );
        assert_eq!(
            AlchReasoner::new(reduced).unwrap().check_consistency(),
            Consistency::Consistent,
            "removed {removed:?}"
        );
    }
}
