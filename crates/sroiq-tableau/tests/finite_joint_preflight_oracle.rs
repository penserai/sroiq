//! End-to-end finite datatype answers checked against explicit value models.
use sroiq_syntax::datatype::{DataRange, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::{AlchReasoner, Consistency};

const EDGES: [(usize, usize); 3] = [(0, 1), (0, 2), (1, 2)];

fn admits_value_model(domains: [u8; 3], graph: u8) -> bool {
    // All required values live in {0,1,2}. One value per property is a complete
    // model witness for this fragment: no axiom requires any additional value.
    (0..27).any(|encoding| {
        let values = [encoding % 3, (encoding / 3) % 3, encoding / 9];
        values
            .iter()
            .enumerate()
            .all(|(index, value)| domains[index] & (1 << value) != 0)
            && EDGES.iter().enumerate().all(|(index, (left, right))| {
                graph & (1 << index) == 0 || values[*left] != values[*right]
            })
    })
}

fn ontology_for(domains: [u8; 3], graph: u8) -> Ontology {
    let mut ontology = Ontology::new();
    let individual = ontology.interner_mut().intern_individual("a");
    let properties = ["p", "q", "r"].map(|name| ontology.interner_mut().intern_data_property(name));
    for (property, mask) in properties.into_iter().zip(domains) {
        let range = DataRange::OneOf(
            (0..3)
                .filter(|value| mask & (1 << value) != 0)
                .map(|value| Literal::int_literal(value.to_string()))
                .collect(),
        );
        ontology.add_axiom(Axiom::ClassAssertion(
            Concept::data_exists(property, range),
            individual,
        ));
    }
    for (index, (left, right)) in EDGES.into_iter().enumerate() {
        if graph & (1 << index) != 0 {
            ontology.add_axiom(Axiom::DisjointDataProperties(vec![
                properties[left],
                properties[right],
            ]));
        }
    }
    ontology
}

#[test]
fn every_three_property_finite_domain_graph_matches_explicit_models() {
    let mut cases = 0;
    for first in 1..8 {
        for second in 1..8 {
            for third in 1..8 {
                let domains = [first, second, third];
                for graph in 0..8 {
                    let expected = if admits_value_model(domains, graph) {
                        Consistency::Consistent
                    } else {
                        Consistency::Inconsistent
                    };
                    assert_eq!(
                        AlchReasoner::new(ontology_for(domains, graph))
                            .unwrap()
                            .check_consistency(),
                        expected,
                        "domains={domains:?}, graph={graph:03b}"
                    );
                    cases += 1;
                }
            }
        }
    }
    assert_eq!(cases, 2_744);
}
