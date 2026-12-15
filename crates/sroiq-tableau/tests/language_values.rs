use sroiq_syntax::datatype::{DataRange, Datatype, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::{AlchReasoner, Consistency};

#[test]
fn finite_language_models_match_independent_cardinality_oracle() {
    let tagged = |tag: &str| {
        Literal::typed(
            "hello",
            Datatype::from_iri("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"),
        )
        .with_lang(tag)
    };
    let values = [tagged("en"), tagged("fr"), Literal::string_literal("hello")];
    for allowed in 1u32..8 {
        for forbidden in 0u32..8 {
            for minimum in 1..=3 {
                for functional in [false, true] {
                    let mut o = Ontology::new();
                    let p = o.interner_mut().intern_data_property("p");
                    let a = o.interner_mut().intern_individual("a");
                    let mut candidates: Vec<_> = values
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| allowed & (1 << i) != 0)
                        .map(|(_, value)| value.clone())
                        .collect();
                    if allowed & 1 != 0 {
                        candidates.push(tagged("EN"));
                    }
                    o.add_axiom(Axiom::ClassAssertion(
                        Concept::DataMinCardinality(minimum, p, DataRange::OneOf(candidates)),
                        a,
                    ));
                    if functional {
                        o.add_axiom(Axiom::FunctionalDataProperty(p));
                    }
                    for (i, value) in values.iter().enumerate() {
                        if forbidden & (1 << i) != 0 {
                            o.add_axiom(Axiom::NegativeDataPropertyAssertion(
                                p,
                                a,
                                if i == 0 { tagged("EN") } else { value.clone() },
                            ));
                        }
                    }
                    let satisfiable = (allowed & !forbidden).count_ones() >= minimum
                        && (!functional || minimum <= 1);
                    assert_eq!(
                        AlchReasoner::new(o).unwrap().check_consistency(),
                        if satisfiable {
                            Consistency::Consistent
                        } else {
                            Consistency::Inconsistent
                        },
                        "allowed={allowed} forbidden={forbidden} minimum={minimum} functional={functional}"
                    );
                }
            }
        }
    }
}
