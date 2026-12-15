//! Absorbed role and nominal rules retain source axioms and triggering evidence.

use std::collections::BTreeSet;

use sroiq_syntax::{Axiom, AxiomId, Concept, ConceptName, IndividualName, Ontology, Role};
use sroiq_tableau::{AlchReasoner, Consistency, EntailmentQuery, explain_instance};

fn support_subset(source: &Ontology, kept: &BTreeSet<AxiomId>) -> Ontology {
    let mut subset = Ontology::with_interner(source.interner().clone());
    for (id, axiom) in source.axioms() {
        subset.add_axiom(if kept.contains(&id) {
            axiom.clone()
        } else {
            Axiom::SubClassOf(Concept::Top, Concept::Top)
        });
    }
    subset
}

fn check_necessary_support(
    source: &Ontology,
    individual: IndividualName,
    class: ConceptName,
    context: &str,
) {
    assert_eq!(
        AlchReasoner::new(source.clone())
            .unwrap()
            .check_consistency(),
        Consistency::Consistent,
        "{context}"
    );
    let query = EntailmentQuery::Instance {
        individual,
        concept: Concept::Named(class),
    };
    assert!(
        query.evaluate(source).unwrap(),
        "missing entailment: {context}"
    );
    let proof = explain_instance(source, individual, &Concept::Named(class))
        .unwrap()
        .unwrap_or_else(|| panic!("the absorbed consequence needs an explanation: {context}"));
    let support: BTreeSet<_> = proof
        .used_axioms()
        .into_iter()
        .filter(|id| source.axiom(*id).is_some())
        .collect();
    let all_source: BTreeSet<_> = source.axioms().map(|(id, _)| id).collect();
    assert_eq!(support, all_source, "{context}: {}", proof.render());
    assert!(query.evaluate(&support_subset(source, &support)).unwrap());
    for necessary in &all_source {
        let mut reduced = support.clone();
        reduced.remove(necessary);
        assert!(
            !query.evaluate(&support_subset(source, &reduced)).unwrap(),
            "removing {necessary:?} must break the entailment"
        );
    }
}

#[test]
fn direct_and_inverse_domains_and_ranges_include_the_edge_and_schema_axiom() {
    for inverse in [false, true] {
        for range in [false, true] {
            let mut ontology = Ontology::new();
            let class = ontology.interner_mut().intern_concept("Consequence");
            let property = ontology.interner_mut().intern_role("r");
            let [a, b] = ["a", "b"].map(|iri| ontology.interner_mut().intern_individual(iri));
            let role = if inverse {
                Role::Inverse(property)
            } else {
                Role::Atomic(property)
            };
            ontology.add_axiom(if range {
                Axiom::ObjectPropertyRange(role, Concept::Named(class))
            } else {
                Axiom::ObjectPropertyDomain(role, Concept::Named(class))
            });
            ontology.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(property), a, b));
            let target = if range != inverse { b } else { a };
            check_necessary_support(
                &ontology,
                target,
                class,
                &format!("inverse={inverse}, range={range}"),
            );
        }
    }
}

#[test]
fn existential_absorption_includes_schema_edge_and_filler_in_both_directions() {
    for inverse in [false, true] {
        for filler_first in [false, true] {
            let mut ontology = Ontology::new();
            let [filler, conclusion] =
                ["Filler", "Consequence"].map(|iri| ontology.interner_mut().intern_concept(iri));
            let property = ontology.interner_mut().intern_role("r");
            let [a, b] = ["a", "b"].map(|iri| ontology.interner_mut().intern_individual(iri));
            let role = if inverse {
                Role::Inverse(property)
            } else {
                Role::Atomic(property)
            };
            let (root, target) = if inverse { (b, a) } else { (a, b) };
            ontology.add_axiom(Axiom::SubClassOf(
                Concept::exists(role, Concept::Named(filler)),
                Concept::Named(conclusion),
            ));
            let mut assertions = [
                Axiom::ObjectPropertyAssertion(Role::Atomic(property), a, b),
                Axiom::ClassAssertion(Concept::Named(filler), target),
            ];
            if filler_first {
                assertions.reverse();
            }
            ontology.extend_axioms(assertions);
            check_necessary_support(
                &ontology,
                root,
                conclusion,
                &format!("inverse={inverse}, filler_first={filler_first}"),
            );
        }
    }
}

#[test]
fn an_existing_self_edge_can_acquire_its_existential_filler_later() {
    for inverse in [false, true] {
        let mut ontology = Ontology::new();
        let [trigger, filler, conclusion] = ["Trigger", "Filler", "Consequence"]
            .map(|iri| ontology.interner_mut().intern_concept(iri));
        let property = ontology.interner_mut().intern_role("r");
        let individual = ontology.interner_mut().intern_individual("a");
        let role = if inverse {
            Role::Inverse(property)
        } else {
            Role::Atomic(property)
        };
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::exists(role, Concept::Named(filler)),
            Concept::Named(conclusion),
        ));
        ontology.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(property),
            individual,
            individual,
        ));
        ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(trigger), individual));
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::Named(trigger),
            Concept::Named(filler),
        ));
        check_necessary_support(
            &ontology,
            individual,
            conclusion,
            &format!("self edge, inverse={inverse}"),
        );
    }
}

#[test]
fn existential_absorption_keeps_the_equality_that_connects_a_filler_alias() {
    for inverse in [false, true] {
        for nominal_assertion in [false, true] {
            let mut ontology = Ontology::new();
            let [filler, conclusion] =
                ["Filler", "Consequence"].map(|iri| ontology.interner_mut().intern_concept(iri));
            let property = ontology.interner_mut().intern_role("r");
            let [a, b, alias] =
                ["a", "b", "alias"].map(|iri| ontology.interner_mut().intern_individual(iri));
            let role = if inverse {
                Role::Inverse(property)
            } else {
                Role::Atomic(property)
            };
            let (root, target) = if inverse { (b, a) } else { (a, b) };
            ontology.add_axiom(Axiom::SubClassOf(
                Concept::exists(role, Concept::Named(filler)),
                Concept::Named(conclusion),
            ));
            ontology.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(property), a, b));
            ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(filler), alias));
            ontology.add_axiom(if nominal_assertion {
                Axiom::ClassAssertion(Concept::Nominal(alias), target)
            } else {
                Axiom::SameIndividual(vec![target, alias])
            });
            check_necessary_support(
                &ontology,
                root,
                conclusion,
                &format!("inverse={inverse}, nominal_assertion={nominal_assertion}"),
            );
        }
    }
}

#[test]
fn a_failed_branch_with_absorbed_facts_can_backtrack_to_a_safe_disjunct() {
    for inverse in [false, true] {
        for shape in 0..3 {
            for reverse in [false, true] {
                let mut ontology = Ontology::new();
                let [filler, bad, safe] = ["Filler", "Bad", "Safe"]
                    .map(|iri| ontology.interner_mut().intern_concept(iri));
                let property = ontology.interner_mut().intern_role("r");
                let individual = ontology.interner_mut().intern_individual("a");
                let role = if inverse {
                    Role::Inverse(property)
                } else {
                    Role::Atomic(property)
                };
                ontology.add_axiom(match shape {
                    0 => Axiom::ObjectPropertyDomain(role, Concept::Named(bad)),
                    1 => Axiom::ObjectPropertyRange(role, Concept::Named(bad)),
                    _ => Axiom::SubClassOf(
                        Concept::exists(role, Concept::Named(filler)),
                        Concept::Named(bad),
                    ),
                });
                ontology.add_axiom(Axiom::SubClassOf(Concept::Named(bad), Concept::Bottom));
                let mut alternatives = vec![
                    Concept::exists(
                        role,
                        if shape == 2 {
                            Concept::Named(filler)
                        } else {
                            Concept::Top
                        },
                    ),
                    Concept::Named(safe),
                ];
                if reverse {
                    alternatives.reverse();
                }
                ontology.add_axiom(Axiom::ClassAssertion(Concept::Or(alternatives), individual));
                // A model with Safe(a) and an empty role survives. A branch-local
                // edge/filler must never make Bad unconditional across rollback.
                check_necessary_support(
                    &ontology,
                    individual,
                    safe,
                    &format!("inverse={inverse}, shape={shape}, reverse={reverse}"),
                );
            }
        }
    }
}

#[test]
fn nominal_subclass_seeds_and_conjuncts_preserve_source_and_alias_evidence() {
    for conjunctive in [false, true] {
        for alias in [false, true] {
            let mut ontology = Ontology::new();
            let [class, other] =
                ["Consequence", "Other"].map(|iri| ontology.interner_mut().intern_concept(iri));
            let [a, b] = ["a", "b"].map(|iri| ontology.interner_mut().intern_individual(iri));
            ontology.add_axiom(Axiom::SubClassOf(
                Concept::Nominal(a),
                if conjunctive {
                    Concept::and([Concept::Named(class), Concept::Named(other)])
                } else {
                    Concept::Named(class)
                },
            ));
            if alias {
                ontology.add_axiom(Axiom::SameIndividual(vec![a, b]));
            }
            check_necessary_support(
                &ontology,
                if alias { b } else { a },
                class,
                &format!("nominal subclass, conjunctive={conjunctive}, alias={alias}"),
            );
        }
    }
}
