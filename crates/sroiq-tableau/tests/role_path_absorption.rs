//! Role-path consequences must survive absorption even without materialized head edges.

use sroiq_syntax::{
    Axiom, Concept, ConceptName, IndividualName, Ontology, Role, SubRoleExpression,
};
use sroiq_tableau::{
    AlchReasoner, CompiledOntology, Consistency, DefinitionPreparation, ForallMode,
};
use std::sync::Arc;

#[derive(Clone, Copy, Debug)]
enum Consequence {
    Domain,
    Range,
    Exists,
}

fn fixture(
    length: usize,
    inverse_parts: bool,
    inverse_head: bool,
    inverse_rule: bool,
    self_loop: bool,
    consequence: Consequence,
) -> (Ontology, IndividualName, ConceptName) {
    let mut source = Ontology::new();
    let goal = source.interner_mut().intern_concept("Goal");
    let filler = source.interner_mut().intern_concept("Filler");
    let head = source.interner_mut().intern_role("head");
    let roles: Vec<_> = (0..length)
        .map(|i| {
            let name = source.interner_mut().intern_role(&format!("r{i}"));
            if inverse_parts && i % 2 == 0 {
                Role::Inverse(name)
            } else {
                Role::Atomic(name)
            }
        })
        .collect();
    let nodes: Vec<_> = (0..=length)
        .map(|i| {
            source.interner_mut().intern_individual(&if self_loop {
                "i".into()
            } else {
                format!("i{i}")
            })
        })
        .collect();
    let head = if inverse_head {
        Role::Inverse(head)
    } else {
        Role::Atomic(head)
    };
    source.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Chain(roles.clone()),
        head,
    ));
    let rule_role = if inverse_rule { head.invert() } else { head };
    // Rule roles are relative to the asserted chain head, including both inversions.
    let (root, target) = if inverse_rule {
        (nodes[length], nodes[0])
    } else {
        (nodes[0], nodes[length])
    };
    let conclusion = match consequence {
        Consequence::Domain => {
            source.add_axiom(Axiom::ObjectPropertyDomain(rule_role, Concept::Named(goal)));
            root
        }
        Consequence::Range => {
            source.add_axiom(Axiom::ObjectPropertyRange(rule_role, Concept::Named(goal)));
            target
        }
        Consequence::Exists => {
            source.add_axiom(Axiom::SubClassOf(
                Concept::exists(rule_role, Concept::Named(filler)),
                Concept::Named(goal),
            ));
            source.add_axiom(Axiom::ClassAssertion(Concept::Named(filler), target));
            root
        }
    };
    for (i, role) in roles.into_iter().enumerate() {
        source.add_axiom(Axiom::ObjectPropertyAssertion(role, nodes[i], nodes[i + 1]));
    }
    (source, conclusion, goal)
}

fn check(source: &Ontology, expected: Consistency, context: &str) {
    for policy in [
        DefinitionPreparation::Original,
        DefinitionPreparation::BoundedExpansion,
        DefinitionPreparation::Shared,
        DefinitionPreparation::Adaptive,
    ] {
        let compiled = Arc::new(
            CompiledOntology::compile_with_definition_preparation(source.clone(), policy).unwrap(),
        );
        for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
            assert_eq!(
                AlchReasoner::for_compiled(compiled.clone())
                    .with_forall_mode(mode)
                    .check_consistency(),
                expected,
                "{context}, {policy:?}, {mode:?}"
            );
        }
    }
}

#[test]
fn chain_domain_range_and_existential_consequences_are_complete() {
    for length in [2, 3, 5] {
        for inverse_parts in [false, true] {
            for inverse_head in [false, true] {
                for inverse_rule in [false, true] {
                    for self_loop in [false, true] {
                        for consequence in
                            [Consequence::Domain, Consequence::Range, Consequence::Exists]
                        {
                            let context = format!(
                                "length={length}, inverse_parts={inverse_parts}, inverse_head={inverse_head}, inverse_rule={inverse_rule}, self_loop={self_loop}, {consequence:?}"
                            );
                            let (source, individual, goal) = fixture(
                                length,
                                inverse_parts,
                                inverse_head,
                                inverse_rule,
                                self_loop,
                                consequence,
                            );
                            check(&source, Consistency::Consistent, &context);
                            let mut denied = source.clone();
                            denied.add_axiom(Axiom::ClassAssertion(
                                Concept::not(Concept::Named(goal)),
                                individual,
                            ));
                            check(&denied, Consistency::Inconsistent, &context);
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn role_path_explanations_replay_only_original_necessary_premises() {
    use sroiq_tableau::{EntailmentQuery, explain_instance};
    use std::collections::BTreeSet;
    for inverse_parts in [false, true] {
        for inverse_head in [false, true] {
            for consequence in [Consequence::Domain, Consequence::Range, Consequence::Exists] {
                let (source, individual, goal) =
                    fixture(3, inverse_parts, inverse_head, true, false, consequence);
                let query = EntailmentQuery::Instance {
                    individual,
                    concept: Concept::Named(goal),
                };
                let proof = explain_instance(&source, individual, &Concept::Named(goal))
                    .unwrap()
                    .unwrap();
                let support: BTreeSet<_> = proof
                    .used_axioms()
                    .into_iter()
                    .filter(|id| source.axiom(*id).is_some())
                    .collect();
                let expected: BTreeSet<_> = source.axioms().map(|(id, _)| id).collect();
                assert_eq!(
                    support,
                    expected,
                    "{inverse_parts}, {inverse_head}, {consequence:?}: {}",
                    proof.render()
                );
                for removed in std::iter::once(None).chain(expected.iter().copied().map(Some)) {
                    let mut reduced = Ontology::with_interner(source.interner().clone());
                    for (id, axiom) in source.axioms() {
                        reduced.add_axiom(if Some(id) == removed {
                            Axiom::SubClassOf(Concept::Top, Concept::Top)
                        } else {
                            axiom.clone()
                        });
                    }
                    assert_eq!(
                        query.evaluate(&reduced).unwrap(),
                        removed.is_none(),
                        "removing {removed:?} must break entailment"
                    );
                }
            }
        }
    }
}

#[test]
fn negative_role_assertions_refute_unmaterialized_chain_heads() {
    for inverse_parts in [false, true] {
        for inverse_head in [false, true] {
            let (mut source, _, _) = fixture(
                3,
                inverse_parts,
                inverse_head,
                false,
                false,
                Consequence::Domain,
            );
            let head = source.interner_mut().intern_role("head");
            let a = source.interner_mut().intern_individual("i0");
            let b = source.interner_mut().intern_individual("i3");
            let role = if inverse_head {
                Role::Inverse(head)
            } else {
                Role::Atomic(head)
            };
            source.add_axiom(Axiom::NegativeObjectPropertyAssertion(role, a, b));
            check(
                &source,
                Consistency::Inconsistent,
                "negative role assertion on a chain head",
            );
        }
    }
}

#[test]
fn inverse_role_hierarchy_consequences_keep_general_clauses() {
    for form in 0..4 {
        let mut source = Ontology::new();
        let goal = source.interner_mut().intern_concept("Goal");
        let r = source.interner_mut().intern_role("r");
        let s = source.interner_mut().intern_role("s");
        let a = source.interner_mut().intern_individual("a");
        let b = source.interner_mut().intern_individual("b");
        let axiom = match form {
            0 => Axiom::SubObjectPropertyOf(
                SubRoleExpression::Role(Role::Inverse(r)),
                Role::Atomic(s),
            ),
            1 => Axiom::SubObjectPropertyOf(
                SubRoleExpression::Role(Role::Atomic(r)),
                Role::Inverse(s),
            ),
            2 => Axiom::EquivalentObjectProperties(vec![Role::Atomic(r), Role::Inverse(s)]),
            _ => Axiom::InverseObjectProperties(Role::Inverse(r), Role::Atomic(s)),
        };
        source.add_axiom(axiom);
        source.add_axiom(Axiom::ObjectPropertyDomain(
            Role::Atomic(s),
            Concept::Named(goal),
        ));
        source.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), a, b));
        check(
            &source,
            Consistency::Consistent,
            "inverse hierarchy control",
        );
        source.add_axiom(Axiom::ClassAssertion(
            Concept::not(Concept::Named(goal)),
            if form == 3 { a } else { b },
        ));
        check(
            &source,
            Consistency::Inconsistent,
            "inverse hierarchy denial",
        );
    }
}
