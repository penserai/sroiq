//! Universal propagation retains the role language and every edge of its path.

use std::collections::BTreeSet;

use sroiq_syntax::{
    Axiom, AxiomId, Concept, ConceptName, IndividualName, Ontology, Role, SubRoleExpression,
};
use sroiq_tableau::{AlchReasoner, Consistency, ForallMode, Proof};

const MODES: [ForallMode; 2] = [ForallMode::FullBfs, ForallMode::Incremental];

fn subset(source: &Ontology, kept: &BTreeSet<AxiomId>) -> Ontology {
    let mut replay = Ontology::with_interner(source.interner().clone());
    for (id, axiom) in source.axioms() {
        // Keep source IDs stable without imposing any additional constraint.
        replay.add_axiom(if kept.contains(&id) {
            axiom.clone()
        } else {
            Axiom::SubClassOf(Concept::Top, Concept::Top)
        });
    }
    replay
}

fn refutation_ontology(
    source: &Ontology,
    individual: IndividualName,
    class: ConceptName,
) -> (Ontology, AxiomId) {
    let mut augmented = source.clone();
    let query = augmented.add_axiom(Axiom::ClassAssertion(
        Concept::not(Concept::Named(class)),
        individual,
    ));
    (augmented, query)
}

fn verdict(ontology: &Ontology, mode: ForallMode) -> Consistency {
    AlchReasoner::new(ontology.clone())
        .unwrap()
        .with_forall_mode(mode)
        .check_consistency()
}

fn inconsistency_proof(ontology: &Ontology, mode: ForallMode, context: &str) -> Proof {
    let mut reasoner = AlchReasoner::new(ontology.clone())
        .unwrap()
        .with_forall_mode(mode);
    assert_eq!(
        reasoner.check_consistency(),
        Consistency::Inconsistent,
        "missing refutation: {context}, {mode:?}"
    );
    // Snapshot only existing public explanation state. The expected model
    // and required source set do not depend on the inference algorithm.
    Proof {
        root: reasoner.witness_clash.expect("refutation needs a proof"),
        graph: reasoner.tableau.proof.clone(),
        ontology: ontology.clone(),
        source_origins: reasoner.compiled.source_origins.clone(),
        clause_sources: reasoner
            .compiled
            .absorbed
            .iter()
            .map(|clause| clause.source_axiom)
            .collect(),
    }
}

fn check_support(
    source: &Ontology,
    individual: IndividualName,
    class: ConceptName,
    required: &BTreeSet<AxiomId>,
    context: &str,
) {
    for mode in MODES {
        assert_eq!(verdict(source, mode), Consistency::Consistent, "{context}");
        let (augmented, query) = refutation_ontology(source, individual, class);
        let proof = inconsistency_proof(&augmented, mode, context);
        let mut expected = required.clone();
        expected.insert(query);
        assert_eq!(
            proof.used_axioms(),
            expected,
            "{context}, {mode:?}: {}",
            proof.render()
        );

        let replay = subset(source, required);
        let (augmented_replay, _) = refutation_ontology(&replay, individual, class);
        assert_eq!(
            verdict(&augmented_replay, mode),
            Consistency::Inconsistent,
            "source support must prove the same query: {context}, {mode:?}"
        );
        for necessary in required {
            let mut reduced = required.clone();
            reduced.remove(necessary);
            let (countermodel, _) =
                refutation_ontology(&subset(source, &reduced), individual, class);
            assert_eq!(
                verdict(&countermodel, mode),
                Consistency::Consistent,
                "removing {necessary:?} permits a countermodel: {context}, {mode:?}"
            );
        }
    }
}

fn check_all_support(
    source: &Ontology,
    individual: IndividualName,
    class: ConceptName,
    context: &str,
) {
    let required = source.axioms().map(|(id, _)| id).collect();
    check_support(source, individual, class, &required, context);
}

#[test]
fn a_subrole_refuting_a_disjunct_is_retained_in_either_assertion_order_and_direction() {
    for inverse in [false, true] {
        for reverse in [false, true] {
            let mut ontology = Ontology::new();
            let [a, b] = ["A", "B"].map(|iri| ontology.interner_mut().intern_concept(iri));
            let [left, right] =
                ["left", "right"].map(|iri| ontology.interner_mut().intern_individual(iri));
            let [sub, sup] =
                ["sub", "sup"].map(|iri| Role::Atomic(ontology.interner_mut().intern_role(iri)));
            ontology.add_axiom(Axiom::SubObjectPropertyOf(
                SubRoleExpression::Role(sub),
                sup,
            ));
            let (origin, target, role) = if inverse {
                (right, left, sup.invert())
            } else {
                (left, right, sup)
            };
            let mut assertions = vec![
                Axiom::ClassAssertion(
                    Concept::forall(role, Concept::not(Concept::Named(a))),
                    origin,
                ),
                Axiom::ObjectPropertyAssertion(sub, left, right),
            ];
            if reverse {
                assertions.reverse();
            }
            ontology.extend_axioms(assertions);
            ontology.add_axiom(Axiom::ClassAssertion(
                Concept::or([Concept::Named(a), Concept::Named(b)]),
                target,
            ));
            // Without the inclusion or edge, target may satisfy A rather than
            // B. The universal and disjunction are independently necessary.
            check_all_support(
                &ontology,
                target,
                b,
                &format!("subrole, inverse={inverse}, reverse={reverse}"),
            );
        }
    }
}

#[test]
fn a_three_edge_chain_retains_its_inclusion_and_every_edge_in_both_directions() {
    for inverse in [false, true] {
        for reverse in [false, true] {
            let mut ontology = Ontology::new();
            let class = ontology.interner_mut().intern_concept("Consequence");
            let [a, b, c, d] =
                ["a", "b", "c", "d"].map(|iri| ontology.interner_mut().intern_individual(iri));
            let [s, t, u, r] = ["s", "t", "u", "r"]
                .map(|iri| Role::Atomic(ontology.interner_mut().intern_role(iri)));
            ontology.add_axiom(Axiom::SubObjectPropertyOf(
                SubRoleExpression::Chain(vec![s, t, u]),
                r,
            ));
            let (origin, target, role) = if inverse {
                (d, a, r.invert())
            } else {
                (a, d, r)
            };
            let mut assertions = vec![
                Axiom::ClassAssertion(Concept::forall(role, Concept::Named(class)), origin),
                Axiom::ObjectPropertyAssertion(s, a, b),
                Axiom::ObjectPropertyAssertion(t, b, c),
                Axiom::ObjectPropertyAssertion(u, c, d),
            ];
            if reverse {
                assertions.reverse();
            }
            ontology.extend_axioms(assertions);
            check_all_support(
                &ontology,
                target,
                class,
                &format!("three-edge chain, inverse={inverse}, reverse={reverse}"),
            );
        }
    }
}

#[test]
fn a_transitive_path_retains_transitivity_and_all_three_edges() {
    for inverse in [false, true] {
        for reverse in [false, true] {
            let mut ontology = Ontology::new();
            let class = ontology.interner_mut().intern_concept("Consequence");
            let [a, b, c, d] =
                ["a", "b", "c", "d"].map(|iri| ontology.interner_mut().intern_individual(iri));
            let r = Role::Atomic(ontology.interner_mut().intern_role("r"));
            ontology.add_axiom(Axiom::TransitiveObjectProperty(r));
            let (origin, target, role) = if inverse {
                (d, a, r.invert())
            } else {
                (a, d, r)
            };
            let mut assertions = vec![
                Axiom::ClassAssertion(Concept::forall(role, Concept::Named(class)), origin),
                Axiom::ObjectPropertyAssertion(r, a, b),
                Axiom::ObjectPropertyAssertion(r, b, c),
                Axiom::ObjectPropertyAssertion(r, c, d),
            ];
            if reverse {
                assertions.reverse();
            }
            ontology.extend_axioms(assertions);
            // Removing transitivity permits r to be exactly the three stated
            // pairs. Removing any pair disconnects the required path.
            check_all_support(
                &ontology,
                target,
                class,
                &format!("transitive path, inverse={inverse}, reverse={reverse}"),
            );
        }
    }
}

#[test]
fn role_canonicalization_keeps_equivalence_and_inverse_property_axioms() {
    for inverse_alias in [false, true] {
        for reverse in [false, true] {
            let mut ontology = Ontology::new();
            let class = ontology.interner_mut().intern_concept("Consequence");
            let [a, b] = ["a", "b"].map(|iri| ontology.interner_mut().intern_individual(iri));
            let [s, r] =
                ["s", "r"].map(|iri| Role::Atomic(ontology.interner_mut().intern_role(iri)));
            ontology.add_axiom(if inverse_alias {
                Axiom::InverseObjectProperties(s, r)
            } else {
                Axiom::EquivalentObjectProperties(vec![s, r])
            });
            let (origin, target) = if inverse_alias { (b, a) } else { (a, b) };
            let mut assertions = vec![
                Axiom::ClassAssertion(Concept::forall(r, Concept::Named(class)), origin),
                Axiom::ObjectPropertyAssertion(s, a, b),
            ];
            if reverse {
                assertions.reverse();
            }
            ontology.extend_axioms(assertions);
            check_all_support(
                &ontology,
                target,
                class,
                &format!("role alias, inverse={inverse_alias}, reverse={reverse}"),
            );
        }
    }
}

#[test]
fn a_symmetric_shortcut_retains_its_original_edge_and_property_axiom() {
    for inverse in [false, true] {
        for reverse in [false, true] {
            let mut ontology = Ontology::new();
            let class = ontology.interner_mut().intern_concept("Consequence");
            let [a, b] = ["a", "b"].map(|iri| ontology.interner_mut().intern_individual(iri));
            let r = Role::Atomic(ontology.interner_mut().intern_role("r"));
            ontology.add_axiom(Axiom::SymmetricObjectProperty(r));
            let (origin, target, role) = if inverse {
                (a, b, r.invert())
            } else {
                (b, a, r)
            };
            let mut assertions = vec![
                Axiom::ClassAssertion(Concept::forall(role, Concept::Named(class)), origin),
                Axiom::ObjectPropertyAssertion(r, a, b),
            ];
            if reverse {
                assertions.reverse();
            }
            ontology.extend_axioms(assertions);
            check_all_support(
                &ontology,
                target,
                class,
                &format!("symmetric shortcut, inverse={inverse}, reverse={reverse}"),
            );
        }
    }
}

#[test]
fn unrelated_role_axioms_do_not_become_part_of_a_universal_path_proof() {
    let mut ontology = Ontology::new();
    let class = ontology.interner_mut().intern_concept("Consequence");
    let [a, b] = ["a", "b"].map(|iri| ontology.interner_mut().intern_individual(iri));
    let [s, r, unused, x, y] = ["s", "r", "unused", "x", "y"]
        .map(|iri| Role::Atomic(ontology.interner_mut().intern_role(iri)));
    ontology.add_axiom(Axiom::SubObjectPropertyOf(SubRoleExpression::Role(s), r));
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::forall(r, Concept::Named(class)),
        a,
    ));
    ontology.add_axiom(Axiom::ObjectPropertyAssertion(s, a, b));
    let required = ontology.axioms().map(|(id, _)| id).collect();
    ontology.add_axiom(Axiom::TransitiveObjectProperty(unused));
    ontology.add_axiom(Axiom::EquivalentObjectProperties(vec![x, y]));
    check_support(&ontology, b, class, &required, "unrelated RBox components");
}

#[test]
fn equality_joining_a_chain_retains_the_identity_between_its_edges() {
    for reverse_names in [false, true] {
        for equality_first in [false, true] {
            let mut ontology = Ontology::new();
            let class = ontology.interner_mut().intern_concept("Consequence");
            let names = if reverse_names {
                ["a", "alias", "middle", "c"]
            } else {
                ["a", "middle", "alias", "c"]
            };
            for name in names {
                ontology.interner_mut().intern_individual(name);
            }
            let [a, middle, alias, c] = ["a", "middle", "alias", "c"]
                .map(|name| ontology.interner().get_individual(name).unwrap());
            let [s, t, r] =
                ["s", "t", "r"].map(|iri| Role::Atomic(ontology.interner_mut().intern_role(iri)));
            ontology.add_axiom(Axiom::SubObjectPropertyOf(
                SubRoleExpression::Chain(vec![s, t]),
                r,
            ));
            ontology.add_axiom(Axiom::ClassAssertion(
                Concept::forall(r, Concept::Named(class)),
                a,
            ));
            let equality = Axiom::SameIndividual(vec![middle, alias]);
            if equality_first {
                ontology.add_axiom(equality.clone());
            }
            ontology.add_axiom(Axiom::ObjectPropertyAssertion(s, a, middle));
            ontology.add_axiom(Axiom::ObjectPropertyAssertion(t, alias, c));
            if !equality_first {
                ontology.add_axiom(equality);
            }
            // Without the equality, middle and alias may be distinct, so the
            // two edges need not form one composable path to c.
            check_all_support(
                &ontology,
                c,
                class,
                &format!(
                    "joined path, reverse_names={reverse_names}, equality_first={equality_first}"
                ),
            );
        }
    }
}

#[test]
fn a_universal_asserted_on_a_source_alias_retains_its_identity() {
    for reverse_names in [false, true] {
        for equality_first in [false, true] {
            let mut ontology = Ontology::new();
            let class = ontology.interner_mut().intern_concept("Consequence");
            let names = if reverse_names {
                ["alias", "origin", "target"]
            } else {
                ["origin", "alias", "target"]
            };
            for name in names {
                ontology.interner_mut().intern_individual(name);
            }
            let [origin, alias, target] = ["origin", "alias", "target"]
                .map(|name| ontology.interner().get_individual(name).unwrap());
            let [s, r] =
                ["s", "r"].map(|iri| Role::Atomic(ontology.interner_mut().intern_role(iri)));
            ontology.add_axiom(Axiom::SubObjectPropertyOf(SubRoleExpression::Role(s), r));
            let equality = Axiom::SameIndividual(vec![origin, alias]);
            if equality_first {
                ontology.add_axiom(equality.clone());
            }
            ontology.add_axiom(Axiom::ClassAssertion(
                Concept::forall(r, Concept::Named(class)),
                alias,
            ));
            ontology.add_axiom(Axiom::ObjectPropertyAssertion(s, origin, target));
            if !equality_first {
                ontology.add_axiom(equality);
            }
            check_all_support(
                &ontology,
                target,
                class,
                &format!(
                    "universal source alias, reverse_names={reverse_names}, equality_first={equality_first}"
                ),
            );
        }
    }
}

#[test]
fn cardinality_forced_endpoint_merges_keep_counted_and_excluded_pair_premises() {
    for maximum in [1, 2] {
        for reverse_names in [false, true] {
            for maximum_first in [false, true] {
                let mut ontology = Ontology::new();
                let class = ontology.interner_mut().intern_concept("Consequence");
                for name in ["origin", "control", "end", "third"] {
                    ontology.interner_mut().intern_individual(name);
                }
                for name in if reverse_names {
                    ["right", "left"]
                } else {
                    ["left", "right"]
                } {
                    ontology.interner_mut().intern_individual(name);
                }
                let [origin, control, end, third, left, right] =
                    ["origin", "control", "end", "third", "left", "right"]
                        .map(|name| ontology.interner().get_individual(name).unwrap());
                let [s, t, r, p] = ["s", "t", "r", "p"]
                    .map(|iri| Role::Atomic(ontology.interner_mut().intern_role(iri)));
                ontology.add_axiom(Axiom::SubObjectPropertyOf(
                    SubRoleExpression::Chain(vec![s, t]),
                    r,
                ));
                ontology.add_axiom(Axiom::ClassAssertion(
                    Concept::forall(r, Concept::Named(class)),
                    origin,
                ));
                let mut assertions = vec![
                    Axiom::ClassAssertion(Concept::at_most(maximum, p, Concept::Top), control),
                    Axiom::ObjectPropertyAssertion(p, control, left),
                    Axiom::ObjectPropertyAssertion(p, control, right),
                    Axiom::ObjectPropertyAssertion(s, origin, left),
                    Axiom::ObjectPropertyAssertion(t, right, end),
                ];
                if maximum == 2 {
                    assertions.extend([
                        Axiom::ObjectPropertyAssertion(p, control, third),
                        Axiom::DifferentIndividuals(vec![left, third]),
                        Axiom::DifferentIndividuals(vec![right, third]),
                    ]);
                }
                if !maximum_first {
                    assertions.reverse();
                }
                ontology.extend_axioms(assertions);
                // Maximum one forces the two counted endpoints equal. For
                // maximum two, three counted endpoints and the two excluded
                // pairs leave the same unique merge. Removing either explicit
                // inequality permits a different merge that leaves the path
                // disconnected; every counted edge is also necessary.
                check_all_support(
                    &ontology,
                    end,
                    class,
                    &format!(
                        "forced maximum={maximum}, reverse_names={reverse_names}, maximum_first={maximum_first}"
                    ),
                );
            }
        }
    }
}

#[test]
fn deterministic_cardinality_propagation_does_not_select_an_unforced_equality() {
    use sroiq_syntax::{DependencySet, Polarity, RoleName};
    use sroiq_tableau::{GroundAtom, Justification, Tableau, rules::fire_at_most};

    let mut tableau = Tableau::new();
    let origin = tableau.create_blockable_node();
    let successors = std::array::from_fn::<_, 3, _>(|_| tableau.create_blockable_node());
    let role = Role::Atomic(RoleName::from_raw(0));
    let source = tableau
        .assert_ground(
            GroundAtom::Concept {
                c: ConceptName::from_raw(0),
                polarity: Polarity::Pos,
                n: origin,
            },
            DependencySet::empty(),
            Justification::Asserted {
                axiom: AxiomId::from_raw(0),
            },
        )
        .proof_id()
        .unwrap();
    for (index, successor) in successors.into_iter().enumerate() {
        tableau.add_edge(origin, role, successor);
        tableau.assert_ground(
            GroundAtom::Role {
                r: role,
                from: origin,
                to: successor,
            },
            DependencySet::empty(),
            Justification::Asserted {
                axiom: AxiomId::from_raw(index as u32 + 1),
            },
        );
    }
    // Any of the three pairs can coincide in a model. A deterministic
    // propagation rule must defer this choice to the branching search.
    assert!(fire_at_most(&mut tableau, origin, 2, role, &Concept::Top, source).is_none());
    for successor in successors {
        assert_eq!(tableau.abox.canonical(successor), successor);
    }
    assert!(tableau.clashes.is_empty());
}

#[test]
fn a_self_edge_has_a_proof_before_its_domain_can_trigger_a_universal() {
    for reverse in [false, true] {
        let mut ontology = Ontology::new();
        let [trigger, class] =
            ["Trigger", "Consequence"].map(|iri| ontology.interner_mut().intern_concept(iri));
        let individual = ontology.interner_mut().intern_individual("a");
        let r = Role::Atomic(ontology.interner_mut().intern_role("r"));
        let mut axioms = [
            Axiom::ObjectPropertyDomain(r, Concept::Named(trigger)),
            Axiom::SubClassOf(
                Concept::Named(trigger),
                Concept::forall(r, Concept::Named(class)),
            ),
            Axiom::ClassAssertion(Concept::has_self(r), individual),
        ];
        if reverse {
            axioms.reverse();
        }
        ontology.extend_axioms(axioms);
        check_all_support(
            &ontology,
            individual,
            class,
            &format!("self/domain/universal, reverse={reverse}"),
        );
    }
}

#[test]
fn a_bottom_filler_clash_keeps_the_whole_role_path_certificate() {
    for inverse in [false, true] {
        for reverse in [false, true] {
            let mut ontology = Ontology::new();
            let [a, b, c] =
                ["a", "b", "c"].map(|iri| ontology.interner_mut().intern_individual(iri));
            let [s, t, r] =
                ["s", "t", "r"].map(|iri| Role::Atomic(ontology.interner_mut().intern_role(iri)));
            ontology.add_axiom(Axiom::SubObjectPropertyOf(
                SubRoleExpression::Chain(vec![s, t]),
                r,
            ));
            let (origin, role) = if inverse { (c, r.invert()) } else { (a, r) };
            let mut assertions = vec![
                Axiom::ClassAssertion(Concept::forall(role, Concept::Bottom), origin),
                Axiom::ObjectPropertyAssertion(s, a, b),
                Axiom::ObjectPropertyAssertion(t, b, c),
            ];
            if reverse {
                assertions.reverse();
            }
            ontology.extend_axioms(assertions);
            let required: BTreeSet<_> = ontology.axioms().map(|(id, _)| id).collect();
            let context = format!("bottom path, inverse={inverse}, reverse={reverse}");
            for mode in MODES {
                let proof = inconsistency_proof(&ontology, mode, &context);
                assert_eq!(
                    proof.used_axioms(),
                    required,
                    "{context}: {}",
                    proof.render()
                );
                assert_eq!(
                    verdict(&subset(&ontology, &required), mode),
                    Consistency::Inconsistent
                );
                for necessary in &required {
                    let mut reduced = required.clone();
                    reduced.remove(necessary);
                    assert_eq!(
                        verdict(&subset(&ontology, &reduced), mode),
                        Consistency::Consistent,
                        "removing {necessary:?} breaks the clash: {context}, {mode:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn an_accepted_path_beyond_the_certificate_bound_reports_unknown() {
    let mut ontology = Ontology::new();
    let class = ontology.interner_mut().intern_concept("Consequence");
    let [s, r] = ["s", "r"].map(|iri| Role::Atomic(ontology.interner_mut().intern_role(iri)));
    let length = sroiq_rbox::provenance::MAX_ROLE_PROOF_WORD + 1;
    ontology.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Chain(vec![s; length]),
        r,
    ));
    let nodes: Vec<_> = (0..=length)
        .map(|index| {
            ontology
                .interner_mut()
                .intern_individual(&format!("n{index}"))
        })
        .collect();
    for edge in nodes.windows(2) {
        ontology.add_axiom(Axiom::ObjectPropertyAssertion(s, edge[0], edge[1]));
    }
    // Edges precede the universal, so this is one linear accepted path rather
    // than a sequence of repeated growing-path searches. No shorter word is
    // accepted by this exact-length role inclusion.
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::forall(r, Concept::Named(class)),
        nodes[0],
    ));
    for mode in MODES {
        let mut reasoner = AlchReasoner::new(ontology.clone())
            .unwrap()
            .with_forall_mode(mode);
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Unknown,
            "{mode:?}"
        );
        assert!(reasoner.witness_clash.is_none(), "{mode:?}");
    }
}

#[test]
fn a_branch_local_merge_closing_a_forbidden_path_can_be_rolled_back() {
    let mut ontology = Ontology::new();
    let [a, b, safe] = ["A", "B", "Safe"].map(|iri| ontology.interner_mut().intern_concept(iri));
    let [origin, middle, alias, target] = ["origin", "middle", "alias", "target"]
        .map(|iri| ontology.interner_mut().intern_individual(iri));
    let [s, t, r, spare] =
        ["s", "t", "r", "spare"].map(|iri| Role::Atomic(ontology.interner_mut().intern_role(iri)));
    ontology.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Chain(vec![s, t]),
        r,
    ));
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::forall(r, Concept::not(Concept::Named(a))),
        origin,
    ));
    ontology.add_axiom(Axiom::ObjectPropertyAssertion(s, origin, middle));
    ontology.add_axiom(Axiom::ObjectPropertyAssertion(t, alias, target));
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::or([Concept::Named(a), Concept::Named(b)]),
        target,
    ));
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::not(Concept::Named(b)),
        target,
    ));
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::or([Concept::Nominal(middle), Concept::Named(safe)]),
        alias,
    ));
    let required = ontology.axioms().map(|(id, _)| id).collect();
    // This satisfiable existential makes the public sparse-first scheduler
    // try the nominal alternative first. It is irrelevant to Safe(alias)'s
    // entailment and must not enter the source certificate for that query.
    ontology.add_axiom(Axiom::SubClassOf(
        Concept::Named(safe),
        Concept::exists(spare, Concept::Top),
    ));
    for mode in MODES {
        let mut reasoner = AlchReasoner::new(ontology.clone())
            .unwrap()
            .with_forall_mode(mode);
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Consistent,
            "{mode:?}"
        );
        assert!(reasoner.search_profile().cdbj_retries > 0, "{mode:?}");
        let [origin_node, middle_node, alias_node, target_node] = [origin, middle, alias, target]
            .map(|name| reasoner.tableau.abox.node_for_individual(name).unwrap());
        assert_ne!(middle_node, alias_node, "failed merge survived: {mode:?}");
        for (from, role, to) in [(origin_node, s, middle_node), (alias_node, t, target_node)] {
            assert!(
                reasoner
                    .tableau
                    .abox
                    .successors(from, role)
                    .any(|n| n == to),
                "surviving path leg was removed: {mode:?}"
            );
            assert!(reasoner.tableau.index.edge_proof(from, to, role).is_some());
        }
        assert!(
            !reasoner
                .tableau
                .abox
                .successors(origin_node, r)
                .any(|n| n == target_node),
            "failed branch's derived shortcut survived in the graph: {mode:?}"
        );
        assert!(
            reasoner
                .tableau
                .index
                .edge_proof(origin_node, target_node, r)
                .is_none(),
            "failed branch's derived shortcut survived in the proof index: {mode:?}"
        );
    }
    // A model keeps middle and alias distinct, sets A(target) and Safe(alias),
    // and supplies the harmless spare edge. The failed merge's universal
    // consequence and its dependencies must not survive into this model.
    check_support(
        &ontology,
        alias,
        safe,
        &required,
        "branch-local joined path",
    );
}
