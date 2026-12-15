use super::*;
use crate::{
    population::certificate::Direction,
    reasoner::{AlchReasoner, Consistency, ForallMode},
};
use sroiq_syntax::{Axiom, Concept};

fn fixture(
    minimum: u32,
    upper_a: u32,
    upper_b: u32,
    inverse: bool,
) -> (Arc<Ontology>, ConceptName, [ConceptName; 2], Role) {
    let mut source = Ontology::new();
    let [root, a, b] = ["Request", "A", "B"].map(|s| source.interner_mut().intern_concept(s));
    let role = Role::Atomic(source.interner_mut().intern_role("r"));
    let role = if inverse { role.invert() } else { role };
    source.extend_axioms([
        Axiom::SubClassOf(
            Concept::Named(root),
            Concept::AtLeast(minimum, role, Box::new(Concept::Top)),
        ),
        Axiom::SubClassOf(
            Concept::Named(root),
            Concept::Forall(
                role,
                Box::new(Concept::or([Concept::Named(a), Concept::Named(b)])),
            ),
        ),
        Axiom::SubClassOf(
            Concept::Named(root),
            Concept::AtMost(upper_a, role, Box::new(Concept::Named(a))),
        ),
        Axiom::SubClassOf(
            Concept::Named(root),
            Concept::AtMost(upper_b, role, Box::new(Concept::Named(b))),
        ),
    ]);
    (Arc::new(source), root, [a, b], role)
}

#[test]
fn cover_bounds_replay_three_original_premises_without_disjointness() {
    for inverse in [false, true] {
        let (source, root, parts, role) = fixture(2, 1, 1, inverse);
        let analysis = derive(source.clone(), Limits::default());
        assert_eq!(analysis.by_root[&root].len(), 2);
        for bound in &analysis.by_root[&root] {
            assert_eq!(bound.certificate().lower, 1);
            assert_eq!(bound.support().len(), 3);
            assert!(parts.contains(&bound.certificate().filler));
            assert_eq!(bound.certificate().role, role);
            assert!(verify(&source, bound.certificate().clone(), Limits::default()).is_ok());
        }
    }
}

#[test]
fn exhaustive_overlapping_successor_sets_respect_every_accepted_bound() {
    for minimum in 0..=4 {
        for upper_a in 0..=4 {
            for upper_b in 0..=4 {
                let (source, root, [a, _], _) = fixture(minimum, upper_a, upper_b, false);
                let analysis = derive(source, Limits::default());
                for bound in analysis.by_root.get(&root).into_iter().flatten() {
                    // Four distinct successors, with every possible overlapping
                    // A/B interpretation and every possible actual successor set.
                    for successors in 0u32..16 {
                        for a_set in 0u32..16 {
                            for b_set in 0u32..16 {
                                if successors.count_ones() < minimum
                                    || successors & !(a_set | b_set) != 0
                                    || (successors & a_set).count_ones() > upper_a
                                    || (successors & b_set).count_ones() > upper_b
                                {
                                    continue;
                                }
                                let selected = if bound.certificate().filler == a {
                                    a_set
                                } else {
                                    b_set
                                };
                                assert!(
                                    (successors & selected).count_ones()
                                        >= bound.certificate().lower
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn tampered_bounds_source_roles_paths_and_premises_are_rejected() {
    let (source, root, _, role) = fixture(2, 1, 1, false);
    let analysis = derive(source.clone(), Limits::default());
    let original = analysis.by_root[&root][0].certificate().clone();
    let mut corruptions = Vec::new();
    let mut c = original.clone();
    c.lower += 1;
    corruptions.push(c);
    let mut c = original.clone();
    c.role = role.invert();
    corruptions.push(c);
    let mut c = original.clone();
    c.class = c.filler;
    corruptions.push(c);
    let mut c = original.clone();
    c.minimum.direction = Direction::Reverse;
    corruptions.push(c);
    let mut c = original.clone();
    c.cover.conjuncts.push(0);
    corruptions.push(c);
    let mut c = original.clone();
    c.uppers.clear();
    corruptions.push(c);
    let mut c = original.clone();
    c.uppers.push(c.uppers[0].clone());
    corruptions.push(c);
    let mut c = original.clone();
    c.uppers[0] = c.minimum.clone();
    corruptions.push(c);
    for c in corruptions {
        assert!(verify(&source, c, Limits::default()).is_err());
    }
    assert_eq!(
        verify(
            &Arc::new((*source).clone()),
            original.clone(),
            Limits::default()
        ),
        Err(Rejected::WrongSource)
    );
    let limits = Limits {
        work: 0,
        ..Limits::default()
    };
    assert_eq!(verify(&source, original, limits), Err(Rejected::Budget));
    assert!(derive(source, limits).by_root.is_empty());
}

#[test]
fn missing_upper_or_retracted_support_never_produces_a_bound() {
    let (source, root, _, _) = fixture(2, 1, 1, false);
    let analysis = derive(source.clone(), Limits::default());
    let bound = &analysis.by_root[&root][0];
    for removed in bound.support() {
        let mut reduced = Ontology::with_interner(source.interner().clone());
        reduced.extend_axioms(
            source
                .axioms()
                .filter(|(id, _)| id != removed)
                .map(|(_, a)| a.clone()),
        );
        let after = derive(Arc::new(reduced), Limits::default());
        assert!(
            !after
                .by_root
                .get(&root)
                .into_iter()
                .flatten()
                .any(|v| v.certificate().filler == bound.certificate().filler)
        );
    }
}

#[test]
fn upper_sum_does_not_wrap_and_zero_bounds_are_not_existence_claims() {
    let (source, root, _, _) = fixture(u32::MAX, u32::MAX, u32::MAX, false);
    assert!(
        !derive(source, Limits::default())
            .by_root
            .contains_key(&root)
    );
    let (source, root, _, _) = fixture(0, 0, 0, false);
    assert!(
        !derive(source, Limits::default())
            .by_root
            .contains_key(&root)
    );
}

#[test]
fn live_exclusion_closes_in_both_forall_modes_and_both_fact_orders() {
    for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
        for inverse in [false, true] {
            for reverse in [false, true] {
                let (source, root, [a, _], role) = fixture(2, 1, 1, inverse);
                let mut source = (*source).clone();
                let individual = source.interner_mut().intern_individual("x");
                let mut facts = vec![
                    Axiom::ClassAssertion(Concept::Named(root), individual),
                    Axiom::ClassAssertion(
                        Concept::Forall(role, Box::new(Concept::Not(Box::new(Concept::Named(a))))),
                        individual,
                    ),
                ];
                if reverse {
                    facts.reverse();
                }
                source.extend_axioms(facts);
                let mut reasoner = AlchReasoner::new(source)
                    .unwrap()
                    .with_forall_mode(mode)
                    .with_population_reasoning(true);
                assert_eq!(reasoner.check_consistency(), Consistency::Inconsistent);
                assert!(
                    reasoner.search_profile().successor_cover_clashes > 0,
                    "{mode:?} inverse={inverse} reverse={reverse}"
                );
            }
        }
    }
}

#[test]
fn complete_ready_implication_proof_replays_only_the_five_needed_source_axioms() {
    let (source, root, [a, b], role) = fixture(2, 1, 1, false);
    let mut source = (*source).clone();
    let ready = source.interner_mut().intern_concept("Ready");
    source.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::Named(ready),
        Concept::and([
            Concept::exists(role, Concept::Named(a)),
            Concept::exists(role, Concept::Named(b)),
        ]),
    ]));
    let proof = crate::services::explain_named_subsumption(&source, root, ready)
        .unwrap()
        .unwrap();
    let used = proof.used_axioms();
    assert_eq!(
        source.axioms().filter(|(id, _)| used.contains(id)).count(),
        5
    );
    let mut support = Ontology::with_interner(proof.ontology.interner().clone());
    support.extend_axioms(
        proof
            .ontology
            .axioms()
            .filter(|(id, _)| used.contains(id))
            .map(|(_, a)| a.clone()),
    );
    assert_eq!(
        AlchReasoner::new(support).unwrap().check_consistency(),
        Consistency::Inconsistent
    );
    for removed in source.axioms().map(|(id, _)| id) {
        let mut reduced = Ontology::with_interner(source.interner().clone());
        reduced.extend_axioms(
            source
                .axioms()
                .filter(|(id, _)| *id != removed)
                .map(|(_, a)| a.clone()),
        );
        let probe = reduced.interner_mut().intern_individual("denial");
        reduced.add_axiom(Axiom::ClassAssertion(
            Concept::and([Concept::Named(root), Concept::not(Concept::Named(ready))]),
            probe,
        ));
        assert_eq!(
            AlchReasoner::new(reduced).unwrap().check_consistency(),
            Consistency::Consistent
        );
    }
}

#[test]
fn three_part_covers_check_overlaps_and_wide_upper_sums() {
    for (minimum, upper) in [(3, 1), (u32::MAX, u32::MAX)] {
        let mut source = Ontology::new();
        let [root, a, b, c] =
            ["Root", "A", "B", "C"].map(|s| source.interner_mut().intern_concept(s));
        let role = Role::Atomic(source.interner_mut().intern_role("r"));
        source.extend_axioms([
            Axiom::SubClassOf(
                Concept::Named(root),
                Concept::AtLeast(minimum, role, Box::new(Concept::Top)),
            ),
            Axiom::SubClassOf(
                Concept::Named(root),
                Concept::Forall(
                    role,
                    Box::new(Concept::or([
                        Concept::Named(a),
                        Concept::Named(b),
                        Concept::Named(c),
                    ])),
                ),
            ),
            Axiom::SubClassOf(
                Concept::Named(root),
                Concept::AtMost(upper, role, Box::new(Concept::Named(b))),
            ),
            Axiom::SubClassOf(
                Concept::Named(root),
                Concept::AtMost(upper, role, Box::new(Concept::Named(c))),
            ),
        ]);
        let analysis = derive(Arc::new(source), Limits::default());
        if upper == u32::MAX {
            assert!(!analysis.by_root.contains_key(&root));
            continue;
        }
        let bound = &analysis.by_root[&root][0];
        assert_eq!(bound.certificate().filler, a);
        assert_eq!(bound.certificate().lower, 1);
        assert_eq!(bound.support().len(), 4);
        for sets in 0u32..512 {
            let a = sets & 7;
            let b = (sets >> 3) & 7;
            let c = (sets >> 6) & 7;
            if a | b | c == 7 && b.count_ones() <= 1 && c.count_ones() <= 1 {
                assert!(a.count_ones() >= 1);
            }
        }
    }
}
#[test]
fn reverse_equivalence_and_nested_conjuncts_replay_original_paths() {
    let (source, root, _, _) = fixture(2, 1, 1, false);
    let rights: Vec<_> = source
        .axioms()
        .map(|(_, ax)| match ax {
            Axiom::SubClassOf(_, rhs) => rhs.clone(),
            _ => unreachable!(),
        })
        .collect();
    let mut nested = Ontology::with_interner(source.interner().clone());
    nested.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::And(vec![Concept::And(rights)]),
        Concept::Named(root),
    ]));
    let source = Arc::new(nested);
    let analysis = derive(source.clone(), Limits::default());
    assert_eq!(analysis.by_root[&root].len(), 2);
    for bound in &analysis.by_root[&root] {
        assert_eq!(bound.support().len(), 1);
        assert_eq!(bound.certificate().minimum.direction, Direction::Reverse);
        assert_eq!(bound.certificate().minimum.conjuncts.len(), 2);
        assert!(verify(&source, bound.certificate().clone(), Limits::default()).is_ok());
    }
}
