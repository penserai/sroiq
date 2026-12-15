//! Functional successors share a witness-local conjunction. Their canonical
//! classes, other sources, and successors without an identity proof do not.
use sroiq_syntax::{Axiom, Concept, ConceptName, Ontology, Role, SubRoleExpression};
use sroiq_tableau::{ClassHierarchy, ReasonerSession};
use std::collections::BTreeSet;

fn entails(h: &ClassHierarchy, sub: ConceptName, sup: ConceptName) -> bool {
    let mut reached = BTreeSet::new();
    let mut pending = vec![sub];
    while let Some(class) = pending.pop() {
        if !reached.insert(class) {
            continue;
        }
        pending.extend(
            h.direct_subsumptions
                .iter()
                .filter_map(|&(a, b)| (a == class).then_some(b)),
        );
        for group in &h.equivalence_classes {
            if group.contains(&class) {
                pending.extend(group.iter().copied());
            }
        }
    }
    reached.contains(&sup)
}

#[test]
fn functional_successors_close_conjunctions_under_shared_superroles_and_inverses() {
    for mode in 0..3 {
        for functional in [false, true] {
            let mut o = Ontology::new();
            let [a, b, c, joined, goal, other] = ["A", "B", "C", "Joined", "Goal", "Other"]
                .map(|name| o.interner_mut().intern_concept(name));
            let [r, s, f] =
                ["r", "s", "f"].map(|name| Role::Atomic(o.interner_mut().intern_role(name)));
            let second = if mode == 1 { s } else { r };
            o.extend_axioms([
                Axiom::SubClassOf(Concept::named(a), Concept::exists(r, Concept::named(b))),
                Axiom::SubClassOf(
                    Concept::named(a),
                    Concept::exists(second, Concept::named(c)),
                ),
                Axiom::SubClassOf(Concept::named(other), Concept::exists(r, Concept::named(b))),
                Axiom::SubClassOf(
                    Concept::and([Concept::named(b), Concept::named(c)]),
                    Concept::named(joined),
                ),
                Axiom::SubClassOf(
                    Concept::exists(r, Concept::named(joined)),
                    Concept::named(goal),
                ),
            ]);
            if mode == 1 {
                for sub in [r, s] {
                    o.add_axiom(Axiom::SubObjectPropertyOf(SubRoleExpression::Role(sub), f));
                }
            } else if mode == 2 {
                o.add_axiom(Axiom::InverseObjectProperties(r, f));
            }
            if functional {
                o.add_axiom(match mode {
                    1 => Axiom::FunctionalObjectProperty(f),
                    2 => Axiom::InverseFunctionalObjectProperty(f),
                    _ => Axiom::FunctionalObjectProperty(r),
                });
            }
            let session = ReasonerSession::from_ontology(o).unwrap();
            let h = session.classify().unwrap();
            assert_eq!(entails(&h, a, goal), functional, "mode={mode}");
            assert!(!entails(&h, other, goal), "other source mode={mode}");
            assert!(!entails(&h, b, c));
            assert!(!entails(&h, c, b));
            assert!(h.unsatisfiable.is_empty());
            assert_eq!(
                session.is_named_subsumed_by(a, goal).unwrap().holds(),
                functional
            );
        }
    }
}

#[test]
fn same_canonical_target_on_distinct_roles_needs_functionality_to_join_local_types() {
    for functional in [false, true] {
        let mut o = Ontology::new();
        let [a, target, b, c, goal] =
            ["A", "Target", "B", "C", "Goal"].map(|name| o.interner_mut().intern_concept(name));
        let [r, s, f] =
            ["r", "s", "f"].map(|name| Role::Atomic(o.interner_mut().intern_role(name)));
        for (role, filler) in [(r, b), (s, c)] {
            o.extend_axioms([
                Axiom::SubObjectPropertyOf(SubRoleExpression::Role(role), f),
                Axiom::SubClassOf(
                    Concept::named(a),
                    Concept::exists(role, Concept::named(target)),
                ),
                Axiom::SubClassOf(
                    Concept::named(a),
                    Concept::forall(role, Concept::named(filler)),
                ),
            ]);
        }
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(r, Concept::and([Concept::named(b), Concept::named(c)])),
            Concept::named(goal),
        ));
        if functional {
            o.add_axiom(Axiom::FunctionalObjectProperty(f));
        }
        let session = ReasonerSession::from_ontology(o).unwrap();
        let h = session.classify().unwrap();
        assert_eq!(entails(&h, a, goal), functional);
        assert!(!entails(&h, target, b));
        assert!(!entails(&h, target, c));
        assert_eq!(
            session.is_named_subsumed_by(a, goal).unwrap().holds(),
            functional
        );
    }
}

#[test]
fn multiple_universals_close_together_on_one_witness_without_functionality() {
    let mut o = Ontology::new();
    let [a, target, b, c, d, goal] =
        ["A", "Target", "B", "C", "D", "Goal"].map(|name| o.interner_mut().intern_concept(name));
    let r = Role::Atomic(o.interner_mut().intern_role("r"));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(a),
        Concept::exists(r, Concept::named(target)),
    ));
    for filler in [b, c, d] {
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::forall(r, Concept::named(filler)),
        ));
    }
    o.add_axiom(Axiom::SubClassOf(
        Concept::exists(
            r,
            Concept::and([Concept::named(b), Concept::named(c), Concept::named(d)]),
        ),
        Concept::named(goal),
    ));
    let session = ReasonerSession::from_ontology(o).unwrap();
    let h = session.classify().unwrap();
    assert!(entails(&h, a, goal));
    for filler in [b, c, d] {
        assert!(!entails(&h, target, filler));
    }
    assert!(session.is_named_subsumed_by(a, goal).unwrap().holds());
}
