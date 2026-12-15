//! Later canonical consequences must revisit witness-local conjunctions.
use sroiq_syntax::{Axiom, Concept, ConceptName, Ontology, Role};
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
fn locally_derived_type_tracks_late_canonical_consequences() {
    for inverse in [false, true] {
        for joined_successors in [false, true] {
            let mut o = Ontology::new();
            let [a, b, c, joined, e, f, h, grown, goal, other, d] = [
                "A", "B", "C", "Joined", "E", "F", "H", "Grown", "Goal", "Other", "D",
            ]
            .map(|name| o.interner_mut().intern_concept(name));
            let [r, s, t] =
                ["r", "s", "t"].map(|name| Role::Atomic(o.interner_mut().intern_role(name)));
            o.extend_axioms([
                Axiom::SubClassOf(Concept::named(a), Concept::exists(r, Concept::named(b))),
                Axiom::SubClassOf(Concept::named(other), Concept::exists(r, Concept::named(b))),
                Axiom::SubClassOf(
                    Concept::and([Concept::named(b), Concept::named(c)]),
                    Concept::named(joined),
                ),
                Axiom::SubClassOf(
                    Concept::named(joined),
                    Concept::exists(t, Concept::named(e)),
                ),
                Axiom::SubClassOf(
                    Concept::named(joined),
                    Concept::exists(t, Concept::named(f)),
                ),
                Axiom::SubClassOf(
                    Concept::and([Concept::named(e), Concept::named(f)]),
                    Concept::named(h),
                ),
                Axiom::SubClassOf(Concept::exists(t, Concept::named(h)), Concept::named(grown)),
                Axiom::SubClassOf(
                    Concept::exists(r, Concept::named(grown)),
                    Concept::named(goal),
                ),
            ]);
            if inverse {
                o.extend_axioms([
                    Axiom::SubClassOf(Concept::named(a), Concept::named(d)),
                    Axiom::InverseObjectProperties(r, s),
                    Axiom::SubClassOf(Concept::exists(s, Concept::named(d)), Concept::named(c)),
                ]);
            } else {
                o.extend_axioms([
                    Axiom::SubClassOf(Concept::named(a), Concept::exists(r, Concept::named(c))),
                    Axiom::FunctionalObjectProperty(r),
                ]);
            }
            if joined_successors {
                o.add_axiom(Axiom::FunctionalObjectProperty(t));
            }
            let session = ReasonerSession::from_ontology(o).unwrap();
            let hierarchy = session.classify().unwrap();
            assert_eq!(
                entails(&hierarchy, a, goal),
                joined_successors,
                "inverse={inverse}"
            );
            assert_eq!(
                session.is_named_subsumed_by(a, goal).unwrap().holds(),
                joined_successors
            );
            assert!(!entails(&hierarchy, other, goal));
            assert!(!entails(&hierarchy, b, joined));
            assert!(!entails(&hierarchy, c, joined));
            assert!(hierarchy.unsatisfiable.is_empty());
        }
    }
}
