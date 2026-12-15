//! A shared functional super-role identifies an actual inverse predecessor
//! with a forward witness, without merging their canonical class rows.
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
fn inverse_predecessor_inherits_the_forward_witness_under_functional_superroles() {
    for path in 0..3 {
        for functional in [false, true] {
            let mut o = Ontology::new();
            let [a, b, c, other] =
                ["A", "B", "C", "Other"].map(|name| o.interner_mut().intern_concept(name));
            let [r, inverse, t, f, q, u] = ["r", "inverse", "t", "f", "q", "u"]
                .map(|name| Role::Atomic(o.interner_mut().intern_role(name)));
            o.extend_axioms([
                Axiom::SubClassOf(Concept::named(a), Concept::exists(r, Concept::named(b))),
                Axiom::SubClassOf(Concept::named(b), Concept::exists(t, Concept::named(c))),
                Axiom::SubClassOf(Concept::named(other), Concept::exists(t, Concept::named(b))),
                Axiom::SubObjectPropertyOf(SubRoleExpression::Role(inverse), f),
                Axiom::SubObjectPropertyOf(SubRoleExpression::Role(t), f),
            ]);
            match path {
                0 => {
                    o.add_axiom(Axiom::InverseObjectProperties(r, inverse));
                }
                1 => {
                    o.extend_axioms([
                        Axiom::SubObjectPropertyOf(SubRoleExpression::Role(r), q),
                        Axiom::InverseObjectProperties(q, inverse),
                    ]);
                }
                2 => {
                    o.extend_axioms([
                        Axiom::InverseObjectProperties(r, q),
                        Axiom::InverseObjectProperties(q, u),
                        Axiom::InverseObjectProperties(u, inverse),
                    ]);
                }
                _ => unreachable!(),
            }
            if functional {
                o.add_axiom(Axiom::FunctionalObjectProperty(f));
            }
            let session = ReasonerSession::from_ontology(o).unwrap();
            let hierarchy = session.classify().unwrap();
            assert_eq!(entails(&hierarchy, a, c), functional, "path={path}");
            assert_eq!(
                session.is_named_subsumed_by(a, c).unwrap().holds(),
                functional
            );
            assert!(!entails(&hierarchy, b, c));
            assert!(!entails(&hierarchy, c, a));
            assert!(!entails(&hierarchy, other, c));
            assert!(hierarchy.unsatisfiable.is_empty());
        }
    }
}
