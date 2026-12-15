//! Both edge arrival and later source-type arrival must fire inverse CR4.
use sroiq_syntax::{Axiom, Concept, Ontology, Role, SubRoleExpression};
use sroiq_tableau::ReasonerSession;
use std::collections::BTreeSet;

#[test]
fn inverse_source_growth_is_independent_of_existential_order_and_stays_local() {
    for path in 0..5 {
        for inverse in [false, true] {
            for late in [false, true] {
                let mut o = Ontology::new();
                let [a, b, c, d, e, joined, goal, other] =
                    ["A", "B", "C", "D", "E", "Joined", "Goal", "Other"]
                        .map(|name| o.interner_mut().intern_concept(name));
                let [r, s, t, q, u] = ["r", "s", "t", "q", "u"]
                    .map(|name| Role::Atomic(o.interner_mut().intern_role(name)));
                let target_edge =
                    Axiom::SubClassOf(Concept::named(a), Concept::exists(r, Concept::named(b)));
                let source_growth =
                    Axiom::SubClassOf(Concept::named(a), Concept::exists(t, Concept::named(c)));
                o.extend_axioms(if late {
                    [target_edge, source_growth]
                } else {
                    [source_growth, target_edge]
                });
                o.extend_axioms([
                    Axiom::SubClassOf(Concept::exists(t, Concept::named(c)), Concept::named(d)),
                    Axiom::SubClassOf(Concept::exists(s, Concept::named(d)), Concept::named(e)),
                    Axiom::SubClassOf(
                        Concept::and([Concept::named(b), Concept::named(e)]),
                        Concept::named(joined),
                    ),
                    Axiom::SubClassOf(
                        Concept::exists(r, Concept::named(joined)),
                        Concept::named(goal),
                    ),
                    Axiom::SubClassOf(Concept::named(other), Concept::exists(r, Concept::named(b))),
                ]);
                let inclusion =
                    |sub, sup| Axiom::SubObjectPropertyOf(SubRoleExpression::Role(sub), sup);
                let (inclusions, partners) = match path {
                    0 => (vec![], vec![(r, s)]),
                    1 => (vec![(r, q)], vec![(q, s)]),
                    2 => (vec![(q, s)], vec![(r, q)]),
                    3 => (vec![(r, q), (u, s)], vec![(q, u)]),
                    4 => (vec![], vec![(r, q), (q, u), (u, s)]),
                    _ => unreachable!(),
                };
                for (sub, sup) in inclusions {
                    o.add_axiom(inclusion(sub, sup));
                }
                if inverse {
                    for (role, partner) in partners {
                        o.add_axiom(Axiom::InverseObjectProperties(role, partner));
                    }
                }
                let session = ReasonerSession::from_ontology(o).unwrap();
                let hierarchy = session.classify().unwrap();
                let ancestors = |source| {
                    let mut seen = BTreeSet::new();
                    let mut pending = vec![source];
                    while let Some(class) = pending.pop() {
                        if !seen.insert(class) {
                            continue;
                        }
                        pending.extend(
                            hierarchy
                                .direct_subsumptions
                                .iter()
                                .filter_map(|&(sub, sup)| (sub == class).then_some(sup)),
                        );
                        for group in &hierarchy.equivalence_classes {
                            if group.contains(&class) {
                                pending.extend(group.iter().copied());
                            }
                        }
                    }
                    seen
                };
                assert_eq!(
                    ancestors(a).contains(&goal),
                    inverse,
                    "path={path} late={late}"
                );
                assert!(!ancestors(other).contains(&goal));
                assert!(!ancestors(b).contains(&e));
                assert!(!ancestors(b).contains(&joined));
                assert!(hierarchy.unsatisfiable.is_empty());
                assert_eq!(
                    session.is_named_subsumed_by(a, goal).unwrap().holds(),
                    inverse
                );
            }
        }
    }
}
