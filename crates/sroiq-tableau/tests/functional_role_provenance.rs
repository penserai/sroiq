use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::{AlchReasoner, Consistency, ForallMode};

fn functional_case(inverse: bool, branch: bool, forbid_spare: bool) -> Ontology {
    let mut o = Ontology::new();
    let r = Role::Atomic(o.interner_mut().intern_role("r"));
    let [a, b, c, x, y] = ["a", "b", "c", "x", "y"].map(|s| o.interner_mut().intern_individual(s));
    o.add_axiom(if inverse {
        Axiom::InverseFunctionalObjectProperty(r)
    } else {
        Axiom::FunctionalObjectProperty(r)
    });
    let edge = |from, to| {
        if inverse {
            Axiom::ObjectPropertyAssertion(r, to, from)
        } else {
            Axiom::ObjectPropertyAssertion(r, from, to)
        }
    };
    o.add_axiom(edge(a, x));
    o.add_axiom(edge(c, y));
    o.add_axiom(Axiom::DifferentIndividuals(vec![x, y]));
    o.add_axiom(Axiom::ClassAssertion(
        if branch {
            Concept::or([Concept::Nominal(a), Concept::Nominal(b)])
        } else {
            Concept::Nominal(a)
        },
        c,
    ));
    if forbid_spare {
        o.add_axiom(edge(b, x));
    }
    o
}

#[test]
fn functional_equalities_keep_branch_causes_and_retry() {
    for inverse in [false, true] {
        for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
            for forbid_spare in [false, true] {
                let mut r = AlchReasoner::new(functional_case(inverse, true, forbid_spare))
                    .unwrap()
                    .with_forall_mode(mode);
                assert_eq!(
                    r.check_consistency(),
                    if forbid_spare {
                        Consistency::Inconsistent
                    } else {
                        Consistency::Consistent
                    }
                );
                assert!(
                    r.search_profile().cdbj_retries > 0,
                    "must exercise retry of a failed equality"
                );
            }
        }
    }
}

#[test]
fn functional_explanations_retain_both_edges_and_identity() {
    for inverse in [false, true] {
        let o = functional_case(inverse, false, false);
        let proof = sroiq_tableau::services::explain_inconsistency(&o)
            .unwrap()
            .unwrap();
        assert_eq!(proof.used_axioms(), o.axioms().map(|(id, _)| id).collect());
        assert!(proof.render().contains("FunctionalEquality"));
        for (removed, _) in o.axioms() {
            let mut subset = Ontology::with_interner(o.interner().clone());
            for (id, axiom) in o.axioms() {
                if id != removed {
                    subset.add_axiom(axiom.clone());
                }
            }
            assert_eq!(
                AlchReasoner::new(subset).unwrap().check_consistency(),
                Consistency::Consistent,
                "inverse={inverse} removed={removed:?}"
            );
        }
    }
}

#[test]
fn inverse_witnesses_enforce_atomic_functionality() {
    for inverse in [false, true] {
        let mut o = Ontology::new();
        let r = Role::Atomic(o.interner_mut().intern_role("r"));
        let a = o.interner_mut().intern_individual("a");
        // Exactly two R^- successors violate inverse functionality of R;
        // express the same constraint as functionality of R^- as well.
        o.add_axiom(if inverse {
            Axiom::FunctionalObjectProperty(r.invert())
        } else {
            Axiom::InverseFunctionalObjectProperty(r)
        });
        o.add_axiom(Axiom::ClassAssertion(
            Concept::at_least(2, r.invert(), Concept::Top),
            a,
        ));
        let proof = sroiq_tableau::services::explain_inconsistency(&o)
            .unwrap()
            .unwrap();
        assert_eq!(proof.used_axioms(), o.axioms().map(|(id, _)| id).collect());
        assert!(proof.render().contains("InverseRoleExpansion"));
    }
}
