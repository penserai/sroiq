use sroiq_syntax::{Axiom, Concept, IndividualName, Ontology, Role};
use sroiq_tableau::precondition::{AboxDelta, PreconditionAtom};
use sroiq_tableau::{Consistency, ReasonerSession};

fn fixture(slow: bool) -> (Ontology, Role, IndividualName, IndividualName) {
    let mut o = Ontology::new();
    let r = Role::Atomic(o.interner_mut().intern_role("r"));
    let a = o.interner_mut().intern_individual("a");
    let b = o.interner_mut().intern_individual("b");
    let c = o.interner_mut().intern_concept("C");
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(c), a));
    if slow {
        let d = o.interner_mut().intern_concept("D");
        let e = o.interner_mut().intern_concept("E");
        o.add_axiom(Axiom::SubClassOf(
            Concept::Named(d),
            Concept::Or(vec![Concept::Named(c), Concept::Named(e)]),
        ));
    }
    assert_eq!(
        sroiq_tableau::el::realize_supported(&o)
            || sroiq_tableau::rl::realize_supported(&o)
            || sroiq_tableau::ql::realize_supported(&o),
        !slow
    );
    (o, r, a, b)
}
fn edit(adds: Vec<Axiom>, removes: Vec<Axiom>) -> AboxDelta {
    AboxDelta { adds, removes }
}

#[test]
fn negative_updates_refresh_queries_and_preserve_clones() {
    for slow in [false, true] {
        let (o, r, a, b) = fixture(slow);
        let mut session = ReasonerSession::from_ontology(o).unwrap();
        session.apply_abox_delta(&AboxDelta::empty()).unwrap();
        let denied = Concept::not(Concept::exists(r, Concept::Nominal(b)));
        assert!(!session.is_instance_of(a, &denied).unwrap());
        let before = session.clone();
        let negative = Axiom::NegativeObjectPropertyAssertion(r, a, b);
        session
            .apply_abox_delta(&edit(vec![negative.clone()], vec![]))
            .unwrap();
        assert!(session.is_instance_of(a, &denied).unwrap());
        assert!(!before.is_instance_of(a, &denied).unwrap());
        let saved = session.clone();
        let positive = Axiom::ObjectPropertyAssertion(r, a, b);
        session
            .apply_abox_delta(&edit(vec![positive.clone()], vec![]))
            .unwrap();
        assert_eq!(session.check_consistency(), Consistency::Inconsistent);
        session
            .apply_abox_delta(&edit(vec![], vec![negative]))
            .unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        assert!(saved.is_instance_of(a, &denied).unwrap());
        session
            .apply_abox_delta(&edit(vec![], vec![positive]))
            .unwrap();
        assert!(!session.is_instance_of(a, &denied).unwrap());
    }
}

#[test]
fn preconditions_apply_negative_additions_and_base_removals() {
    for slow in [false, true] {
        let (mut o, r, a, b) = fixture(slow);
        let negative = Axiom::NegativeObjectPropertyAssertion(r, a, b);
        let denied = PreconditionAtom::Class {
            individual: a,
            concept: Concept::not(Concept::exists(r, Concept::Nominal(b))),
        };
        let session = ReasonerSession::from_ontology(o.clone()).unwrap();
        assert!(
            session
                .evaluate_precondition(&denied, &edit(vec![negative.clone()], vec![]))
                .unwrap()
        );
        assert!(
            !session
                .evaluate_precondition(&denied, &AboxDelta::empty())
                .unwrap()
        );
        o.add_axiom(negative.clone());
        let session = ReasonerSession::from_ontology(o).unwrap();
        assert!(
            !session
                .evaluate_precondition(&denied, &edit(vec![], vec![negative]))
                .unwrap()
        );
        assert!(
            session
                .evaluate_precondition(&denied, &AboxDelta::empty())
                .unwrap()
        );
    }
}

#[test]
fn valid_edit_sequences_match_independent_assertion_counts() {
    // Enumerate four-step positive/negative add/remove sequences whose
    // removals target a live assertion. Counts model asserted duplicates;
    // logical entailment and contradiction depend only on nonzero counts.
    for slow in [false, true] {
        for encoded in 0usize..256 {
            let mut counts = [0usize; 2];
            let mut digits = encoded;
            let mut operations = Vec::new();
            for _ in 0..4 {
                let operation = digits % 4;
                digits /= 4;
                let polarity = operation / 2;
                if operation % 2 == 0 {
                    counts[polarity] += 1;
                } else if counts[polarity] > 0 {
                    counts[polarity] -= 1;
                } else {
                    break;
                }
                operations.push(operation);
            }
            if operations.len() != 4 {
                continue;
            }
            let (base, r, a, b) = fixture(slow);
            let mut session = ReasonerSession::from_ontology(base.clone()).unwrap();
            let assertions = [
                Axiom::ObjectPropertyAssertion(r, a, b),
                Axiom::NegativeObjectPropertyAssertion(r, a, b),
            ];
            let has = Concept::exists(r, Concept::Nominal(b));
            counts = [0, 0];
            for operation in operations {
                let polarity = operation / 2;
                let assertion = assertions[polarity].clone();
                let delta = if operation % 2 == 0 {
                    counts[polarity] += 1;
                    edit(vec![assertion], vec![])
                } else {
                    counts[polarity] -= 1;
                    edit(vec![], vec![assertion])
                };
                session.apply_abox_delta(&delta).unwrap();
                let inconsistent = counts.iter().all(|&count| count > 0);
                assert_eq!(
                    session.check_consistency(),
                    if inconsistent {
                        Consistency::Inconsistent
                    } else {
                        Consistency::Consistent
                    },
                    "sequence={encoded} counts={counts:?}"
                );
                if !inconsistent {
                    assert_eq!(session.is_instance_of(a, &has).unwrap(), counts[0] > 0);
                    assert_eq!(
                        session
                            .is_instance_of(a, &Concept::not(has.clone()))
                            .unwrap(),
                        counts[1] > 0
                    );
                }
                let mut rebuilt = base.clone();
                for (i, &count) in counts.iter().enumerate() {
                    for _ in 0..count {
                        rebuilt.add_axiom(assertions[i].clone());
                    }
                }
                let fresh = ReasonerSession::from_ontology(rebuilt).unwrap();
                assert_eq!(
                    session.realize().unwrap().assertions,
                    fresh.realize().unwrap().assertions
                );
            }
        }
    }
}

#[test]
fn inverse_denials_keep_asserted_identity_across_base_retractions() {
    for slow in [false, true] {
        let (mut o, r, a, b) = fixture(slow);
        let direct = Axiom::NegativeObjectPropertyAssertion(r, a, b);
        let inverse = Axiom::NegativeObjectPropertyAssertion(r.invert(), b, a);
        o.add_axiom(direct.clone());
        o.add_axiom(inverse.clone());
        let denied = Concept::not(Concept::exists(r, Concept::Nominal(b)));
        let mut session = ReasonerSession::from_ontology(o).unwrap();
        session
            .apply_abox_delta(&edit(vec![], vec![direct]))
            .unwrap();
        assert!(session.is_instance_of(a, &denied).unwrap());
        let temporary = Axiom::ClassAssertion(Concept::Top, b);
        session
            .apply_abox_delta(&edit(vec![temporary.clone()], vec![]))
            .unwrap();
        session
            .apply_abox_delta(&edit(vec![], vec![temporary, inverse]))
            .unwrap();
        assert!(!session.is_instance_of(a, &denied).unwrap());
        session
            .apply_abox_delta(&edit(vec![Axiom::ObjectPropertyAssertion(r, a, b)], vec![]))
            .unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
    }
}

#[test]
fn negative_updates_respect_named_equality_and_universal_roles() {
    let (mut o, r, a, b) = fixture(true);
    o.add_axiom(Axiom::SameIndividual(vec![a, b]));
    o.add_axiom(Axiom::ObjectPropertyAssertion(r, a, a));
    let mut session = ReasonerSession::from_ontology(o).unwrap();
    let denial = Axiom::NegativeObjectPropertyAssertion(r, b, b);
    session
        .apply_abox_delta(&edit(vec![denial.clone()], vec![]))
        .unwrap();
    assert_eq!(session.check_consistency(), Consistency::Inconsistent);
    session
        .apply_abox_delta(&edit(vec![], vec![denial]))
        .unwrap();
    assert_eq!(session.check_consistency(), Consistency::Consistent);
    let universal = Axiom::NegativeObjectPropertyAssertion(Role::Top, a, b);
    session
        .apply_abox_delta(&edit(vec![universal.clone()], vec![]))
        .unwrap();
    assert_eq!(session.check_consistency(), Consistency::Inconsistent);
    session
        .apply_abox_delta(&edit(vec![], vec![universal]))
        .unwrap();
    assert_eq!(session.check_consistency(), Consistency::Consistent);
}

#[test]
fn denial_dependencies_survive_nominal_branch_retry() {
    let (mut o, r, a, b) = fixture(true);
    let c = o.interner_mut().intern_individual("c");
    let target = o.interner_mut().intern_individual("target");
    o.add_axiom(Axiom::ClassAssertion(
        Concept::Or(vec![Concept::Nominal(b), Concept::Nominal(c)]),
        a,
    ));
    o.add_axiom(Axiom::ObjectPropertyAssertion(r, a, target));
    let mut session = ReasonerSession::from_ontology(o).unwrap();
    let left = Axiom::NegativeObjectPropertyAssertion(r, b, target);
    let right = Axiom::NegativeObjectPropertyAssertion(r, c, target);
    session
        .apply_abox_delta(&edit(vec![left.clone()], vec![]))
        .unwrap();
    assert_eq!(session.check_consistency(), Consistency::Consistent);
    assert!(session.is_instance_of(a, &Concept::Nominal(c)).unwrap());
    let alternative = session.clone();
    session
        .apply_abox_delta(&edit(vec![right.clone()], vec![]))
        .unwrap();
    assert_eq!(session.check_consistency(), Consistency::Inconsistent);
    session.apply_abox_delta(&edit(vec![], vec![left])).unwrap();
    assert_eq!(session.check_consistency(), Consistency::Consistent);
    assert!(session.is_instance_of(a, &Concept::Nominal(b)).unwrap());
    assert!(alternative.is_instance_of(a, &Concept::Nominal(c)).unwrap());
}

#[test]
fn nominal_equality_proof_retains_membership_source() {
    let (mut o, r, a, b) = fixture(true);
    let target = o.interner_mut().intern_individual("target");
    let membership = o.add_axiom(Axiom::ClassAssertion(Concept::Nominal(b), a));
    let edge = o.add_axiom(Axiom::ObjectPropertyAssertion(r, a, target));
    let denial = o.add_axiom(Axiom::NegativeObjectPropertyAssertion(r, b, target));
    let proof = sroiq_tableau::services::explain_inconsistency(&o)
        .unwrap()
        .unwrap();
    let used = proof.used_axioms();
    for id in [membership, edge, denial] {
        assert!(used.contains(&id), "missing {id:?}: {used:?}");
    }
}
