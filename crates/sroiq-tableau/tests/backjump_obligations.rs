//! Independent disjunctive obligations survive a conflict-directed backjump.
//! No keys, datatypes, or equality are needed to expose queue obligation loss.
use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::{AlchReasoner, Consistency};

fn obligation_case(universal: bool, impossible_middle: bool) -> Ontology {
    let mut ontology = Ontology::new();
    let a = ontology.interner_mut().intern_concept("A");
    let b = ontology.interner_mut().intern_concept("B");
    let trigger = ontology.interner_mut().intern_concept("Trigger");
    let individuals =
        ["first", "middle", "last"].map(|name| ontology.interner_mut().intern_individual(name));
    ontology.add_axiom(Axiom::SubClassOf(
        if universal {
            Concept::Top
        } else {
            Concept::Named(trigger)
        },
        Concept::Or(vec![Concept::Named(a), Concept::Named(b)]),
    ));
    for (index, individual) in individuals.into_iter().enumerate() {
        if !universal {
            ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(trigger), individual));
        }
        ontology.add_axiom(Axiom::ClassAssertion(
            Concept::not(Concept::Named(a)),
            individual,
        ));
        if index == 1 && impossible_middle {
            ontology.add_axiom(Axiom::ClassAssertion(
                Concept::not(Concept::Named(b)),
                individual,
            ));
        }
    }
    ontology
}

fn nominal_choice_case(with_spare_second_choice: bool) -> Ontology {
    let mut ontology = Ontology::new();
    let class = ontology.interner_mut().intern_concept("C");
    let [t, f, plus, minus, spare] = ["t", "f", "plus", "minus", "spare"]
        .map(|name| ontology.interner_mut().intern_individual(name));
    ontology.add_axiom(Axiom::DifferentIndividuals(vec![t, f]));
    ontology.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::Named(class),
        Concept::or([Concept::Nominal(t), Concept::Nominal(f)]),
    ]));
    ontology.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::Named(class),
        Concept::or([Concept::Nominal(plus), Concept::Nominal(minus)]),
    ]));
    ontology.add_axiom(Axiom::ClassAssertion(Concept::Nominal(plus), t));
    ontology.add_axiom(Axiom::ClassAssertion(
        if with_spare_second_choice {
            Concept::or([Concept::Nominal(minus), Concept::Nominal(spare)])
        } else {
            Concept::Nominal(minus)
        },
        t,
    ));
    ontology
}

#[test]
fn branch_dependent_nominal_equalities_keep_their_proof() {
    // Model: t=plus=spare, f=minus. Before equality trail events carried
    // their merge proof, DifferentIndividuals(t,f) appeared unconditional;
    // CDBJ skipped the spare choice and falsely exhausted the search.
    assert_eq!(
        AlchReasoner::new(nominal_choice_case(true))
            .unwrap()
            .check_consistency(),
        Consistency::Consistent
    );
}

#[test]
fn nominal_equality_countermodel_still_clashes() {
    // Forcing t=plus=minus collapses C to {t}; C={t,f} then forces f=t,
    // contradicting the asserted inequality.
    let ontology = nominal_choice_case(false);
    assert_eq!(
        AlchReasoner::new(ontology.clone())
            .unwrap()
            .check_consistency(),
        Consistency::Inconsistent
    );
    let proof = sroiq_tableau::services::explain_inconsistency(&ontology)
        .unwrap()
        .expect("the finite nominal refutation must remain explainable");
    assert_eq!(proof.used_axioms().len(), ontology.len());
    assert!(proof.render().contains("exact finite nominal refutation"));
}

#[test]
fn skipped_universal_disjunctions_still_require_a_satisfied_head() {
    // All three initial alternatives choose A before the first queued clash
    // fires. That clash blames only the first branch, so CDBJ skips the other
    // two. Their obligations still hold after retrying B on the first node.
    assert_eq!(
        AlchReasoner::new(obligation_case(true, true))
            .unwrap()
            .check_consistency(),
        Consistency::Inconsistent,
    );
    // Requeueing must not turn a recoverable branch into a contradiction.
    assert_eq!(
        AlchReasoner::new(obligation_case(true, false))
            .unwrap()
            .check_consistency(),
        Consistency::Consistent,
    );
}

#[test]
fn skipped_triggered_disjunctions_keep_surviving_body_obligations() {
    // Trigger facts are root assertions and survive the jump. Rechecking only
    // empty-body universal clauses would leave this ordinary GCI unsound.
    assert_eq!(
        AlchReasoner::new(obligation_case(false, true))
            .unwrap()
            .check_consistency(),
        Consistency::Inconsistent,
    );
    assert_eq!(
        AlchReasoner::new(obligation_case(false, false))
            .unwrap()
            .check_consistency(),
        Consistency::Consistent,
    );
}

#[test]
fn consumed_deterministic_firings_survive_an_unrelated_retry() {
    let mut ontology = Ontology::new();
    let first = ontology.interner_mut().intern_individual("first");
    let second = ontology.interner_mut().intern_individual("second");
    let [trigger, a, b, premise, conclusion] = ["Trigger", "A", "B", "Premise", "Conclusion"]
        .map(|name| ontology.interner_mut().intern_concept(name));
    ontology.add_axiom(Axiom::SubClassOf(
        Concept::Named(trigger),
        Concept::Or(vec![Concept::Named(a), Concept::Named(b)]),
    ));
    ontology.add_axiom(Axiom::SubClassOf(
        Concept::Named(premise),
        Concept::Named(conclusion),
    ));
    ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(trigger), first));
    ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(premise), second));
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::not(Concept::Named(a)),
        first,
    ));
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::not(Concept::Named(conclusion)),
        second,
    ));
    // Conclusion(second) is derived after the first branch opens, but its
    // premise is unconditional. Its consumed firing must be replayed when an
    // unrelated A(first) clash retries B(first) and removes the derived atom.
    assert_eq!(
        AlchReasoner::new(ontology).unwrap().check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn a_firing_skipped_for_a_branch_satisfied_head_is_reconsidered() {
    let mut ontology = Ontology::new();
    let individual = ontology.interner_mut().intern_individual("individual");
    let [first, second, a, b, c] =
        ["First", "Second", "A", "B", "C"].map(|name| ontology.interner_mut().intern_concept(name));
    ontology.add_axiom(Axiom::SubClassOf(
        Concept::Named(first),
        Concept::Or(vec![Concept::Named(a), Concept::Named(b)]),
    ));
    ontology.add_axiom(Axiom::SubClassOf(
        Concept::Named(second),
        Concept::Or(vec![Concept::Named(a), Concept::Named(c)]),
    ));
    ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(first), individual));
    ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(second), individual));
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::not(Concept::Named(a)),
        individual,
    ));
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::not(Concept::Named(c)),
        individual,
    ));
    // The second firing initially sees A and does not create a branch at all.
    // Retrying B removes A, so Second still requires C and must clash with ¬C.
    // Remembering only popped BranchChoice entries cannot recover this firing.
    assert_eq!(
        AlchReasoner::new(ontology).unwrap().check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn ordered_three_variable_clause_sets_match_independent_truth_tables() {
    // Every ordered four-clause sequence over six unit literals and three
    // positive binary disjunctions. Order changes scheduling but not logic.
    let clauses: Vec<Vec<(usize, bool)>> = vec![
        vec![(0, true)],
        vec![(0, false)],
        vec![(1, true)],
        vec![(1, false)],
        vec![(2, true)],
        vec![(2, false)],
        vec![(0, true), (1, true)],
        vec![(0, true), (2, true)],
        vec![(1, true), (2, true)],
    ];
    let mut checked = 0;
    for encoded in 0..9usize.pow(4) {
        let mut remaining = encoded;
        let selected: Vec<_> = (0..4)
            .map(|_| {
                let clause = &clauses[remaining % 9];
                remaining /= 9;
                clause
            })
            .collect();
        let expected = (0..8usize).any(|valuation| {
            selected.iter().all(|clause| {
                clause
                    .iter()
                    .any(|&(variable, positive)| ((valuation >> variable) & 1 == 1) == positive)
            })
        });
        let mut ontology = Ontology::new();
        ontology.interner_mut().intern_individual("witness");
        let names = ["P", "Q", "R"].map(|name| ontology.interner_mut().intern_concept(name));
        for clause in selected {
            let expression = Concept::or(clause.iter().map(|&(variable, positive)| {
                let atom = Concept::Named(names[variable]);
                if positive { atom } else { Concept::not(atom) }
            }));
            ontology.add_axiom(Axiom::SubClassOf(Concept::Top, expression));
        }
        assert_eq!(
            AlchReasoner::new(ontology).unwrap().check_consistency(),
            if expected {
                Consistency::Consistent
            } else {
                Consistency::Inconsistent
            },
            "four-clause sequence {encoded}",
        );
        checked += 1;
    }
    assert_eq!(checked, 6561);
}

#[test]
fn exhausted_alternative_explanations_replay_all_required_premises() {
    use sroiq_tableau::services::explain_inconsistency;
    for alternatives in [2, 3] {
        let mut ontology = Ontology::new();
        let individual = ontology.interner_mut().intern_individual("witness");
        let names: Vec<_> = (0..alternatives)
            .map(|n| ontology.interner_mut().intern_concept(&format!("C{n}")))
            .collect();
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::Top,
            Concept::Or(names.iter().copied().map(Concept::Named).collect()),
        ));
        for name in names {
            ontology.add_axiom(Axiom::ClassAssertion(
                Concept::not(Concept::Named(name)),
                individual,
            ));
        }
        let proof = explain_inconsistency(&ontology).unwrap().unwrap();
        let used = proof.used_axioms();
        let mut replay = Ontology::with_interner(ontology.interner().clone());
        replay.extend_axioms(
            ontology
                .axioms()
                .filter(|(id, _)| used.contains(id))
                .map(|(_, axiom)| axiom.clone()),
        );
        // Merely explaining the final failed alternative omits earlier denials
        // and does not prove inconsistency. Replay is independent of the proof
        // walker and catches that omission without assuming a rendering format.
        assert_eq!(
            AlchReasoner::new(replay).unwrap().check_consistency(),
            Consistency::Inconsistent,
            "{alternatives} alternatives, cited axioms {used:?}: {}",
            proof.render()
        );
        assert_eq!(used, ontology.axioms().map(|(id, _)| id).collect());
        for (removed, _) in ontology.axioms() {
            let mut subset = Ontology::with_interner(ontology.interner().clone());
            subset.extend_axioms(
                ontology
                    .axioms()
                    .filter(|(id, _)| *id != removed)
                    .map(|(_, axiom)| axiom.clone()),
            );
            assert_eq!(
                AlchReasoner::new(subset).unwrap().check_consistency(),
                Consistency::Consistent,
                "every premise is needed: alternatives={alternatives}, removed={removed:?}"
            );
        }
    }
}

#[test]
fn nested_exhaustion_explanation_retains_both_closed_subtrees() {
    let mut ontology = Ontology::new();
    let individual = ontology.interner_mut().intern_individual("witness");
    let [a, b, c, d, e, f] =
        ["A", "B", "C", "D", "E", "F"].map(|name| ontology.interner_mut().intern_concept(name));
    for (sub, left, right) in [
        (Concept::Top, a, b),
        (Concept::Named(a), c, d),
        (Concept::Named(b), e, f),
    ] {
        ontology.add_axiom(Axiom::SubClassOf(
            sub,
            Concept::Or(vec![Concept::Named(left), Concept::Named(right)]),
        ));
    }
    for name in [c, d, e, f] {
        ontology.add_axiom(Axiom::ClassAssertion(
            Concept::not(Concept::Named(name)),
            individual,
        ));
    }
    let proof = sroiq_tableau::services::explain_inconsistency(&ontology)
        .unwrap()
        .unwrap();
    let used = proof.used_axioms();
    let mut replay = Ontology::with_interner(ontology.interner().clone());
    replay.extend_axioms(
        ontology
            .axioms()
            .filter(|(id, _)| used.contains(id))
            .map(|(_, axiom)| axiom.clone()),
    );
    assert_eq!(
        AlchReasoner::new(replay).unwrap().check_consistency(),
        Consistency::Inconsistent,
        "both A and B subtrees are required: {}",
        proof.render()
    );
    assert_eq!(used, ontology.axioms().map(|(id, _)| id).collect());
    for (removed, _) in ontology.axioms() {
        let mut subset = Ontology::with_interner(ontology.interner().clone());
        subset.extend_axioms(
            ontology
                .axioms()
                .filter(|(id, _)| *id != removed)
                .map(|(_, axiom)| axiom.clone()),
        );
        assert_eq!(
            AlchReasoner::new(subset).unwrap().check_consistency(),
            Consistency::Consistent,
            "all seven premises are needed, removed={removed:?}"
        );
    }
}
