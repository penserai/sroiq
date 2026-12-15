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
fn equality_updates_propagate_values_and_retract_without_affecting_clones() {
    for slow in [false, true] {
        let (mut o, r, a, b) = fixture(slow);
        let p = o.interner_mut().intern_data_property("p");
        let c = o.interner_mut().get_concept("C").unwrap();
        let target = o.interner_mut().intern_individual("target");
        let value = sroiq_syntax::datatype::Literal::int_literal("7");
        o.add_axiom(Axiom::ObjectPropertyAssertion(r, a, target));
        let mut session = ReasonerSession::from_ontology(o).unwrap();
        session
            .apply_abox_delta(&edit(
                vec![Axiom::DataPropertyAssertion(p, a, value.clone())],
                vec![],
            ))
            .unwrap();
        let queries = [
            Concept::Named(c),
            Concept::exists(r, Concept::Nominal(target)),
            Concept::DataHasValue(p, value),
        ];
        for query in &queries {
            assert!(!session.is_instance_of(b, query).unwrap());
        }
        let before = session.clone();
        let same = Axiom::SameIndividual(vec![a, b]);
        let diff = session
            .apply_abox_delta(&edit(vec![same.clone()], vec![]))
            .unwrap();
        assert!(diff.added.contains(&(c, b)));
        for query in &queries {
            assert!(session.is_instance_of(b, query).unwrap());
            assert!(!before.is_instance_of(b, query).unwrap());
        }
        let merged = session.clone();
        let diff = session.apply_abox_delta(&edit(vec![], vec![same])).unwrap();
        assert!(diff.removed.contains(&(c, b)));
        for query in &queries {
            assert!(!session.is_instance_of(b, query).unwrap());
            assert!(merged.is_instance_of(b, query).unwrap());
        }
    }
}

#[test]
fn precondition_identity_edits_are_ephemeral_and_support_base_removal() {
    for different in [false, true] {
        let (mut o, _, a, b) = fixture(true);
        let assertion = if different {
            Axiom::DifferentIndividuals(vec![a, b])
        } else {
            Axiom::SameIndividual(vec![a, b])
        };
        let concept = if different {
            Concept::not(Concept::Nominal(b))
        } else {
            Concept::Nominal(b)
        };
        let atom = PreconditionAtom::Class {
            individual: a,
            concept,
        };
        let session = ReasonerSession::from_ontology(o.clone()).unwrap();
        assert!(
            session
                .evaluate_precondition(&atom, &edit(vec![assertion.clone()], vec![]))
                .unwrap()
        );
        assert!(
            !session
                .evaluate_precondition(&atom, &AboxDelta::empty())
                .unwrap()
        );
        o.add_axiom(assertion.clone());
        let session = ReasonerSession::from_ontology(o).unwrap();
        assert!(
            !session
                .evaluate_precondition(&atom, &edit(vec![], vec![assertion]))
                .unwrap()
        );
        assert!(
            session
                .evaluate_precondition(&atom, &AboxDelta::empty())
                .unwrap()
        );
    }
}

#[test]
fn valid_edit_sequences_match_independent_assertion_counts() {
    // Enumerate four-step equality/disequality add/remove sequences whose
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
            let (base, _, a, b) = fixture(slow);
            let mut session = ReasonerSession::from_ontology(base.clone()).unwrap();
            let assertions = [
                Axiom::SameIndividual(vec![a, b]),
                Axiom::DifferentIndividuals(vec![a, b]),
            ];
            let has = Concept::Nominal(b);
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
fn identity_graph_edits_match_independent_partitions() {
    for slow in [false, true] {
        for mask in 0usize..64 {
            let (mut base, _, a, b) = fixture(slow);
            let c = base.interner_mut().intern_individual("c");
            let names = [a, b, c];
            let pairs = [(0, 1), (1, 2), (0, 2)];
            let assertions: Vec<_> = (0..6)
                .map(|i| {
                    let (x, y) = pairs[i % 3];
                    if i < 3 {
                        Axiom::SameIndividual(vec![names[x], names[y]])
                    } else {
                        Axiom::DifferentIndividuals(vec![names[x], names[y]])
                    }
                })
                .collect();
            let mut live = [false; 6];
            let mut session = ReasonerSession::from_ontology(base.clone()).unwrap();
            let selected: Vec<_> = (0..6).filter(|i| mask & (1 << i) != 0).collect();
            // Add in order, then retract in the same order to break transitive paths.
            for adding in [true, false] {
                for &i in &selected {
                    live[i] = adding;
                    let ax = assertions[i].clone();
                    session
                        .apply_abox_delta(&if adding {
                            edit(vec![ax], vec![])
                        } else {
                            edit(vec![], vec![ax])
                        })
                        .unwrap();
                    let mut reachable = [[false; 3]; 3];
                    for (x, row) in reachable.iter_mut().enumerate() {
                        row[x] = true;
                    }
                    for (j, &(x, y)) in pairs.iter().enumerate() {
                        if live[j] {
                            reachable[x][y] = true;
                            reachable[y][x] = true;
                        }
                    }
                    for k in 0..3 {
                        for x in 0..3 {
                            for y in 0..3 {
                                reachable[x][y] |= reachable[x][k] && reachable[k][y];
                            }
                        }
                    }
                    let inconsistent = pairs
                        .iter()
                        .enumerate()
                        .any(|(j, &(x, y))| live[j + 3] && reachable[x][y]);
                    assert_eq!(
                        session.check_consistency(),
                        if inconsistent {
                            Consistency::Inconsistent
                        } else {
                            Consistency::Consistent
                        },
                        "mask={mask} live={live:?}"
                    );
                    if !inconsistent {
                        for &(x, y) in &pairs {
                            assert_eq!(
                                session
                                    .is_instance_of(names[x], &Concept::Nominal(names[y]))
                                    .unwrap(),
                                reachable[x][y]
                            );
                            let different = pairs.iter().enumerate().any(|(j, &(u, v))| {
                                live[j + 3]
                                    && ((reachable[x][u] && reachable[y][v])
                                        || (reachable[x][v] && reachable[y][u]))
                            });
                            assert_eq!(
                                session
                                    .is_instance_of(
                                        names[x],
                                        &Concept::not(Concept::Nominal(names[y]))
                                    )
                                    .unwrap(),
                                different
                            );
                        }
                    }
                    let mut rebuilt = base.clone();
                    for (j, ax) in assertions.iter().enumerate() {
                        if live[j] {
                            rebuilt.add_axiom(ax.clone());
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
}

#[test]
fn nary_identity_removals_preserve_asserted_order_and_base_deletions() {
    for different in [false, true] {
        let (mut o, _, a, b) = fixture(true);
        let c = o.interner_mut().intern_individual("c");
        let make = |parts| {
            if different {
                Axiom::DifferentIndividuals(parts)
            } else {
                Axiom::SameIndividual(parts)
            }
        };
        let original = make(vec![a, b, c]);
        let reordered = make(vec![c, b, a]);
        o.add_axiom(original.clone());
        o.add_axiom(reordered.clone());
        let concept = if different {
            Concept::not(Concept::Nominal(c))
        } else {
            Concept::Nominal(c)
        };
        let mut session = ReasonerSession::from_ontology(o).unwrap();
        session
            .apply_abox_delta(&edit(vec![], vec![original]))
            .unwrap();
        assert!(session.is_instance_of(a, &concept).unwrap());
        let temporary = Axiom::ClassAssertion(Concept::Top, b);
        session
            .apply_abox_delta(&edit(vec![temporary.clone()], vec![]))
            .unwrap();
        session
            .apply_abox_delta(&edit(vec![], vec![temporary, reordered]))
            .unwrap();
        assert!(!session.is_instance_of(a, &concept).unwrap());
        let opposite = if different {
            Axiom::SameIndividual(vec![a, c])
        } else {
            Axiom::DifferentIndividuals(vec![a, c])
        };
        session
            .apply_abox_delta(&edit(vec![opposite], vec![]))
            .unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
    }
}

#[test]
fn invalid_mixed_identity_batch_leaves_snapshot_and_baseline_intact() {
    let (o, _, a, b) = fixture(false);
    let mut session = ReasonerSession::from_ontology(o).unwrap();
    session.apply_abox_delta(&AboxDelta::empty()).unwrap();
    let baseline = session.incremental_baseline().unwrap().assertions;
    let ontology = session.compiled().source_ontology.clone();
    let result = session.apply_abox_delta(&edit(
        vec![
            Axiom::SameIndividual(vec![a, b]),
            Axiom::SubClassOf(Concept::Top, Concept::Bottom),
        ],
        vec![],
    ));
    assert!(matches!(
        result,
        Err(sroiq_tableau::ReasonerError::TBoxChangeRequiresFullReclassify(_))
    ));
    assert_eq!(session.incremental_baseline().unwrap().assertions, baseline);
    assert_eq!(
        session.compiled().source_ontology.axioms_slice(),
        ontology.axioms_slice()
    );
    assert!(!session.is_instance_of(a, &Concept::Nominal(b)).unwrap());
}
