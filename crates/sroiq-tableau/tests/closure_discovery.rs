//! Independent acceptance examples for certified named-consequence discovery.

use std::collections::BTreeSet;

use sroiq_syntax::datatype::{DataRange, Datatype, Literal};
use sroiq_syntax::{Axiom, AxiomId, Concept, ConceptName, IndividualName, Ontology, Role};
use sroiq_tableau::closure_discovery::{
    DiscoveryOptions, DiscoveryReport, NamedConsequence, SupportVerification, VerifiedClosure,
    discover_closures,
};
use sroiq_tableau::{Consistency, EntailmentQuery, ReasonerSession};

fn subclass(sub: ConceptName, sup: ConceptName) -> Axiom {
    Axiom::SubClassOf(Concept::Named(sub), Concept::Named(sup))
}

fn assertion(class: ConceptName, individual: IndividualName) -> Axiom {
    Axiom::ClassAssertion(Concept::Named(class), individual)
}

fn chain() -> (Ontology, [ConceptName; 3], IndividualName, [AxiomId; 3]) {
    let mut ontology = Ontology::new();
    let classes = ["A", "B", "C"].map(|iri| ontology.interner_mut().intern_concept(iri));
    let individual = ontology.interner_mut().intern_individual("a");
    let ids = [
        ontology.add_axiom(subclass(classes[0], classes[1])),
        ontology.add_axiom(subclass(classes[1], classes[2])),
        ontology.add_axiom(assertion(classes[0], individual)),
    ];
    (ontology, classes, individual, ids)
}

// A separate test-side replay preserves source term IDs and axiom positions;
// it does not reuse the discovery implementation's replay helper.
fn subset(ontology: &Ontology, selected: &BTreeSet<AxiomId>) -> Ontology {
    let mut replay = Ontology::with_interner(ontology.interner().clone());
    for (id, axiom) in ontology.axioms() {
        replay.add_axiom(if selected.contains(&id) {
            axiom.clone()
        } else {
            Axiom::SubClassOf(Concept::Top, Concept::Top)
        });
    }
    replay
}

fn discover(ontology: &Ontology) -> DiscoveryReport {
    let report = discover_closures(ontology, DiscoveryOptions::default()).unwrap();
    assert_eq!(report.base_consistency, Consistency::Consistent);
    assert!(report.matches_source(ontology));
    assert!(
        report.complete(),
        "discovery unexpectedly incomplete: {report:?}"
    );
    report
}

fn consequence_set(report: &DiscoveryReport) -> BTreeSet<NamedConsequence> {
    report
        .closures
        .iter()
        .map(|entry| entry.consequence.clone())
        .collect()
}

fn query(consequence: &NamedConsequence) -> EntailmentQuery {
    match *consequence {
        NamedConsequence::Subsumption { sub, sup } => {
            EntailmentQuery::NamedSubsumption { sub, sup }
        }
        NamedConsequence::Instance { individual, class } => EntailmentQuery::Instance {
            individual,
            concept: Concept::Named(class),
        },
    }
}

fn independently_replay(ontology: &Ontology, entry: &VerifiedClosure) {
    assert!(!entry.support.is_empty());
    assert!(entry.support.iter().all(|id| ontology.axiom(*id).is_some()));
    let replay = subset(ontology, &entry.support);
    assert_eq!(
        ReasonerSession::from_ontology(replay.clone())
            .unwrap()
            .check_consistency(),
        Consistency::Consistent
    );
    assert!(query(&entry.consequence).evaluate(&replay).unwrap());
    assert_eq!(
        entry.verify_against(ontology).unwrap(),
        SupportVerification::Verified
    );
}

#[test]
fn chain_discovers_only_new_named_consequences_with_replayable_support() {
    let (ontology, [a, b, c], individual, ids) = chain();
    let report = discover(&ontology);
    let expected = BTreeSet::from([
        NamedConsequence::Subsumption { sub: a, sup: c },
        NamedConsequence::Instance {
            individual,
            class: b,
        },
        NamedConsequence::Instance {
            individual,
            class: c,
        },
    ]);
    assert_eq!(consequence_set(&report), expected);
    assert_eq!(
        report.closures.len(),
        expected.len(),
        "no duplicate conclusions"
    );
    for entry in &report.closures {
        independently_replay(&ontology, entry);
        let expected_support = match entry.consequence {
            NamedConsequence::Subsumption { .. } => BTreeSet::from([ids[0], ids[1]]),
            NamedConsequence::Instance { class, .. } if class == b => {
                BTreeSet::from([ids[0], ids[2]])
            }
            NamedConsequence::Instance { .. } => BTreeSet::from(ids),
        };
        assert_eq!(entry.support, expected_support);
    }
    let repeated = discover(&ontology);
    assert_eq!(
        report
            .closures
            .iter()
            .map(|entry| (&entry.consequence, &entry.support))
            .collect::<Vec<_>>(),
        repeated
            .closures
            .iter()
            .map(|entry| (&entry.consequence, &entry.support))
            .collect::<Vec<_>>()
    );
}

#[test]
fn query_axioms_are_kept_as_provenance_and_never_as_source_support() {
    let (ontology, _, _, _) = chain();
    let report = discover(&ontology);
    let synthetic_id = AxiomId::from_raw(ontology.len() as u32);
    for entry in &report.closures {
        assert!(!entry.support.contains(&synthetic_id));
        assert_eq!(entry.proof.ontology.len(), ontology.len() + 1);
        assert!(entry.proof.used_axioms().contains(&synthetic_id));
        let synthetic = entry.proof.ontology.axiom(synthetic_id).unwrap();
        match entry.consequence {
            NamedConsequence::Subsumption { sub, sup } => {
                let Axiom::ClassAssertion(concept, probe) = synthetic else {
                    panic!("subsumption must record its counterexample query: {synthetic:?}");
                };
                assert_eq!(
                    concept,
                    &Concept::and([Concept::Named(sub), Concept::not(Concept::Named(sup))])
                );
                assert!(
                    entry
                        .proof
                        .ontology
                        .interner()
                        .is_anonymous_individual(*probe)
                );
            }
            NamedConsequence::Instance { individual, class } => {
                assert_eq!(
                    synthetic,
                    &Axiom::ClassAssertion(Concept::not(Concept::Named(class)), individual)
                );
            }
        }
        assert!(entry.replay_proof.root_conclusion().is_some());
        independently_replay(&ontology, entry);
    }
}

#[test]
fn selected_disjuncts_are_rejected_but_consequences_shared_by_every_branch_survive() {
    let mut ontology = Ontology::new();
    let [a, b, c, d] = ["A", "B", "C", "D"].map(|iri| ontology.interner_mut().intern_concept(iri));
    let individual = ontology.interner_mut().intern_individual("a");
    let split = ontology.add_axiom(Axiom::SubClassOf(
        Concept::Named(a),
        Concept::or([Concept::Named(b), Concept::Named(c)]),
    ));
    let left = ontology.add_axiom(subclass(b, d));
    let right = ontology.add_axiom(subclass(c, d));
    let instance = ontology.add_axiom(assertion(a, individual));
    let report = discover(&ontology);
    assert_eq!(
        consequence_set(&report),
        BTreeSet::from([
            NamedConsequence::Subsumption { sub: a, sup: d },
            NamedConsequence::Instance {
                individual,
                class: d
            },
        ])
    );
    for entry in &report.closures {
        independently_replay(&ontology, entry);
        for necessary in [split, left, right] {
            assert!(entry.support.contains(&necessary));
            let mut damaged = entry.support.clone();
            damaged.remove(&necessary);
            assert!(
                !query(&entry.consequence)
                    .evaluate(&subset(&ontology, &damaged))
                    .unwrap()
            );
        }
        if matches!(entry.consequence, NamedConsequence::Instance { .. }) {
            assert!(entry.support.contains(&instance));
        }
    }
}

#[test]
fn anonymous_successors_and_source_blank_nodes_never_become_named_memberships() {
    let mut ontology = Ontology::new();
    let [a, b, c] = ["A", "B", "C"].map(|iri| ontology.interner_mut().intern_concept(iri));
    let individual = ontology.interner_mut().intern_individual("a");
    let unrelated = ontology.interner_mut().intern_individual("b");
    let blank = ontology
        .interner_mut()
        .intern_anonymous_individual_with_label("_:source");
    let misleading_named = ontology
        .interner_mut()
        .intern_individual("__sroiq:individual:0");
    let role = Role::Atomic(ontology.interner_mut().intern_role("r"));
    ontology.add_axiom(Axiom::SubClassOf(
        Concept::Named(a),
        Concept::exists(role, Concept::Named(b)),
    ));
    ontology.add_axiom(subclass(b, c));
    ontology.add_axiom(assertion(a, individual));
    ontology.add_axiom(assertion(b, blank));
    ontology.add_axiom(assertion(b, misleading_named));
    let report = discover(&ontology);
    assert_eq!(
        consequence_set(&report),
        BTreeSet::from([NamedConsequence::Instance {
            individual: misleading_named,
            class: c
        },])
    );
    for entry in &report.closures {
        if let NamedConsequence::Instance {
            individual: discovered,
            ..
        } = entry.consequence
        {
            assert_ne!(discovered, unrelated);
            assert_ne!(discovered, blank);
            assert!(ontology.interner().is_named_individual(discovered));
        }
    }
}

#[test]
fn source_class_names_are_not_classified_as_synthetic_by_their_spelling() {
    let mut ontology = Ontology::new();
    let [a, b, c] =
        ["__sroiq:concept:0", "B", "C"].map(|iri| ontology.interner_mut().intern_concept(iri));
    // Declaration-only built-ins can be present in a source interner, but
    // their special semantics must not become ordinary named candidates.
    ontology
        .interner_mut()
        .intern_concept("http://www.w3.org/2002/07/owl#Thing");
    ontology
        .interner_mut()
        .intern_concept("http://www.w3.org/2002/07/owl#Nothing");
    ontology.add_axiom(subclass(a, b));
    ontology.add_axiom(subclass(b, c));
    let report = discover(&ontology);
    assert_eq!(
        consequence_set(&report),
        BTreeSet::from([NamedConsequence::Subsumption { sub: a, sup: c },])
    );
    independently_replay(&ontology, &report.closures[0]);
}

#[test]
fn equality_transfer_retains_identity_support_and_disappears_when_identity_is_removed() {
    let mut ontology = Ontology::new();
    let class = ontology.interner_mut().intern_concept("C");
    let [a, b] = ["a", "b"].map(|iri| ontology.interner_mut().intern_individual(iri));
    let stated = ontology.add_axiom(assertion(class, a));
    let identity = ontology.add_axiom(Axiom::SameIndividual(vec![a, b]));
    let report = discover(&ontology);
    assert_eq!(
        consequence_set(&report),
        BTreeSet::from([NamedConsequence::Instance {
            individual: b,
            class
        }])
    );
    let entry = &report.closures[0];
    assert_eq!(entry.support, BTreeSet::from([stated, identity]));
    independently_replay(&ontology, entry);
    let removed = subset(&ontology, &BTreeSet::from([stated]));
    assert!(discover(&removed).closures.is_empty());
    assert_eq!(
        entry.verify_against(&removed).unwrap(),
        SupportVerification::SnapshotMismatch
    );
}

#[test]
fn inconsistent_and_unknown_bases_cannot_earn_discoveries() {
    let (mut inconsistent, [a, _, _], individual, _) = chain();
    inconsistent.add_axiom(Axiom::ClassAssertion(
        Concept::not(Concept::Named(a)),
        individual,
    ));
    let report = discover_closures(&inconsistent, DiscoveryOptions::default()).unwrap();
    assert_eq!(report.base_consistency, Consistency::Inconsistent);
    assert!(report.closures.is_empty());
    assert!(!report.complete());

    let (mut unknown, _, individual, _) = chain();
    let property = unknown.interner_mut().intern_data_property("p");
    unknown.add_axiom(Axiom::DataPropertyAssertion(
        property,
        individual,
        Literal::int_literal("7"),
    ));
    unknown.add_axiom(Axiom::ClassAssertion(
        Concept::DataAllValuesFrom(
            property,
            DataRange::Datatype(Datatype::Custom("urn:unsupported".into())),
        ),
        individual,
    ));
    let report = discover_closures(&unknown, DiscoveryOptions::default()).unwrap();
    assert_eq!(report.base_consistency, Consistency::Unknown);
    assert!(report.closures.is_empty());
    assert!(!report.complete());
}

#[test]
fn empty_antecedents_are_reported_and_excluded_from_discovery() {
    let mut ontology = Ontology::new();
    let [empty, ordinary] =
        ["Empty", "Ordinary"].map(|iri| ontology.interner_mut().intern_concept(iri));
    ontology.add_axiom(Axiom::SubClassOf(Concept::Named(empty), Concept::Bottom));
    let report = discover(&ontology);
    assert_eq!(report.unsatisfiable_antecedents, 1);
    assert!(report.closures.is_empty());
    assert!(
        !consequence_set(&report).contains(&NamedConsequence::Subsumption {
            sub: empty,
            sup: ordinary
        })
    );
}

#[test]
fn unknown_antecedent_does_not_become_an_empty_class_or_completed_search() {
    let mut ontology = Ontology::new();
    let unknown = ontology.interner_mut().intern_concept("Unknown");
    ontology.interner_mut().intern_concept("Ordinary");
    let property = ontology.interner_mut().intern_data_property("p");
    ontology.add_axiom(Axiom::SubClassOf(
        Concept::Named(unknown),
        Concept::DataSomeValuesFrom(
            property,
            DataRange::Datatype(Datatype::Custom("urn:unsupported".into())),
        ),
    ));
    let report = discover_closures(&ontology, DiscoveryOptions::default()).unwrap();
    assert_eq!(report.base_consistency, Consistency::Consistent);
    assert_eq!(report.unknown_antecedents, 1);
    assert_eq!(report.unsatisfiable_antecedents, 0);
    assert!(report.closures.is_empty());
    assert!(!report.complete());
}

#[test]
fn support_tampering_and_counterfeit_conclusions_fail_verification() {
    let (ontology, [a, _, c], _, ids) = chain();
    let report = discover(&ontology);
    let entry = report
        .closures
        .iter()
        .find(|entry| entry.consequence == NamedConsequence::Subsumption { sub: a, sup: c })
        .unwrap();

    let mut wrong = entry.clone();
    wrong.support.remove(&ids[1]);
    assert_ne!(
        wrong.verify_against(&ontology).unwrap(),
        SupportVerification::Verified
    );
    assert!(
        !query(&wrong.consequence)
            .evaluate(&subset(&ontology, &wrong.support))
            .unwrap()
    );

    let mut out_of_range = entry.clone();
    out_of_range
        .support
        .insert(AxiomId::from_raw(ontology.len() as u32));
    assert_eq!(
        out_of_range.verify_against(&ontology).unwrap(),
        SupportVerification::InvalidSupport
    );

    let mut counterfeit = entry.clone();
    counterfeit.consequence = NamedConsequence::Subsumption { sub: c, sup: a };
    assert_ne!(
        counterfeit.verify_against(&ontology).unwrap(),
        SupportVerification::Verified
    );
}

#[test]
fn source_snapshot_identity_covers_axiom_order_imports_and_interner_mappings() {
    let (ontology, _, _, _) = chain();
    let report = discover(&ontology);
    let mut reversed = Ontology::with_interner(ontology.interner().clone());
    for (_, axiom) in ontology.axioms().collect::<Vec<_>>().into_iter().rev() {
        reversed.add_axiom(axiom.clone());
    }
    let mut added_import = ontology.clone();
    added_import.add_import("urn:unresolved-import");
    let mut added_name = ontology.clone();
    added_name
        .interner_mut()
        .intern_concept("UnusedButDifferentSnapshot");
    let mut different_interner = Ontology::new();
    for name in ["X", "Y", "Z"] {
        different_interner.interner_mut().intern_concept(name);
    }
    different_interner.interner_mut().intern_individual("other");
    different_interner.extend_axioms(ontology.axioms().map(|(_, axiom)| axiom.clone()));
    for other in [reversed, added_import, added_name, different_interner] {
        assert!(!report.matches_source(&other));
        for entry in &report.closures {
            assert_eq!(
                entry.verify_against(&other).unwrap(),
                SupportVerification::SnapshotMismatch
            );
        }
    }
    assert!(report.matches_source(&ontology.clone()));
}

#[test]
fn removing_and_restoring_an_assertion_recomputes_memberships_without_stale_evidence() {
    let (ontology, [a, _, c], individual, ids) = chain();
    let initial = discover(&ontology);
    let before = consequence_set(&initial);
    let mut session = ReasonerSession::from_ontology(ontology.clone()).unwrap();
    let snapshot = session.clone();
    let stated = ontology.axiom(ids[2]).unwrap().clone();
    session
        .apply_abox_delta(&sroiq_tableau::AboxDelta {
            adds: vec![],
            removes: vec![stated.clone()],
        })
        .unwrap();
    let removed_source = session.compiled().source_ontology.clone();
    let removed = discover(&removed_source);
    assert_eq!(
        consequence_set(&removed),
        BTreeSet::from([NamedConsequence::Subsumption { sub: a, sup: c }])
    );
    assert!(
        !session
            .is_instance_of(individual, &Concept::Named(c))
            .unwrap()
    );
    assert!(
        snapshot
            .is_instance_of(individual, &Concept::Named(c))
            .unwrap()
    );
    for entry in &initial.closures {
        assert_eq!(
            entry.verify_against(&removed_source).unwrap(),
            SupportVerification::SnapshotMismatch
        );
    }
    session
        .apply_abox_delta(&sroiq_tableau::AboxDelta {
            adds: vec![stated],
            removes: vec![],
        })
        .unwrap();
    let restored_source = session.compiled().source_ontology.clone();
    let restored = discover(&restored_source);
    assert_eq!(consequence_set(&restored), before);
    for entry in &restored.closures {
        independently_replay(&restored_source, entry);
    }
}

#[test]
fn candidate_and_result_budgets_report_partial_search_without_unverified_entries() {
    let (ontology, _, _, _) = chain();
    for options in [
        DiscoveryOptions {
            max_candidates: 0,
            ..Default::default()
        },
        DiscoveryOptions {
            max_results: 0,
            ..Default::default()
        },
    ] {
        let report = discover_closures(&ontology, options).unwrap();
        assert_eq!(report.base_consistency, Consistency::Consistent);
        assert!(report.closures.is_empty());
        assert!(!report.complete());
        assert!(report.candidate_limit_reached || report.result_limit_reached);
    }
    let report = discover_closures(
        &ontology,
        DiscoveryOptions {
            max_results: 1,
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(report.closures.len(), 1);
    assert!(report.result_limit_reached);
    assert!(!report.complete());
    independently_replay(&ontology, &report.closures[0]);
}

#[test]
fn ground_universal_closures_replay_original_role_support_without_legacy_search() {
    for inverse in [false, true] {
        let mut ontology = Ontology::new();
        let c = ontology.interner_mut().intern_concept("C");
        let d = ontology.interner_mut().intern_concept("D");
        let [a, b, target] =
            ["a", "b", "target"].map(|n| ontology.interner_mut().intern_individual(n));
        let r = Role::Atomic(ontology.interner_mut().intern_role("r"));
        let r = if inverse { r.invert() } else { r };
        let ids = [
            ontology.add_axiom(Axiom::ClassAssertion(
                Concept::forall(r, Concept::named(c)),
                a,
            )),
            ontology.add_axiom(Axiom::ObjectPropertyAssertion(r, a, b)),
            ontology.add_axiom(Axiom::SubClassOf(
                Concept::named(c),
                Concept::forall(r, Concept::named(d)),
            )),
            ontology.add_axiom(Axiom::ObjectPropertyAssertion(r, b, target)),
        ];
        let report = discover(&ontology);
        assert_eq!(
            consequence_set(&report),
            BTreeSet::from([
                NamedConsequence::Instance {
                    individual: b,
                    class: c
                },
                NamedConsequence::Instance {
                    individual: target,
                    class: d
                },
            ])
        );
        for entry in &report.closures {
            let expected = if entry.consequence
                == (NamedConsequence::Instance {
                    individual: b,
                    class: c,
                }) {
                BTreeSet::from([ids[0], ids[1]])
            } else {
                BTreeSet::from(ids)
            };
            assert_eq!(entry.support, expected);
            for proof in [&entry.proof, &entry.replay_proof] {
                assert!(matches!(
                    proof.graph.get(proof.root).unwrap().justification,
                    sroiq_tableau::proof::Justification::CheckedImplicationClash { .. }
                ));
            }
            independently_replay(&ontology, entry);
            let mut missing_edge = entry.clone();
            missing_edge.support.remove(&ids[1]);
            assert_ne!(
                missing_edge.verify_against(&ontology).unwrap(),
                SupportVerification::Verified
            );
        }
    }
}
