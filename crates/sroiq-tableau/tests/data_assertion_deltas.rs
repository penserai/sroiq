use sroiq_syntax::datatype::{Datatype, Literal};
use sroiq_syntax::{Axiom, Concept, ConceptName, DataPropertyName, IndividualName, Ontology};
use sroiq_tableau::precondition::{AboxDelta, PreconditionAtom};
use sroiq_tableau::{Consistency, ReasonerSession};

fn fixture(slow: bool) -> (Ontology, DataPropertyName, IndividualName, ConceptName) {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let a = o.interner_mut().intern_individual("a");
    let basic = o.interner_mut().intern_concept("Basic");
    let seen = o.interner_mut().intern_concept("Seen");
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(basic), a));
    if slow {
        let unused = o.interner_mut().intern_concept("Unused");
        o.add_axiom(Axiom::SubClassOf(
            Concept::Named(unused),
            Concept::Or(vec![Concept::Named(basic), Concept::Named(seen)]),
        ));
        o.add_axiom(Axiom::DataPropertyDomain(p, Concept::Named(seen)));
    }
    assert_eq!(
        sroiq_tableau::el::realize_supported(&o)
            || sroiq_tableau::rl::realize_supported(&o)
            || sroiq_tableau::ql::realize_supported(&o),
        !slow
    );
    (o, p, a, seen)
}
fn tagged(tag: &str) -> Literal {
    Literal::typed(
        "hello",
        Datatype::from_iri("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"),
    )
    .with_lang(tag)
}
fn edit(adds: Vec<Axiom>, removes: Vec<Axiom>) -> AboxDelta {
    AboxDelta { adds, removes }
}

#[test]
fn positive_and_negative_updates_preserve_snapshots_and_queries() {
    for slow in [false, true] {
        let (o, p, a, seen) = fixture(slow);
        let mut session = ReasonerSession::from_ontology(o).unwrap();
        session.apply_abox_delta(&AboxDelta::empty()).unwrap();
        let before = session.clone();
        let has = Concept::DataHasValue(p, tagged("EN"));
        assert!(!session.is_instance_of(a, &has).unwrap());
        let positive = Axiom::DataPropertyAssertion(p, a, tagged("en"));
        let negative = Axiom::NegativeDataPropertyAssertion(p, a, tagged("EN"));
        let added = session
            .apply_abox_delta(&edit(vec![positive.clone()], vec![]))
            .unwrap();
        if slow {
            assert!(added.added.contains(&(seen, a)));
        }
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        assert!(session.is_instance_of(a, &has).unwrap());
        if slow {
            assert!(session.is_instance_of(a, &Concept::Named(seen)).unwrap());
        }
        assert!(!before.is_instance_of(a, &has).unwrap());
        let with_value = session.clone();
        session
            .apply_abox_delta(&edit(vec![negative.clone()], vec![]))
            .unwrap();
        assert_eq!(session.check_consistency(), Consistency::Inconsistent);
        session
            .apply_abox_delta(&edit(vec![], vec![negative]))
            .unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        let removed = session
            .apply_abox_delta(&edit(vec![], vec![positive]))
            .unwrap();
        if slow {
            assert!(removed.removed.contains(&(seen, a)));
        }
        assert!(!session.is_instance_of(a, &has).unwrap());
        assert!(with_value.is_instance_of(a, &has).unwrap());
        assert_eq!(
            session.realize().unwrap().assertions,
            session.incremental_baseline().unwrap().assertions
        );
        if slow {
            assert!(!session.is_instance_of(a, &Concept::Named(seen)).unwrap());
        }
    }
}

#[test]
fn precondition_delta_additions_and_base_removals_support_both_polarities() {
    for negative in [false, true] {
        let (o, p, a, _) = fixture(false);
        let has = Concept::DataHasValue(p, Literal::int_literal("1"));
        let atom = PreconditionAtom::Class {
            individual: a,
            concept: if negative { Concept::not(has) } else { has },
        };
        let assertion = if negative {
            Axiom::NegativeDataPropertyAssertion(p, a, Literal::int_literal("1"))
        } else {
            Axiom::DataPropertyAssertion(p, a, Literal::int_literal("1"))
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
        let mut base = o;
        base.add_axiom(assertion.clone());
        let session = ReasonerSession::from_ontology(base).unwrap();
        assert!(
            session
                .evaluate_precondition(&atom, &AboxDelta::empty())
                .unwrap()
        );
        assert!(
            !session
                .evaluate_precondition(&atom, &edit(vec![], vec![assertion]))
                .unwrap()
        );
    }
}

#[test]
fn base_removal_survives_later_overlay_cancellation() {
    for slow in [false, true] {
        let (mut o, p, a, _) = fixture(slow);
        let original = Axiom::DataPropertyAssertion(p, a, Literal::int_literal("1"));
        o.add_axiom(original.clone());
        let mut session = ReasonerSession::from_ontology(o).unwrap();
        let temporary = Axiom::NegativeDataPropertyAssertion(p, a, Literal::int_literal("2"));
        session
            .apply_abox_delta(&edit(vec![temporary.clone()], vec![original]))
            .unwrap();
        session
            .apply_abox_delta(&edit(vec![], vec![temporary]))
            .unwrap();
        assert!(
            !session
                .is_instance_of(a, &Concept::DataHasValue(p, Literal::int_literal("1")))
                .unwrap()
        );
        assert_eq!(session.check_consistency(), Consistency::Consistent);
    }
}

#[test]
fn literal_aliases_are_removed_by_asserted_identity() {
    for negative in [false, true] {
        let (o, p, a, _) = fixture(false);
        let assertion = |value: Literal| {
            if negative {
                Axiom::NegativeDataPropertyAssertion(p, a, value)
            } else {
                Axiom::DataPropertyAssertion(p, a, value)
            }
        };
        let first = assertion(Literal::int_literal("1"));
        let alias = assertion(Literal::typed("1.0", Datatype::Decimal));
        let has = Concept::DataHasValue(p, Literal::int_literal("1"));
        let query = if negative { Concept::not(has) } else { has };
        let mut session = ReasonerSession::from_ontology(o).unwrap();
        session
            .apply_abox_delta(&edit(vec![first.clone(), alias.clone()], vec![]))
            .unwrap();
        session
            .apply_abox_delta(&edit(vec![], vec![first]))
            .unwrap();
        assert!(session.is_instance_of(a, &query).unwrap());
        session
            .apply_abox_delta(&edit(vec![], vec![alias]))
            .unwrap();
        assert!(!session.is_instance_of(a, &query).unwrap());
    }
}

#[test]
fn failed_data_update_preserves_ontology_and_baseline() {
    let (mut o, p, a, _) = fixture(false);
    o.add_axiom(Axiom::DataPropertyRange(
        p,
        sroiq_syntax::datatype::DataRange::Datatype(Datatype::Custom("urn:unknown-range".into())),
    ));
    let mut session = ReasonerSession::from_ontology(o).unwrap();
    session.apply_abox_delta(&AboxDelta::empty()).unwrap();
    let before = session.incremental_baseline().unwrap().assertions.clone();
    let result = session.apply_abox_delta(&edit(
        vec![Axiom::DataPropertyAssertion(
            p,
            a,
            Literal::int_literal("1"),
        )],
        vec![],
    ));
    assert!(
        matches!(
            result,
            Err(sroiq_tableau::ReasonerError::IncompleteReasoning)
        ),
        "{result:?}"
    );
    assert_eq!(session.check_consistency(), Consistency::Consistent);
    assert_eq!(session.incremental_baseline().unwrap().assertions, before);
    assert_eq!(session.realize().unwrap().assertions, before);
    assert!(
        !session
            .is_instance_of(a, &Concept::DataHasValue(p, Literal::int_literal("1")))
            .unwrap()
    );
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
            let (base, p, a, _) = fixture(slow);
            let mut session = ReasonerSession::from_ontology(base.clone()).unwrap();
            let assertions = [
                Axiom::DataPropertyAssertion(p, a, Literal::int_literal("1")),
                Axiom::NegativeDataPropertyAssertion(p, a, Literal::int_literal("1")),
            ];
            let has = Concept::DataHasValue(p, Literal::int_literal("1"));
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
fn fresh_data_properties_survive_updates_retractions_and_snapshot_forks() {
    for slow in [false, true] {
        let (o, p, a, _) = fixture(slow);
        let mut session = ReasonerSession::from_ontology(o).unwrap();
        session.apply_abox_delta(&AboxDelta::empty()).unwrap();
        let before = session.clone();
        let baseline = session.incremental_baseline().unwrap();
        assert!(session.intern_data_properties(&[]).is_empty());
        let names = session.intern_data_properties(&["p", "fresh", "fresh"]);
        assert_eq!(names[0], p);
        assert_eq!(names[1], names[2]);
        assert_ne!(names[0], names[1]);
        let fresh = names[1];
        assert_eq!(
            baseline.assertions,
            session.incremental_baseline().unwrap().assertions
        );
        assert!(
            before
                .compiled()
                .source_ontology
                .interner()
                .get_data_property("fresh")
                .is_none()
        );
        let value = Literal::int_literal("7");
        let has = Concept::DataHasValue(fresh, value.clone());
        assert!(!session.is_instance_of(a, &has).unwrap());
        let positive = Axiom::DataPropertyAssertion(fresh, a, value.clone());
        session
            .apply_abox_delta(&edit(vec![positive.clone()], vec![]))
            .unwrap();
        assert!(session.is_instance_of(a, &has).unwrap());
        let with_value = session.clone();
        // Extend again after compiled/base divergence and a populated query cache.
        let later = session.intern_data_properties(&["later", "fresh"]);
        assert_eq!(later[1], fresh);
        assert_ne!(later[0], fresh);
        let negative = Axiom::NegativeDataPropertyAssertion(later[0], a, value.clone());
        session
            .apply_abox_delta(&edit(vec![negative.clone()], vec![positive.clone()]))
            .unwrap();
        assert!(!session.is_instance_of(a, &has).unwrap());
        let forbidden = Concept::DataHasValue(later[0], value.clone());
        assert!(
            session
                .is_instance_of(a, &Concept::not(forbidden.clone()))
                .unwrap()
        );
        assert!(with_value.is_instance_of(a, &has).unwrap());
        assert!(
            with_value
                .compiled()
                .source_ontology
                .interner()
                .get_data_property("later")
                .is_none()
        );
        session
            .apply_abox_delta(&edit(
                vec![Axiom::DataPropertyAssertion(later[0], a, value.clone())],
                vec![],
            ))
            .unwrap();
        assert_eq!(session.check_consistency(), Consistency::Inconsistent);
        session
            .apply_abox_delta(&edit(vec![], vec![negative]))
            .unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        assert!(session.is_instance_of(a, &forbidden).unwrap());
        let live = session.compiled();
        for (iri, id) in [("p", p), ("fresh", fresh), ("later", later[0])] {
            assert_eq!(
                live.source_ontology.interner().get_data_property(iri),
                Some(id)
            );
            assert_eq!(
                live.clausifier_state.interner.get_data_property(iri),
                Some(id)
            );
        }
        let rebuilt = ReasonerSession::from_ontology((*live.source_ontology).clone()).unwrap();
        assert_eq!(
            session.realize().unwrap().assertions,
            rebuilt.realize().unwrap().assertions
        );
        assert_eq!(session.check_consistency(), rebuilt.check_consistency());
        assert!(rebuilt.is_instance_of(a, &forbidden).unwrap());
    }
}

#[test]
fn vocabulary_growth_preserves_existing_constraints_and_base_retractions() {
    let (mut o, p, a, seen) = fixture(true);
    let base = Axiom::DataPropertyAssertion(p, a, Literal::int_literal("1"));
    o.add_axiom(base.clone());
    o.add_axiom(Axiom::FunctionalDataProperty(p));
    let mut session = ReasonerSession::from_ontology(o).unwrap();
    session.apply_abox_delta(&AboxDelta::empty()).unwrap();
    session.apply_abox_delta(&edit(vec![], vec![base])).unwrap();
    let removed = session.clone();
    // Exercise separate name pools (OWL punning) and stable existing IDs.
    let role = session.intern_roles(&["same-iri"])[0];
    let class = session.intern_concepts(&["same-iri"])[0];
    let q = session.intern_data_properties(&["same-iri", "p"]);
    assert_eq!(q[1], p);
    let live = session.compiled();
    assert_eq!(
        live.source_ontology.interner().get_role("same-iri"),
        Some(role)
    );
    assert_eq!(
        live.source_ontology.interner().get_concept("same-iri"),
        Some(class)
    );
    assert_eq!(
        live.source_ontology
            .interner()
            .get_data_property("same-iri"),
        Some(q[0])
    );
    let foreign = Axiom::DataPropertyAssertion(q[0], a, Literal::int_literal("3"));
    session
        .apply_abox_delta(&edit(vec![foreign.clone()], vec![]))
        .unwrap();
    assert!(!session.is_instance_of(a, &Concept::Named(seen)).unwrap());
    assert!(
        !session
            .is_instance_of(a, &Concept::DataHasValue(p, Literal::int_literal("1")))
            .unwrap()
    );
    let first = Axiom::DataPropertyAssertion(p, a, Literal::int_literal("2"));
    session
        .apply_abox_delta(&edit(vec![first], vec![foreign]))
        .unwrap();
    assert_eq!(session.check_consistency(), Consistency::Consistent);
    assert!(session.is_instance_of(a, &Concept::Named(seen)).unwrap());
    // Existing functionality still applies to p, but did not constrain q.
    session
        .apply_abox_delta(&edit(
            vec![Axiom::DataPropertyAssertion(
                p,
                a,
                Literal::int_literal("4"),
            )],
            vec![],
        ))
        .unwrap();
    assert_eq!(session.check_consistency(), Consistency::Inconsistent);
    assert_eq!(removed.check_consistency(), Consistency::Consistent);
    assert!(!removed.is_instance_of(a, &Concept::Named(seen)).unwrap());
}
