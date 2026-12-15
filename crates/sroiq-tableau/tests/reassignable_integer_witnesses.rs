use sroiq_syntax::datatype::{DataRange, Datatype, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::{AlchReasoner, Consistency, Justification, ProofConclusion};
use std::collections::BTreeSet;

#[test]
fn bounded_retry_models_support_disjoint_peer_realization() {
    let o = delayed_key_conflicts(1, 2);
    let individuals = ["a", "peer0"].map(|s| o.interner().get_individual(s).unwrap());
    let concepts = ["Keyed", "Left", "Right"].map(|s| o.interner().get_concept(s).unwrap());
    let session =
        sroiq_tableau::services::ReasonerSession::from_ontology(delayed_key_conflicts(1, 2))
            .unwrap();
    assert_eq!(session.check_consistency(), Consistency::Consistent);
    assert!(session.classify().is_ok());
    for (i, individual) in individuals.into_iter().enumerate() {
        for (j, concept) in concepts.into_iter().enumerate() {
            assert_eq!(
                session
                    .is_instance_of(individual, &Concept::Named(concept))
                    .unwrap(),
                j == 0 || j == i + 1
            );
        }
    }
    assert!(session.realize().is_ok());
}

#[test]
fn finite_key_choices_reject_stale_named_firings() {
    let mut o = delayed_key_conflicts(1, 1);
    let a = o.interner().get_individual("a").unwrap();
    let b = o.interner().get_individual("peer0").unwrap();
    let left = o.interner().get_concept("Left").unwrap();
    let key = o.interner().get_data_property("key").unwrap();
    o.add_axiom(Axiom::ClassAssertion(Concept::not(Concept::Named(left)), b));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataAllValuesFrom(
            key,
            DataRange::OneOf(vec![Literal::int_literal("0"), Literal::int_literal("1")]),
        ),
        a,
    ));
    // Model: a has key 1 and peer0 has key 0. A queued Left(peer0)
    // denial from the rejected key merge must not survive as Left(a).
    let mut reasoner = AlchReasoner::new(o).unwrap();
    assert_eq!(reasoner.check_consistency(), Consistency::Consistent);
    assert!(!reasoner.tableau.had_datatype_choice);
}

fn delayed_key_conflicts(peers: usize, minimum: u32) -> Ontology {
    let mut o = Ontology::new();
    let key = o.interner_mut().intern_data_property("key");
    let a = o.interner_mut().intern_individual("a");
    let keyed = o.interner_mut().intern_concept("Keyed");
    let left = o.interner_mut().intern_concept("Left");
    let right = o.interner_mut().intern_concept("Right");
    o.add_axiom(Axiom::HasKey(Concept::Named(keyed), vec![], vec![key]));
    o.add_axiom(Axiom::DisjointClasses(vec![
        Concept::Named(left),
        Concept::Named(right),
    ]));
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(keyed), a));
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(left), a));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataMinCardinality(
            minimum,
            key,
            DataRange::Datatype(Datatype::NonNegativeInteger),
        ),
        a,
    ));
    for value in 0..peers {
        let b = o.interner_mut().intern_individual(&format!("peer{value}"));
        o.add_axiom(Axiom::ClassAssertion(Concept::Named(keyed), b));
        o.add_axiom(Axiom::ClassAssertion(Concept::Named(right), b));
        o.add_axiom(Axiom::DataPropertyAssertion(
            key,
            b,
            Literal::int_literal(value.to_string()),
        ));
    }
    o
}

#[test]
fn unbounded_witness_retries_after_key_merge_clashes() {
    // No explicit DifferentIndividuals: the integer network cannot pre-exclude
    // these peers. Equality from each rejected key value must be rolled back.
    for peers in 1..8 {
        for minimum in 1..=3 {
            let o = delayed_key_conflicts(peers, minimum);
            let a = o.interner().get_individual("a").unwrap();
            let key = o.interner().get_data_property("key").unwrap();
            let mut reasoner = AlchReasoner::new(o).unwrap();
            assert_eq!(
                reasoner.check_consistency(),
                Consistency::Consistent,
                "peers={peers}, minimum={minimum}"
            );
            assert!(reasoner.tableau.had_datatype_choice);
            let node = reasoner.tableau.abox.node_for_individual(a).unwrap();
            assert_eq!(
                reasoner.tableau.index.data_values_for(node, key).count(),
                minimum as usize
            );
            for value in 0..peers {
                let b = reasoner
                    .tableau
                    .interner
                    .get_individual(&format!("peer{value}"))
                    .unwrap();
                let peer = reasoner.tableau.abox.node_for_individual(b).unwrap();
                let rejected = reasoner
                    .tableau
                    .interner
                    .intern_data_value(&Literal::int_literal(value.to_string()));
                assert_ne!(node, peer, "failed key merge survived rollback");
                assert!(reasoner.tableau.index.contains_data(peer, key, rejected));
                assert!(!reasoner.tableau.index.contains_data(node, key, rejected));
            }
        }
    }
}

#[test]
fn symbolic_witness_continuation_finds_value_after_shortlist_conflicts() {
    // Assign 8, 16 and 32 to a: the first shortlist batches are rejected by
    // key merges, but the ontology has an explicit model at the next integer.
    // The branch-local continuation must retain the joint network after each
    // shortlist is exhausted instead of returning Unknown at an arbitrary
    // retry boundary.
    for peers in [8, 16, 32] {
        let mut reasoner = AlchReasoner::new(delayed_key_conflicts(peers, 1)).unwrap();
        assert_eq!(reasoner.check_consistency(), Consistency::Consistent);
        let a = reasoner
            .tableau
            .interner
            .get_individual("a")
            .expect("a is interned");
        let node = reasoner.tableau.abox.node_for_individual(a).unwrap();
        let key = reasoner
            .tableau
            .interner
            .get_data_property("key")
            .expect("key is interned");
        let values: Vec<_> = reasoner.tableau.index.data_values_for(node, key).collect();
        assert_eq!(values.len(), 1);
        let literal = reasoner
            .tableau
            .interner
            .resolve_literal(*values[0].0)
            .expect("witness literal");
        assert_eq!(literal.lexical, peers.to_string());
        assert!(reasoner.tableau.had_datatype_choice);
        let profile = reasoner.search_profile();
        assert!(profile.data_witness_extensions >= 1);
        assert!(profile.symbolic_data_solves >= profile.symbolic_data_models);
        assert!(profile.symbolic_data_models >= 1);
        assert!(profile.symbolic_component_solves >= profile.symbolic_data_solves);
        assert!(profile.symbolic_component_variables >= profile.symbolic_component_solves);
        assert!(profile.symbolic_component_rebuilds >= 1);
    }
}

#[test]
fn symbolic_witness_rejections_keep_their_object_side_clash_proofs() {
    // These are not syntactically pre-excluded: there is no
    // DifferentIndividuals assertion.  Each rejected integer must therefore
    // retain the actual key-merge/disjointness branch failure that made it
    // unavailable to the persistent symbolic network.
    let peers = 8;
    let mut reasoner = AlchReasoner::new(delayed_key_conflicts(peers, 1)).unwrap();
    assert_eq!(reasoner.check_consistency(), Consistency::Consistent);
    let a = reasoner.tableau.interner.get_individual("a").unwrap();
    let node = reasoner.tableau.abox.node_for_individual(a).unwrap();
    let key = reasoner.tableau.interner.get_data_property("key").unwrap();

    let mut rejected = BTreeSet::new();
    for (_, proof) in reasoner.tableau.proof.iter() {
        let ProofConclusion::DataValueExclusion { from, p, value } = &proof.conclusion else {
            continue;
        };
        if *from != node || *p != key {
            continue;
        }
        let Justification::DataWitnessRejection {
            candidate,
            failures,
        } = &proof.justification
        else {
            panic!("data exclusion must retain a rejection justification");
        };
        assert!(reasoner.tableau.proof.get(*candidate).is_some());
        assert!(!failures.is_empty());
        assert!(failures.iter().all(|failure| {
            matches!(
                reasoner
                    .tableau
                    .proof
                    .get(*failure)
                    .map(|node| &node.conclusion),
                Some(ProofConclusion::Clash { .. })
            )
        }));
        rejected.insert(value.lexical.clone());
    }

    assert_eq!(
        rejected,
        (0..peers).map(|value| value.to_string()).collect(),
        "every failed key value has a retained clash proof"
    );
}

#[test]
fn unbounded_key_witness_avoids_a_known_conflict_before_commit() {
    let mut o = Ontology::new();
    let key = o.interner_mut().intern_data_property("key");
    let a = o.interner_mut().intern_individual("a");
    let b = o.interner_mut().intern_individual("b");
    let keyed = o.interner_mut().intern_concept("Keyed");
    o.add_axiom(Axiom::HasKey(Concept::Named(keyed), vec![], vec![key]));
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(keyed), a));
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(keyed), b));
    o.add_axiom(Axiom::DifferentIndividuals(vec![a, b]));
    o.add_axiom(Axiom::DataPropertyAssertion(
        key,
        b,
        Literal::int_literal("0"),
    ));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(key, DataRange::Datatype(Datatype::Integer)),
        a,
    ));
    assert_eq!(
        AlchReasoner::new(o).unwrap().check_consistency(),
        Consistency::Consistent
    );
}
