//! Semantic acceptance of reduced compilation through the public query,
//! provenance and update APIs. Baseline and candidate share the same calculus.
use sroiq_syntax::{Axiom, AxiomId, Concept, ConceptName, IndividualName, Ontology, Role};
use sroiq_tableau::closure_discovery::{DiscoveryOptions, NamedConsequence, discover_closures};
use sroiq_tableau::services::{explain_instance, explain_subsumption};
use sroiq_tableau::{
    AboxDelta, AlchReasoner, CompiledOntology, Consistency, ForallMode, ReasonerSession,
};
use std::collections::BTreeSet;
use std::sync::Arc;

fn fixture() -> (Ontology, [ConceptName; 4], IndividualName) {
    let mut o = Ontology::new();
    let names = ["A", "B", "C", "Unused"].map(|iri| o.interner_mut().intern_concept(iri));
    let i = o.interner_mut().intern_individual("i");
    (o, names, i)
}

fn session(o: &Ontology, eliminate: bool, mode: ForallMode) -> ReasonerSession {
    ReasonerSession::from_compiled(Arc::new(
        CompiledOntology::compile_with_definition_elimination(o.clone(), eliminate).unwrap(),
    ))
    .with_forall_mode(mode)
}

#[test]
fn named_and_complex_queries_survive_elimination_in_both_universal_modes() {
    let (mut o, [a, b, c, unused], i) = fixture();
    let r = Role::Atomic(o.interner_mut().intern_role("r"));
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(a),
        Concept::and([Concept::named(b), Concept::forall(r, Concept::named(c))]),
    ]));
    o.add_axiom(Axiom::ClassAssertion(Concept::named(b), i));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::at_most(0, r, Concept::Top),
        i,
    ));
    for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
        let base = session(&o, false, mode);
        let reduced = session(&o, true, mode);
        assert_eq!(reduced.compiled().definition_plan.len(), 1);
        assert_eq!(
            reduced.compiled().source_ontology.axioms_slice(),
            o.axioms_slice()
        );
        for class in [a, b, c, unused] {
            let query = Concept::named(class);
            assert_eq!(
                base.is_satisfiable(&query).unwrap(),
                reduced.is_satisfiable(&query).unwrap()
            );
            assert_eq!(
                base.is_instance_of(i, &query).unwrap(),
                reduced.is_instance_of(i, &query).unwrap()
            );
            for sup in [a, b, c, unused] {
                assert_eq!(
                    base.is_named_subsumed_by(class, sup).unwrap(),
                    reduced.is_named_subsumed_by(class, sup).unwrap()
                );
            }
        }
        assert!(
            reduced.is_instance_of(i, &Concept::named(a)).unwrap(),
            "vacuous forall implies the eliminated class"
        );
        assert!(
            !reduced
                .is_instance_of(i, &Concept::not(Concept::named(a)))
                .unwrap()
        );
        assert_eq!(
            base.classify().unwrap().direct_subsumptions,
            reduced.classify().unwrap().direct_subsumptions
        );
        assert_eq!(
            base.realize().unwrap().assertions,
            reduced.realize().unwrap().assertions
        );
    }
}

#[test]
fn definition_sources_used_only_by_the_query_are_lifted_before_projection() {
    let (mut o, [a, b, c, _], i) = fixture();
    let da = o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(a),
        Concept::named(b),
    ]));
    let db = o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(b),
        Concept::named(c),
    ]));
    let fact = o.add_axiom(Axiom::ClassAssertion(Concept::named(c), i));
    let proof = explain_instance(&o, i, &Concept::named(a))
        .unwrap()
        .unwrap();
    let support: BTreeSet<_> = proof
        .used_axioms()
        .into_iter()
        .filter(|id| o.axiom(*id).is_some())
        .collect();
    assert_eq!(support, BTreeSet::from([da, db, fact]));
    assert!(proof.render().contains("definition support:"));
    // Each source is necessary. Recompile each original subset independently;
    // inheriting the complete source's substitution would make this unsound.
    for missing in support.iter().copied() {
        let mut subset = Ontology::with_interner(o.interner().clone());
        for (id, axiom) in o.axioms().filter(|(id, _)| *id != missing) {
            assert!(support.contains(&id));
            subset.add_axiom(axiom.clone());
        }
        assert!(
            !ReasonerSession::from_ontology(subset)
                .unwrap()
                .is_instance_of(i, &Concept::named(a))
                .unwrap(),
            "definition/fact {missing:?} was not necessary"
        );
    }
    let report = discover_closures(&o, DiscoveryOptions::default()).unwrap();
    assert!(report.complete());
    let found = report
        .closures
        .iter()
        .find(|entry| {
            entry.consequence
                == NamedConsequence::Instance {
                    individual: i,
                    class: a,
                }
        })
        .unwrap();
    assert_eq!(found.support, support);
}

#[test]
fn disjunctive_refutations_keep_the_residual_axiom_and_every_defining_source() {
    let (mut o, [a, b, c, _], _) = fixture();
    let union = o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(a),
        Concept::or([Concept::named(b), Concept::named(c)]),
    ]));
    let b_empty = o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::Bottom));
    let c_empty = o.add_axiom(Axiom::SubClassOf(Concept::named(c), Concept::Bottom));
    let proof = explain_subsumption(&o, &Concept::named(a), &Concept::Bottom)
        .unwrap()
        .unwrap();
    let support: BTreeSet<_> = proof
        .used_axioms()
        .into_iter()
        .filter(|id| o.axiom(*id).is_some())
        .collect();
    assert_eq!(support, BTreeSet::from([union, b_empty, c_empty]));
}

#[test]
fn abox_add_remove_and_forks_rewrite_against_the_frozen_definitions() {
    let (mut o, [a, b, c, _], i) = fixture();
    let r = Role::Atomic(o.interner_mut().intern_role("r"));
    let j = o.interner_mut().intern_individual("j");
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(a),
        Concept::and([Concept::named(b), Concept::exists(r, Concept::named(c))]),
    ]));
    let original = ReasonerSession::from_ontology(o.clone()).unwrap();
    let mut changed = original.clone();
    let assertion = Axiom::ClassAssertion(Concept::named(a), i);
    changed
        .apply_abox_delta(&AboxDelta {
            adds: vec![assertion.clone()],
            removes: vec![],
        })
        .unwrap();
    assert!(changed.is_instance_of(i, &Concept::named(b)).unwrap());
    assert!(changed.is_instance_of(i, &Concept::named(a)).unwrap());
    assert!(!original.is_instance_of(i, &Concept::named(b)).unwrap());
    changed
        .apply_abox_delta(&AboxDelta {
            adds: vec![],
            removes: vec![assertion],
        })
        .unwrap();
    assert!(!changed.is_instance_of(i, &Concept::named(a)).unwrap());
    changed
        .apply_abox_delta(&AboxDelta {
            adds: vec![
                Axiom::ClassAssertion(Concept::named(b), i),
                Axiom::ClassAssertion(Concept::named(c), j),
                Axiom::ObjectPropertyAssertion(r, i, j),
            ],
            removes: vec![],
        })
        .unwrap();
    assert!(changed.is_instance_of(i, &Concept::named(a)).unwrap());
    assert_eq!(changed.compiled().definition_plan.len(), 1);
}

#[test]
fn unused_illegal_definition_does_not_evade_original_simple_role_validation() {
    let (mut o, [a, _, _, _], _) = fixture();
    let r = Role::Atomic(o.interner_mut().intern_role("r"));
    o.add_axiom(Axiom::TransitiveObjectProperty(r));
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(a),
        Concept::at_most(1, r, Concept::Top),
    ]));
    for eliminate in [false, true] {
        assert!(
            CompiledOntology::compile_with_definition_elimination(o.clone(), eliminate).is_err()
        );
    }
}

#[test]
fn changed_definition_and_added_second_equation_require_fresh_semantics() {
    let (mut o, [a, b, c, _], i) = fixture();
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(a),
        Concept::named(b),
    ]));
    o.add_axiom(Axiom::ClassAssertion(Concept::named(b), i));
    let old = ReasonerSession::from_ontology(o.clone()).unwrap();
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(a),
        Concept::not(Concept::named(c)),
    ]));
    o.add_axiom(Axiom::ClassAssertion(Concept::named(c), i));
    assert_eq!(old.check_consistency(), Consistency::Consistent);
    for eliminate in [false, true] {
        assert_eq!(
            session(&o, eliminate, ForallMode::Incremental).check_consistency(),
            Consistency::Inconsistent
        );
    }
}

#[test]
fn reduced_snapshots_do_not_offer_raw_label_model_or_completion_shortcuts() {
    let (mut o, [a, b, _, _], _) = fixture();
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(a),
        Concept::named(b),
    ]));
    let compiled = Arc::new(CompiledOntology::compile(o).unwrap());
    let mut reasoner = AlchReasoner::empty_seeded(compiled);
    assert!(
        reasoner
            .probe_pseudo_model(a, false, None)
            .unwrap()
            .is_none()
    );
    assert!(
        reasoner
            .begin_concept_completion(a, None)
            .unwrap()
            .is_none()
    );
    assert_eq!(
        reasoner
            .probe_named_subsumed_by_reusable(a, b, None)
            .unwrap(),
        Consistency::Inconsistent
    );
    assert_eq!(
        reasoner.probe_named_satisfiable_reusable(a, None).unwrap(),
        Consistency::Consistent
    );
    let token = sroiq_tableau::cancel::CancellationToken::new();
    token.cancel();
    assert!(
        reasoner
            .probe_named_subsumed_by(a, b, Some(&token))
            .is_err()
    );
}

#[test]
fn chained_augmentations_retain_query_definition_support_with_stable_ids() {
    let (mut o, [a, b, _, _], i) = fixture();
    let definition = o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(a),
        Concept::named(b),
    ]));
    let base = CompiledOntology::compile(o).unwrap();
    let first = base.extend_with_augmentation(Axiom::ClassAssertion(Concept::named(a), i));
    let second =
        first.extend_with_augmentation(Axiom::ClassAssertion(Concept::not(Concept::named(b)), i));
    assert_eq!(
        second.source_origins.lift([AxiomId::from_raw(1)]),
        BTreeSet::from([definition, AxiomId::from_raw(1)])
    );
    assert_eq!(base.source_axiom_count, 1);
    assert_eq!(second.source_axiom_count, 3);
    assert_eq!(
        AlchReasoner::for_compiled(Arc::new(second)).check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn vacuous_universals_on_both_sides_of_a_residual_gci_are_not_missing_guards() {
    let (mut o, [empty, not_union, _, _], _) = fixture();
    let [p, q, r, s] =
        ["p", "q", "r", "s"].map(|iri| Role::Atomic(o.interner_mut().intern_role(iri)));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(empty),
        Concept::at_least(1, p, Concept::Top),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(empty),
        Concept::at_most(0, p, Concept::Top),
    ));
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(not_union),
        Concept::and([
            Concept::forall(q, Concept::named(empty)),
            Concept::forall(r, Concept::named(empty)),
        ]),
    ]));
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(not_union),
        Concept::forall(s, Concept::named(empty)),
    ]));
    let union = Concept::or([
        Concept::exists(q, Concept::Top),
        Concept::exists(r, Concept::Top),
    ]);
    let some_s = Concept::exists(s, Concept::Top);
    for eliminate in [false, true] {
        for mode in [ForallMode::Incremental, ForallMode::FullBfs] {
            let session = session(&o, eliminate, mode);
            assert!(
                session
                    .is_subsumed_by(&union, &some_s)
                    .unwrap()
                    .try_holds()
                    .unwrap()
            );
            assert!(
                session
                    .is_subsumed_by(&some_s, &union)
                    .unwrap()
                    .try_holds()
                    .unwrap()
            );
        }
    }
}

#[test]
fn rewritten_assertions_fold_boolean_constants_before_structural_naming() {
    let (mut o, [a, b, _, _], i) = fixture();
    let r = Role::Atomic(o.interner_mut().intern_role("r"));
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(a),
        Concept::or([Concept::at_least(0, r, Concept::Top), Concept::named(b)]),
    ]));
    for eliminate in [false, true] {
        let session = session(&o, eliminate, ForallMode::Incremental);
        assert!(session.is_instance_of(i, &Concept::named(a)).unwrap());
        assert!(
            explain_instance(&o, i, &Concept::named(a))
                .unwrap()
                .is_some()
        );
    }
}

#[test]
fn alias_elimination_preserves_self_disjointness_and_its_proof() {
    let (mut o, [a, b, _, _], i) = fixture();
    let definition = o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(a),
        Concept::named(b),
    ]));
    let disjoint = o.add_axiom(Axiom::DisjointClasses(vec![
        Concept::named(a),
        Concept::named(b),
    ]));
    let assertion = o.add_axiom(Axiom::ClassAssertion(Concept::named(a), i));
    let proof = sroiq_tableau::services::explain_inconsistency(&o)
        .unwrap()
        .unwrap();
    assert_eq!(
        proof.used_axioms(),
        BTreeSet::from([definition, disjoint, assertion])
    );
}

#[test]
fn query_fragment_fallback_replays_previous_private_and_synced_overlays() {
    let (mut o, [a, b, _, _], i) = fixture();
    let r = Role::Atomic(o.interner_mut().intern_role("r"));
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(a),
        Concept::named(b),
    ]));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(b),
        Concept::at_most(1, r, Concept::Top),
    ));
    let base = CompiledOntology::compile(o).unwrap();
    assert!(!base.definition_plan.is_empty());
    for sync in [false, true] {
        let fact = Axiom::ClassAssertion(Concept::named(a), i);
        let first = if sync {
            base.extend_with_batch_augmentation_with_source_sync(&[fact])
        } else {
            base.extend_with_augmentation(fact)
        };
        let nominal = first.extend_with_augmentation(Axiom::ClassAssertion(Concept::Nominal(i), i));
        assert!(nominal.definition_plan.is_empty());
        assert_eq!(nominal.source_axiom_count, 4);
        assert_eq!(nominal.source_ontology.len(), if sync { 3 } else { 2 });
        let denial = nominal
            .extend_with_augmentation(Axiom::ClassAssertion(Concept::not(Concept::named(b)), i));
        assert_eq!(
            AlchReasoner::for_compiled(Arc::new(denial)).check_consistency(),
            Consistency::Inconsistent
        );
        assert_eq!(
            AlchReasoner::for_compiled(Arc::new(first)).check_consistency(),
            Consistency::Consistent
        );
    }
}

#[test]
fn renamed_reordered_and_redundant_definitions_preserve_query_answers() {
    for variant in 0..6 {
        let mut o = Ontology::new();
        for n in 0..variant {
            o.interner_mut().intern_concept(&format!("unused:{n}"));
        }
        let [a, b, c, d] = ["A", "B", "C", "D"].map(|name| {
            o.interner_mut()
                .intern_concept(&format!("renamed:{variant}:{name}"))
        });
        let i = o.interner_mut().intern_individual("i");
        let r = Role::Atomic(o.interner_mut().intern_role("r"));
        let existential = Concept::exists(r, Concept::named(d));
        let mut axioms = vec![
            Axiom::EquivalentClasses(vec![Concept::named(a), Concept::named(b)]),
            Axiom::EquivalentClasses(vec![Concept::named(a), Concept::named(c)]),
            Axiom::SubClassOf(Concept::named(b), existential.clone()),
            Axiom::ClassAssertion(Concept::named(c), i),
        ];
        axioms.rotate_left(variant % 4);
        if variant % 2 == 1 {
            axioms.reverse();
        }
        axioms.push(axioms[0].clone());
        o.extend_axioms(axioms);
        for eliminate in [false, true] {
            let session = session(&o, eliminate, ForallMode::Incremental);
            assert_eq!(session.check_consistency(), Consistency::Consistent);
            assert!(session.is_instance_of(i, &Concept::named(a)).unwrap());
            assert!(session.is_instance_of(i, &existential).unwrap());
            assert!(!session.is_instance_of(i, &Concept::named(d)).unwrap());
        }
    }
}
