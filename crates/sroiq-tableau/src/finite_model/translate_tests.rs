use super::*;
use crate::CancellationToken;
use crate::finite_model::{CandidateLimits, UncheckedModel, validate_model};
use sroiq_syntax::datatype::Literal;
use sroiq_syntax::{Axiom, Concept, Role};

fn checked(source: Arc<Ontology>, interpretation: Interpretation) -> Arc<OwnedValidatedModel> {
    let owner = Arc::clone(&source);
    Arc::new(
        validate_model(
            source.as_ref(),
            UncheckedModel::new(source.as_ref(), interpretation),
            &CandidateLimits::default(),
            None,
        )
        .unwrap()
        .into_owned(owner)
        .unwrap(),
    )
}

fn source_and_model() -> (Arc<Ontology>, Arc<OwnedValidatedModel>) {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("urn:A");
    let b = source.interner_mut().intern_concept("urn:B");
    let _private_concept = source.interner_mut().intern_anonymous_concept();
    let p = source.interner_mut().intern_role("urn:p");
    let _q = source.interner_mut().intern_role("urn:q");
    let _private_role = source.interner_mut().intern_anonymous_role();
    let alice = source.interner_mut().intern_individual("urn:alice");
    let bob = source.interner_mut().intern_individual("urn:bob");
    let alias = source.interner_mut().intern_individual("urn:alias");
    let d = source.interner_mut().intern_data_property("urn:d");
    let _e = source.interner_mut().intern_data_property("urn:e");
    source.extend_axioms([
        Axiom::ClassAssertion(Concept::Named(a), alice),
        Axiom::ClassAssertion(Concept::Named(b), bob),
        Axiom::SameIndividual(vec![alice, alias]),
        Axiom::ObjectPropertyAssertion(Role::Atomic(p), alice, bob),
        Axiom::ObjectPropertyAssertion(Role::Inverse(p), bob, alice),
        Axiom::DataPropertyAssertion(d, alice, Literal::int_literal("+001")),
    ]);
    let interpretation = Interpretation {
        objects: 2,
        individuals: vec![0, 1, 0],
        classes: vec![vec![true, false], vec![false, true], vec![true, true]],
        roles: vec![
            BTreeSet::from([(0, 1)]),
            BTreeSet::new(),
            BTreeSet::from([(1, 0)]),
        ],
        data: vec![BTreeSet::from([(0, 1)]), BTreeSet::new()],
    };
    let source = Arc::new(source);
    let model = checked(Arc::clone(&source), interpretation);
    (source, model)
}

fn reordered_target() -> Arc<Ontology> {
    let mut target = Ontology::new();
    let b = target.interner_mut().intern_concept("urn:B");
    let a = target.interner_mut().intern_concept("urn:A");
    let _new = target.interner_mut().intern_concept("urn:target-only");
    let _private_concept = target.interner_mut().intern_anonymous_concept();
    let _q = target.interner_mut().intern_role("urn:q");
    let p = target.interner_mut().intern_role("urn:p");
    let _private_role = target.interner_mut().intern_anonymous_role();
    let alias = target.interner_mut().intern_individual("urn:alias");
    let bob = target.interner_mut().intern_individual("urn:bob");
    let alice = target.interner_mut().intern_individual("urn:alice");
    let _e = target.interner_mut().intern_data_property("urn:e");
    let d = target.interner_mut().intern_data_property("urn:d");
    target.extend_axioms([
        Axiom::ClassAssertion(Concept::Named(a), alice),
        Axiom::ClassAssertion(Concept::Named(b), bob),
        Axiom::SameIndividual(vec![alice, alias]),
        Axiom::ObjectPropertyAssertion(Role::Atomic(p), alice, bob),
        Axiom::ObjectPropertyAssertion(Role::Inverse(p), bob, alice),
        Axiom::DataPropertyAssertion(d, alias, Literal::int_literal("1")),
    ]);
    Arc::new(target)
}

#[test]
fn translation_uses_iris_and_preserves_aliases_inverse_edges_and_values() {
    let (_source, model) = source_and_model();
    let target = reordered_target();
    let limits = CandidateLimits::default();
    let budget = Budget::new(&limits, None);
    let translated = translate_model_proposal(&model, Arc::clone(&target), &budget).unwrap();
    assert!(Arc::ptr_eq(translated.source(), &target));
    let interpretation = translated.interpretation();
    assert_eq!(interpretation.individuals, vec![0, 1, 0]);
    assert_eq!(interpretation.classes[0], vec![false, true]);
    assert_eq!(interpretation.classes[1], vec![true, false]);
    assert_eq!(interpretation.classes[2], vec![false, false]);
    assert_eq!(interpretation.classes[3], vec![false, false]);
    assert!(interpretation.roles[0].is_empty());
    assert_eq!(interpretation.roles[1], BTreeSet::from([(0, 1)]));
    assert!(interpretation.roles[2].is_empty());
    assert!(interpretation.data[0].is_empty());
    assert_eq!(interpretation.data[1], BTreeSet::from([(0, 1)]));
}

#[test]
fn target_validation_rejects_invalidated_proposals() {
    let (_source, model) = source_and_model();
    let mut target = (*reordered_target()).clone();
    let a = target.interner().get_concept("urn:A").unwrap();
    let alice = target.interner().get_individual("urn:alice").unwrap();
    target.add_axiom(Axiom::ClassAssertion(
        Concept::not(Concept::Named(a)),
        alice,
    ));
    let limits = CandidateLimits::default();
    let budget = Budget::new(&limits, None);
    assert!(matches!(
        translate_model_proposal(&model, Arc::new(target), &budget),
        Err(ModelRejection::Violated(_))
    ));
}

#[test]
fn anonymous_or_new_target_individuals_and_cancellation_decline_transport() {
    let (_source, model) = source_and_model();
    let mut target = (*reordered_target()).clone();
    target.interner_mut().intern_individual("urn:new");
    let limits = CandidateLimits::default();
    let budget = Budget::new(&limits, None);
    assert!(matches!(
        translate_model_proposal(&model, Arc::new(target), &budget),
        Err(ModelRejection::Unsupported)
    ));

    let token = CancellationToken::new();
    token.cancel();
    let budget = Budget::new(&limits, Some(&token));
    assert!(matches!(
        translate_model_proposal(&model, reordered_target(), &budget),
        Err(ModelRejection::Resource(CandidateMiss::Cancelled))
    ));
}

#[test]
fn translation_obeys_the_shared_allocation_budget() {
    let (_source, model) = source_and_model();
    let limits = CandidateLimits {
        rust_bytes: 0,
        ..CandidateLimits::default()
    };
    let budget = Budget::new(&limits, None);
    assert!(matches!(
        translate_model_proposal(&model, reordered_target(), &budget),
        Err(ModelRejection::Resource(CandidateMiss::Budget))
    ));
}
