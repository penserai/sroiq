//! Symbolic maximum controls and public query/update representation boundaries.
use sroiq_syntax::{Axiom, Concept, DataRange, Datatype, Ontology, Role};
use sroiq_tableau::precondition::AboxDelta;
use sroiq_tableau::services::{SatisfiabilityResult, SubsumptionResult};
use sroiq_tableau::{
    AlchReasoner, CancellationToken, CompiledOntology, Consistency, IncompletenessReason,
    ReasonerError, ReasonerSession,
};
use std::sync::Arc;

fn maximum(data: bool) -> (Ontology, Concept, sroiq_syntax::IndividualName) {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_individual("urn:maximum:a");
    let c = if data {
        let p = source.interner_mut().intern_data_property("urn:maximum:p");
        Concept::data_at_most(u32::MAX, p, DataRange::Datatype(Datatype::Integer))
    } else {
        let r = Role::Atomic(source.interner_mut().intern_role("urn:maximum:r"));
        Concept::at_most(u32::MAX, r, Concept::Top)
    };
    (source, c, a)
}

#[test]
fn source_and_contrapositive_limits_are_typed_resource_misses() {
    for data in [false, true] {
        for eliminate in [false, true] {
            let (mut source, c, a) = maximum(data);
            source.add_axiom(Axiom::ClassAssertion(Concept::not(c), a));
            assert!(
                matches!(CompiledOntology::compile_with_definition_elimination(source, eliminate),
            Err(ReasonerError::Normalization { error: sroiq_normalize::NnfError::CardinalityOverflow { required: 4_294_967_296, data: actual }, .. }) if data == actual)
            );
            let (mut source, c, _) = maximum(data);
            let name = source.interner_mut().intern_concept("urn:maximum:A");
            source.add_axiom(Axiom::SubClassOf(c, Concept::Named(name)));
            assert!(matches!(
                CompiledOntology::compile_with_definition_elimination(source, eliminate),
                Err(ReasonerError::Normalization { .. })
            ));
        }
    }
}

#[test]
fn query_denials_never_use_partial_normalization_as_a_model_or_proof() {
    for data in [false, true] {
        let (source, c, a) = maximum(data);
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_finite_models(false);
        assert_eq!(
            session.is_satisfiable(&Concept::not(c.clone())).unwrap(),
            SatisfiabilityResult::Unknown
        );
        let report = session
            .is_satisfiable_report(&Concept::not(c.clone()))
            .unwrap();
        assert_eq!(report.verdict, SatisfiabilityResult::Unknown);
        assert!(matches!(
            report.incompleteness_reasons.as_slice(),
            [IncompletenessReason::NormalizationLimit { .. }]
        ));
        assert_eq!(
            session.is_subsumed_by(&Concept::Top, &c).unwrap(),
            SubsumptionResult::Unknown
        );
        let report = session.is_subsumed_by_report(&Concept::Top, &c).unwrap();
        assert_eq!(report.verdict, SubsumptionResult::Unknown);
        assert!(matches!(
            report.incompleteness_reasons.as_slice(),
            [IncompletenessReason::NormalizationLimit { .. }]
        ));
        assert!(matches!(
            session.is_instance_of(a, &c),
            Err(ReasonerError::IncompleteReasoning)
        ));
        let report = session.is_instance_of_report(a, &c).unwrap();
        assert_eq!(report.verdict, sroiq_tableau::EntailmentResult::Unknown);
        assert!(matches!(
            report.incompleteness_reasons.as_slice(),
            [IncompletenessReason::NormalizationLimit { .. }]
        ));
        let token = CancellationToken::new();
        token.cancel();
        assert!(matches!(
            session.is_instance_of_report_with_cancel(a, &c, &token),
            Err(ReasonerError::Cancelled)
        ));
        // A positive maximum itself fits, even at MAX. No overbroad source guard.
        assert_eq!(
            session.is_satisfiable(&c).unwrap(),
            SatisfiabilityResult::Satisfiable
        );
        let report = session.is_satisfiable_report(&c).unwrap();
        assert_eq!(report.verdict, SatisfiabilityResult::Satisfiable);
        assert!(report.is_complete());
        assert!(report.incompleteness_reasons.is_empty());
    }
}

#[test]
fn failed_batch_state_is_sticky_and_cancellation_has_precedence() {
    let (source, c, a) = maximum(false);
    let base = CompiledOntology::compile(source).unwrap();
    let incomplete = base.extend_with_augmentation(Axiom::ClassAssertion(Concept::not(c), a));
    assert!(incomplete.clausifier_state.normalization_error.is_some());
    let chained = incomplete.extend_with_augmentation(Axiom::ClassAssertion(Concept::Bottom, a));
    let mut reasoner = AlchReasoner::for_compiled(Arc::new(chained));
    let report = reasoner.check_consistency_report();
    assert_eq!(report.verdict, Consistency::Unknown);
    assert!(matches!(
        report.incompleteness_reasons.as_slice(),
        [IncompletenessReason::NormalizationLimit {
            error: sroiq_normalize::NnfError::CardinalityOverflow {
                required: 4_294_967_296,
                data: false,
            },
            ..
        }]
    ));
    let token = CancellationToken::new();
    token.cancel();
    assert!(reasoner.check_consistency_with_cancel(&token).is_err());
}

#[test]
fn partial_compiled_views_cannot_enter_profile_or_cached_model_shortcuts() {
    let (mut source, c, a) = maximum(false);
    let name = source.interner_mut().intern_concept("urn:maximum:A");
    let base = CompiledOntology::compile(source).unwrap();
    let partial = base.extend_with_augmentation(Axiom::ClassAssertion(Concept::not(c), a));
    let session = ReasonerSession::from_compiled(Arc::new(partial));
    assert_eq!(session.check_consistency(), Consistency::Unknown);
    assert!(matches!(
        session
            .check_consistency_report()
            .incompleteness_reasons
            .as_slice(),
        [IncompletenessReason::NormalizationLimit { .. }]
    ));
    assert!(session.classify().is_err());
    assert!(session.realize().is_err());
    assert!(session.classify_relaxed_el().is_err());
    assert_eq!(
        session.is_satisfiable(&Concept::Named(name)).unwrap(),
        SatisfiabilityResult::Unknown
    );
    assert_eq!(
        session.is_named_subsumed_by(name, name).unwrap(),
        SubsumptionResult::Unknown
    );
    assert!(session.cached_countermodel().is_none());
}

#[test]
fn absorbed_data_domains_still_check_exact_negative_maxima() {
    for data in [false, true] {
        let (mut source, c, _) = maximum(data);
        let p = source
            .interner_mut()
            .intern_data_property("urn:maximum:domain");
        source.add_axiom(Axiom::DataPropertyDomain(p, Concept::not(c)));
        assert!(matches!(
            CompiledOntology::compile(source),
            Err(ReasonerError::Normalization { .. })
        ));
    }
}

#[test]
fn definition_fallback_preserves_the_resource_miss_without_panicking() {
    let (mut source, c, a) = maximum(false);
    let name = source
        .interner_mut()
        .intern_concept("urn:maximum:UnusedDefinition");
    source.add_axiom(Axiom::EquivalentClasses(vec![Concept::Named(name), c]));
    let compiled = CompiledOntology::compile_with_definition_elimination(source, true).unwrap();
    // Key overlays require restoring the original equations. Their negative
    // direction cannot be represented, even though unused substitution fit.
    let extended =
        compiled.extend_with_augmentation(Axiom::HasKey(Concept::Nominal(a), vec![], vec![]));
    assert!(extended.clausifier_state.normalization_error.is_some());
    assert_eq!(
        AlchReasoner::for_compiled(Arc::new(extended)).check_consistency(),
        Consistency::Unknown
    );
}

#[test]
fn failed_staged_edit_preserves_the_published_source_and_model_store() {
    let (source, c, a) = maximum(false);
    let mut session = ReasonerSession::from_ontology(source)
        .unwrap()
        .with_finite_models(false);
    let before = session.compiled().source_ontology.clone();
    let delta = AboxDelta {
        adds: vec![Axiom::ClassAssertion(Concept::not(c.clone()), a)],
        removes: vec![],
    };
    assert!(session.apply_abox_delta(&delta).is_err());
    assert!(Arc::ptr_eq(&before, &session.compiled().source_ontology));
    assert_eq!(
        session.is_satisfiable(&c).unwrap(),
        SatisfiabilityResult::Satisfiable
    );
}
