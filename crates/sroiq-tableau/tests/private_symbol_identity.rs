//! Original vocabulary must survive normalization and public result projection.
use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::{ForallMode, ReasonerSession};

#[test]
fn generated_looking_original_class_is_public_in_every_result() {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    let reserved = source
        .interner_mut()
        .intern_concept("__sroiq:concept:0123456789abcdef");
    let i = source.interner_mut().intern_individual("i");
    let j = source.interner_mut().intern_individual("j");
    source.add_axiom(Axiom::SubClassOf(
        Concept::Named(a),
        Concept::Named(reserved),
    ));
    source.add_axiom(Axiom::ClassAssertion(Concept::Named(a), i));
    let public_fact = source.add_axiom(Axiom::ClassAssertion(Concept::Named(reserved), j));
    for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
        let session = ReasonerSession::from_ontology(source.clone())
            .unwrap()
            .with_forall_mode(mode);
        let hierarchy = session.classify().unwrap();
        assert!(
            hierarchy.concepts.contains(&reserved),
            "an original IRI is public regardless of spelling"
        );
        assert!(hierarchy.direct_subsumptions.contains(&(a, reserved)));
        assert!(
            session
                .is_instance_of(i, &Concept::Named(reserved))
                .unwrap()
        );
        assert!(
            !session
                .is_instance_of(i, &Concept::not(Concept::Named(reserved)))
                .unwrap()
        );
        let proof =
            sroiq_tableau::services::explain_instance(&source, j, &Concept::Named(reserved))
                .unwrap()
                .unwrap();
        let originals = proof
            .used_axioms()
            .into_iter()
            .filter(|id| source.axiom(*id).is_some())
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(originals, std::collections::BTreeSet::from([public_fact]));
        let realization = session.realize().unwrap();
        assert!(realization.assertions.contains(&(reserved, j)));
        assert!(
            realization
                .assertions
                .iter()
                .any(|(c, ind)| *c == a && *ind == i)
        );
    }
}

#[test]
fn user_iri_matching_a_prior_wrapper_stays_independent_through_edits_and_rebuilds() {
    use sroiq_tableau::{AboxDelta, CompiledOntology, Consistency};
    use std::sync::Arc;
    let mut source = Ontology::new();
    let [a, b] = ["A", "B"].map(|s| source.interner_mut().intern_concept(s));
    let r = sroiq_syntax::Role::Atomic(source.interner_mut().intern_role("r"));
    let i = source.interner_mut().intern_individual("i");
    source.add_axiom(Axiom::ClassAssertion(
        Concept::exists(r, Concept::and([Concept::Named(a), Concept::Named(b)])),
        i,
    ));
    for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
        let compiled = Arc::new(CompiledOntology::compile(source.clone()).unwrap());
        let (&private, _) = compiled
            .definitions
            .iter()
            .find(|(_, d)| matches!(d, sroiq_normalize::Definition::And(_)))
            .unwrap();
        let label = compiled
            .clausifier_state
            .interner
            .resolve_concept(private)
            .unwrap()
            .to_owned();
        let mut session = ReasonerSession::from_compiled(compiled)
            .with_forall_mode(mode)
            .with_finite_models(false)
            .with_countermodel_reuse(false)
            .with_positive_implications(false);
        let original = session.clone();
        let user = session.intern_concepts(&[&label])[0];
        assert_ne!(private, user);
        assert_eq!(
            session
                .compiled()
                .source_ontology
                .interner()
                .get_concept(&label),
            Some(user)
        );
        assert!(
            session
                .compiled()
                .source_ontology
                .interner()
                .is_public_concept(user)
        );
        assert!(
            session
                .compiled()
                .clausifier_state
                .interner
                .is_private_concept(private)
        );
        let fact = Axiom::ClassAssertion(Concept::not(Concept::Named(user)), i);
        session
            .apply_abox_delta(&AboxDelta {
                adds: vec![fact.clone()],
                removes: vec![],
            })
            .unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        assert!(
            session
                .is_instance_of(i, &Concept::not(Concept::Named(user)))
                .unwrap()
        );
        assert!(!session.is_instance_of(i, &Concept::Named(user)).unwrap());
        assert!(session.classify().unwrap().concepts.contains(&user));
        session
            .apply_abox_delta(&AboxDelta {
                adds: vec![],
                removes: vec![fact],
            })
            .unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        assert!(!session.is_instance_of(i, &Concept::Named(user)).unwrap());
        assert!(
            !original
                .compiled()
                .source_ontology
                .interner()
                .is_public_concept(user)
        );
    }
}

#[test]
fn named_probe_looking_iri_and_anonymous_source_identity_are_distinct_in_realization() {
    let mut source = Ontology::new();
    let [a, b, c] = ["A", "B", "C"].map(|name| source.interner_mut().intern_concept(name));
    let named = source
        .interner_mut()
        .intern_individual("__sroiq:individual:0");
    let anonymous = source
        .interner_mut()
        .intern_anonymous_individual_with_label("__sroiq:individual:0");
    let r = sroiq_syntax::Role::Atomic(source.interner_mut().intern_role("r"));
    assert_ne!(named, anonymous);
    source.add_axiom(Axiom::ClassAssertion(Concept::Named(a), named));
    source.add_axiom(Axiom::ClassAssertion(Concept::Named(b), anonymous));
    source.add_axiom(Axiom::ObjectPropertyAssertion(r, named, anonymous));
    source.add_axiom(Axiom::SubClassOf(
        Concept::exists(r, Concept::Named(b)),
        Concept::Named(c),
    ));
    let expected = std::collections::BTreeSet::from([(a, named), (c, named)]);
    assert_eq!(
        sroiq_tableau::el::realize(&source).unwrap().assertions,
        expected
    );
    for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
        let session = ReasonerSession::from_ontology(source.clone())
            .unwrap()
            .with_forall_mode(mode);
        assert_eq!(
            session.realize_with_threads(2).unwrap().assertions,
            expected
        );
        assert!(session.is_instance_of(named, &Concept::Named(c)).unwrap());
    }
}

#[test]
fn anonymous_probe_looking_source_fact_cannot_be_dropped_before_inconsistency_check() {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    let named = source.interner_mut().intern_individual("i");
    let anonymous = source
        .interner_mut()
        .intern_anonymous_individual_with_label("__sroiq:individual:1");
    source.add_axiom(Axiom::ClassAssertion(Concept::Named(a), named));
    source.add_axiom(Axiom::ClassAssertion(Concept::Bottom, anonymous));
    assert!(
        sroiq_tableau::el::realize(&source)
            .unwrap()
            .assertions
            .is_empty()
    );
    let session = ReasonerSession::from_ontology(source).unwrap();
    assert_eq!(
        session.check_consistency(),
        sroiq_tableau::Consistency::Inconsistent
    );
    assert!(session.realize().unwrap().assertions.is_empty());
}
