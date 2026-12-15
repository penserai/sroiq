use sroiq_syntax::Concept;
use sroiq_tableau::finite_model::{CandidateLimits, ModelQuery, QueryLimits};
use sroiq_tableau::services::{ReasonerSession, SubsumptionResult};
use sroiq_tableau::{Consistency, ForallMode};

#[test]
fn parsed_nominals_inverse_self_and_qualified_counts_have_source_bound_witnesses() {
    for reverse in [false, true] {
        let mut axioms = [
            "EquivalentClasses(:A ObjectUnionOf(:B :C))",
            "ClassAssertion(:A :a)",
            "ClassAssertion(:B :b)",
            "ObjectPropertyAssertion(:r :a :b)",
            "DifferentIndividuals(:a :b)",
            "InverseObjectProperties(:r :ri)",
        ];
        if reverse {
            axioms.reverse();
        }
        let text = format!(
            "Prefix(:=<urn:query-parser:>) Ontology({})",
            axioms.join("\n")
        );
        let o = sroiq_io::ofn::parse(&text).unwrap();
        for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
            let baseline = ReasonerSession::from_ontology(o.clone())
                .unwrap()
                .with_countermodel_reuse(false)
                .with_forall_mode(mode);
            let session = ReasonerSession::from_ontology(o.clone())
                .unwrap()
                .with_forall_mode(mode);
            session
                .prepare_countermodel(&CandidateLimits::default(), None)
                .unwrap();
            let names = session.compiled().source_ontology.interner();
            let a = names.get_individual("urn:query-parser:a").unwrap();
            let b = names.get_individual("urn:query-parser:b").unwrap();
            assert_eq!(session.check_consistency(), Consistency::Consistent);
            let c = Concept::Named(names.get_concept("urn:query-parser:C").unwrap());
            // Whether C happens to be true in the retained model or not,
            // its membership is unentailed and the ordinary path must agree.
            assert!(!session.is_instance_of(a, &c).unwrap());
            assert_eq!(
                session.is_subsumed_by(&Concept::Top, &c).unwrap(),
                SubsumptionResult::NotSubsumed
            );
            for expression in [
                "ObjectOneOf(:a :b)",
                "ObjectComplementOf(ObjectOneOf(:b))",
                "ObjectSomeValuesFrom(:r ObjectOneOf(:b))",
                "ObjectSomeValuesFrom(ObjectInverseOf(:ri) :B)",
                "ObjectAllValuesFrom(:r :B)",
                "ObjectHasSelf(:r)",
                "ObjectMinCardinality(0 :r :C)",
                "ObjectMaxCardinality(1 :r :B)",
                "ObjectExactCardinality(1 :r ObjectOneOf(:b))",
            ] {
                // Re-intern this surface expression against the actual source
                // using an emitted source-plus-query document, preserving IDs.
                let combined = sroiq_io::ofn::parse(&format!(
                    "Prefix(:=<urn:query-parser:>) Ontology({}\nClassAssertion({expression} :a))",
                    axioms.join("\n")
                ))
                .unwrap();
                let sroiq_syntax::Axiom::ClassAssertion(concept, _) =
                    combined.axioms_slice().last().unwrap()
                else {
                    panic!("missing query");
                };
                assert_eq!(
                    session.is_instance_of(a, concept).unwrap(),
                    baseline.is_instance_of(a, concept).unwrap(),
                    "{expression}"
                );
                if let Some(w) = session
                    .countermodel_witness(
                        ModelQuery::NotInstance(a, concept),
                        &QueryLimits::default(),
                        None,
                    )
                    .unwrap()
                {
                    assert!(std::sync::Arc::ptr_eq(
                        w.model().source(),
                        &session.compiled().source_ontology
                    ));
                }
            }
            assert!(!session.is_instance_of(a, &Concept::Nominal(b)).unwrap());
            let h = session.classify_with_threads(2).unwrap();
            let old = baseline.classify_with_threads(2).unwrap();
            assert_eq!(h.direct_subsumptions, old.direct_subsumptions);
            assert_eq!(h.equivalence_classes, old.equivalence_classes);
            assert_eq!(h.unsatisfiable, old.unsatisfiable);
            assert_eq!(
                session.realize_with_threads(2).unwrap().assertions,
                baseline.realize_with_threads(2).unwrap().assertions
            );
        }
    }
}
