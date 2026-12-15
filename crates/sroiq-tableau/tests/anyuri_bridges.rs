use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
use sroiq_syntax::{Axiom, Concept, ConceptName, Ontology};
use sroiq_tableau::services::{ReasonerSession, SubsumptionResult};
use sroiq_tableau::{Consistency, EntailmentQuery, ForallMode};
use std::collections::BTreeSet;

struct Workload {
    source: Ontology,
    request: ConceptName,
    ready: Vec<ConceptName>,
    options_a: Vec<ConceptName>,
    first_bridge_support: BTreeSet<sroiq_syntax::AxiomId>,
}

fn uri_window(exact: bool) -> DataRange {
    let mut facets = if exact {
        vec![(Facet::Length, Literal::int_literal("6"))]
    } else {
        vec![
            (Facet::MinLength, Literal::int_literal("4")),
            (Facet::MaxLength, Literal::int_literal("8")),
        ]
    };
    facets.push((Facet::Pattern, Literal::string_literal("urn:[0-9]{2}")));
    DataRange::Restriction {
        base: Datatype::AnyUri,
        facets,
    }
}

fn workload(axes: usize) -> Workload {
    let mut source = Ontology::new();
    let request = source.interner_mut().intern_concept("urn:anyuri:Request");
    let mut ready = Vec::with_capacity(axes);
    let mut options_a = Vec::with_capacity(axes);
    let mut first_bridge_support = BTreeSet::new();
    for axis in 0..axes {
        let property = source
            .interner_mut()
            .intern_data_property(&format!("urn:anyuri:sensor{axis}"));
        let ready_axis = source
            .interner_mut()
            .intern_concept(&format!("urn:anyuri:Ready{axis}"));
        let option_a = source
            .interner_mut()
            .intern_concept(&format!("urn:anyuri:OptionA{axis}"));
        let option_b = source
            .interner_mut()
            .intern_concept(&format!("urn:anyuri:OptionB{axis}"));
        source.add_axiom(Axiom::DisjointClasses(vec![
            Concept::Named(option_a),
            Concept::Named(option_b),
        ]));
        source.add_axiom(Axiom::SubClassOf(
            Concept::Named(request),
            Concept::DataSomeValuesFrom(property, uri_window(true)),
        ));
        let cardinality = source.add_axiom(Axiom::SubClassOf(
            Concept::Named(request),
            Concept::DataMinCardinality(2, property, uri_window(true)),
        ));
        let consumer = source.add_axiom(Axiom::SubClassOf(
            Concept::DataSomeValuesFrom(property, uri_window(false)),
            Concept::Named(ready_axis),
        ));
        source.add_axiom(Axiom::SubClassOf(
            Concept::Named(request),
            Concept::Or(vec![Concept::Named(option_a), Concept::Named(option_b)]),
        ));
        if axis == 0 {
            first_bridge_support.extend([cardinality, consumer]);
        }
        ready.push(ready_axis);
        options_a.push(option_a);
    }
    Workload {
        source,
        request,
        ready,
        options_a,
        first_bridge_support,
    }
}

#[test]
fn anyuri_facets_close_sixteen_axis_service_paths() {
    let workload = workload(16);
    for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
        let session = ReasonerSession::from_ontology(workload.source.clone())
            .unwrap()
            .with_finite_models(true)
            .with_countermodel_reuse(true)
            .with_conditioned_models(true)
            .with_forall_mode(mode);
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        let hierarchy = session.classify_with_threads(2).unwrap();
        let direct = hierarchy
            .direct_subsumptions
            .iter()
            .copied()
            .collect::<BTreeSet<_>>();
        for (&ready, &option_a) in workload.ready.iter().zip(&workload.options_a) {
            assert!(direct.contains(&(workload.request, ready)), "{mode:?}");
            assert_eq!(
                session
                    .is_named_subsumed_by(workload.request, option_a)
                    .unwrap(),
                SubsumptionResult::NotSubsumed,
                "{mode:?}"
            );
        }
        let explanation = session
            .explain_named_subsumption(workload.request, workload.ready[0])
            .unwrap()
            .unwrap();
        assert!(
            explanation
                .source_axiom_ids(&session.current_ontology())
                .is_superset(&workload.first_bridge_support),
            "{mode:?}"
        );
        assert_eq!(
            session
                .find_one_minimal_justification(&EntailmentQuery::NamedSubsumption {
                    sub: workload.request,
                    sup: workload.ready[0],
                })
                .unwrap()
                .unwrap(),
            workload.first_bridge_support,
            "{mode:?}"
        );
    }
}

#[test]
fn anyuri_sixteen_axis_asserted_request_is_consistent() {
    let mut workload = workload(16);
    let request = workload
        .source
        .interner_mut()
        .intern_individual("urn:anyuri:request");
    workload.source.add_axiom(Axiom::ClassAssertion(
        Concept::Named(workload.request),
        request,
    ));
    let session = ReasonerSession::from_ontology(workload.source)
        .unwrap()
        .with_finite_models(true)
        .with_countermodel_reuse(true)
        .with_conditioned_models(true);
    let report = session.check_consistency_report();
    assert_eq!(report.verdict, Consistency::Consistent, "{report:#?}");
}
