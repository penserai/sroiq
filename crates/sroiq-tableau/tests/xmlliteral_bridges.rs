use sroiq_syntax::datatype::{DataRange, Datatype, Literal};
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

fn xml_values(axis: usize) -> DataRange {
    DataRange::OneOf(
        (0..3)
            .map(|value| {
                Literal::typed(
                    format!("<reading axis=\"{axis}\" value=\"{value}\"/>"),
                    Datatype::XmlLiteral,
                )
            })
            .collect(),
    )
}

fn workload(axes: usize) -> Workload {
    let mut source = Ontology::new();
    let request = source
        .interner_mut()
        .intern_concept("urn:xmlliteral:Request");
    let mut ready = Vec::with_capacity(axes);
    let mut options_a = Vec::with_capacity(axes);
    let mut first_bridge_support = BTreeSet::new();
    for axis in 0..axes {
        let property = source
            .interner_mut()
            .intern_data_property(&format!("urn:xmlliteral:sensor{axis}"));
        let ready_axis = source
            .interner_mut()
            .intern_concept(&format!("urn:xmlliteral:Ready{axis}"));
        let option_a = source
            .interner_mut()
            .intern_concept(&format!("urn:xmlliteral:OptionA{axis}"));
        let option_b = source
            .interner_mut()
            .intern_concept(&format!("urn:xmlliteral:OptionB{axis}"));
        source.add_axiom(Axiom::DisjointClasses(vec![
            Concept::Named(option_a),
            Concept::Named(option_b),
        ]));
        source.add_axiom(Axiom::SubClassOf(
            Concept::Named(request),
            Concept::DataSomeValuesFrom(property, xml_values(axis)),
        ));
        let cardinality = source.add_axiom(Axiom::SubClassOf(
            Concept::Named(request),
            Concept::DataMinCardinality(2, property, xml_values(axis)),
        ));
        let consumer = source.add_axiom(Axiom::SubClassOf(
            Concept::DataSomeValuesFrom(property, DataRange::Datatype(Datatype::XmlLiteral)),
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
fn xmlliteral_oneof_closes_sixteen_axis_service_paths() {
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
fn xmlliteral_sixteen_axis_asserted_request_is_consistent() {
    let mut workload = workload(16);
    let request = workload
        .source
        .interner_mut()
        .intern_individual("urn:xmlliteral:request");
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

#[test]
fn value_equal_xml_spellings_do_not_supply_two_cardinality_values() {
    let mut source = Ontology::new();
    let request = source
        .interner_mut()
        .intern_concept("urn:xmlliteral:Request");
    let property = source
        .interner_mut()
        .intern_data_property("urn:xmlliteral:sensor");
    let individual = source
        .interner_mut()
        .intern_individual("urn:xmlliteral:request");
    source.add_axiom(Axiom::SubClassOf(
        Concept::Named(request),
        Concept::DataMinCardinality(
            2,
            property,
            DataRange::OneOf(vec![
                Literal::typed("<reading a=\"1\" b=\"2\"/>", Datatype::XmlLiteral),
                Literal::typed("<reading b=\"2\" a=\"1\"></reading>", Datatype::XmlLiteral),
            ]),
        ),
    ));
    source.add_axiom(Axiom::ClassAssertion(Concept::Named(request), individual));
    let report = ReasonerSession::from_ontology(source)
        .unwrap()
        .check_consistency_report();
    assert_eq!(report.verdict, Consistency::Inconsistent, "{report:#?}");
}
