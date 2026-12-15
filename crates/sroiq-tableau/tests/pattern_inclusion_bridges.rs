//! End-to-end coverage for exact inclusion between distinct XSD pattern
//! restrictions, including products with length facets and built-in carriers.

use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
use sroiq_syntax::{Axiom, AxiomId, Concept, ConceptName, IndividualName, Ontology};
use sroiq_tableau::services::{ReasonerSession, SubsumptionResult};
use sroiq_tableau::{Consistency, EntailmentQuery, ForallMode};
use std::collections::BTreeSet;

struct Workload {
    source: Ontology,
    request: ConceptName,
    individual: IndividualName,
    ready: Vec<ConceptName>,
    options_a: Vec<ConceptName>,
    first_bridge_support: BTreeSet<AxiomId>,
}

fn restriction(base: Datatype, facets: Vec<(Facet, Literal)>) -> DataRange {
    DataRange::Restriction { base, facets }
}

fn range_pair(axis: usize) -> (DataRange, DataRange) {
    match axis % 4 {
        0 => (
            restriction(
                Datatype::String,
                vec![(
                    Facet::Pattern,
                    Literal::string_literal(format!("cal{axis}[0-9]{{3}}")),
                )],
            ),
            restriction(
                Datatype::String,
                vec![(Facet::Pattern, Literal::string_literal(r"\i\c*"))],
            ),
        ),
        1 => (
            restriction(
                Datatype::String,
                vec![
                    (Facet::Pattern, Literal::string_literal("a*")),
                    (Facet::Length, Literal::int_literal("3")),
                ],
            ),
            restriction(
                Datatype::String,
                vec![(Facet::Pattern, Literal::string_literal("a{3}"))],
            ),
        ),
        2 => (
            restriction(
                Datatype::String,
                vec![(Facet::Pattern, Literal::string_literal("[a-z][a-z0-9]*"))],
            ),
            DataRange::Datatype(Datatype::NcName),
        ),
        _ => (
            restriction(
                Datatype::AnyUri,
                vec![(
                    Facet::Pattern,
                    Literal::string_literal(format!("urn:p{axis}:[0-9]{{3}}")),
                )],
            ),
            restriction(
                Datatype::AnyUri,
                vec![(Facet::Pattern, Literal::string_literal("urn:[a-z0-9:]+"))],
            ),
        ),
    }
}

fn workload(axes: usize) -> Workload {
    let mut source = Ontology::new();
    let request = source
        .interner_mut()
        .intern_concept("urn:pattern-inclusion:Request");
    let individual = source
        .interner_mut()
        .intern_individual("urn:pattern-inclusion:request");
    source.add_axiom(Axiom::ClassAssertion(Concept::Named(request), individual));

    let mut ready = Vec::with_capacity(axes);
    let mut options_a = Vec::with_capacity(axes);
    let mut first_bridge_support = BTreeSet::new();
    for axis in 0..axes {
        let property = source
            .interner_mut()
            .intern_data_property(&format!("urn:pattern-inclusion:payload{axis}"));
        let ready_axis = source
            .interner_mut()
            .intern_concept(&format!("urn:pattern-inclusion:Ready{axis}"));
        let option_a = source
            .interner_mut()
            .intern_concept(&format!("urn:pattern-inclusion:OptionA{axis}"));
        let option_b = source
            .interner_mut()
            .intern_concept(&format!("urn:pattern-inclusion:OptionB{axis}"));
        let (producer_range, consumer_range) = range_pair(axis);
        source.add_axiom(Axiom::DisjointClasses(vec![
            Concept::Named(option_a),
            Concept::Named(option_b),
        ]));
        let producer = source.add_axiom(Axiom::SubClassOf(
            Concept::Named(request),
            Concept::DataSomeValuesFrom(property, producer_range),
        ));
        let consumer = source.add_axiom(Axiom::SubClassOf(
            Concept::DataSomeValuesFrom(property, consumer_range),
            Concept::Named(ready_axis),
        ));
        source.add_axiom(Axiom::SubClassOf(
            Concept::Named(request),
            Concept::Or(vec![Concept::Named(option_a), Concept::Named(option_b)]),
        ));
        if axis == 0 {
            first_bridge_support.extend([producer, consumer]);
        }
        ready.push(ready_axis);
        options_a.push(option_a);
    }
    Workload {
        source,
        request,
        individual,
        ready,
        options_a,
        first_bridge_support,
    }
}

#[test]
fn distinct_patterns_close_sixteen_axis_service_paths() {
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
            assert!(
                direct.contains(&(workload.request, ready)),
                "{mode:?}: missing Request <= Ready"
            );
            assert_eq!(
                session
                    .is_named_subsumed_by(workload.request, option_a)
                    .unwrap(),
                SubsumptionResult::NotSubsumed,
                "{mode:?}"
            );
            assert!(
                session
                    .is_instance_of(workload.individual, &Concept::Named(ready))
                    .unwrap(),
                "{mode:?}: asserted request must inherit Ready"
            );
        }

        let live = session.current_ontology();
        let explanation = session
            .explain_named_subsumption(workload.request, workload.ready[0])
            .unwrap()
            .unwrap();
        assert!(
            explanation
                .source_axiom_ids(&live)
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
fn nearby_noninclusion_remains_a_validated_countermodel() {
    let mut source = Ontology::new();
    let request = source
        .interner_mut()
        .intern_concept("urn:pattern-inclusion:near-miss:Request");
    let ready = source
        .interner_mut()
        .intern_concept("urn:pattern-inclusion:near-miss:Ready");
    let property = source
        .interner_mut()
        .intern_data_property("urn:pattern-inclusion:near-miss:payload");
    source.add_axiom(Axiom::SubClassOf(
        Concept::Named(request),
        Concept::DataSomeValuesFrom(
            property,
            restriction(
                Datatype::String,
                vec![(Facet::Pattern, Literal::string_literal("cal[0-9]{2}"))],
            ),
        ),
    ));
    source.add_axiom(Axiom::SubClassOf(
        Concept::DataSomeValuesFrom(
            property,
            restriction(
                Datatype::String,
                vec![(Facet::Pattern, Literal::string_literal("cal[0-9]{3}"))],
            ),
        ),
        Concept::Named(ready),
    ));
    let session = ReasonerSession::from_ontology(source)
        .unwrap()
        .with_finite_models(true)
        .with_countermodel_reuse(true)
        .with_conditioned_models(true);
    assert_eq!(
        session.is_named_subsumed_by(request, ready).unwrap(),
        SubsumptionResult::NotSubsumed
    );
}
