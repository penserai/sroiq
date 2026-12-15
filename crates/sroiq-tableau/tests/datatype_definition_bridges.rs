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
    definition_support: BTreeSet<sroiq_syntax::AxiomId>,
    first_bridge_support: BTreeSet<sroiq_syntax::AxiomId>,
}

fn workload(axes: usize) -> Workload {
    let mut source = Ontology::new();
    let request = source
        .interner_mut()
        .intern_concept("urn:definitions:Request");
    let narrow = Datatype::Custom("urn:definitions:Narrow".into());
    let alias = Datatype::Custom("urn:definitions:Alias".into());
    let wide = Datatype::Custom("urn:definitions:Wide".into());
    let narrow_id = source.add_axiom(Axiom::DatatypeDefinition(
        narrow.clone(),
        DataRange::Restriction {
            base: Datatype::Integer,
            facets: vec![
                (Facet::MinInclusive, Literal::int_literal("1")),
                (Facet::MaxInclusive, Literal::int_literal("2")),
            ],
        },
    ));
    let alias_id = source.add_axiom(Axiom::DatatypeDefinition(
        alias.clone(),
        DataRange::Datatype(narrow),
    ));
    let wide_id = source.add_axiom(Axiom::DatatypeDefinition(
        wide.clone(),
        DataRange::Restriction {
            base: Datatype::Integer,
            facets: vec![
                (Facet::MinInclusive, Literal::int_literal("0")),
                (Facet::MaxInclusive, Literal::int_literal("3")),
            ],
        },
    ));
    let definition_support = BTreeSet::from([narrow_id, alias_id, wide_id]);
    let capacity = source
        .interner_mut()
        .intern_data_property("urn:definitions:capacity");
    source.add_axiom(Axiom::SubClassOf(
        Concept::Named(request),
        Concept::DataMinCardinality(2, capacity, DataRange::Datatype(alias.clone())),
    ));
    let mut ready = Vec::with_capacity(axes);
    let mut options_a = Vec::with_capacity(axes);
    let mut first_bridge_support = definition_support.clone();
    for axis in 0..axes {
        let property = source
            .interner_mut()
            .intern_data_property(&format!("urn:definitions:sensor{axis}"));
        let ready_axis = source
            .interner_mut()
            .intern_concept(&format!("urn:definitions:Ready{axis}"));
        let option_a = source
            .interner_mut()
            .intern_concept(&format!("urn:definitions:OptionA{axis}"));
        let option_b = source
            .interner_mut()
            .intern_concept(&format!("urn:definitions:OptionB{axis}"));
        source.add_axiom(Axiom::DisjointClasses(vec![
            Concept::Named(option_a),
            Concept::Named(option_b),
        ]));
        let producer = source.add_axiom(Axiom::SubClassOf(
            Concept::Named(request),
            Concept::DataSomeValuesFrom(property, DataRange::Datatype(alias.clone())),
        ));
        let consumer = source.add_axiom(Axiom::SubClassOf(
            Concept::DataSomeValuesFrom(property, DataRange::Datatype(wide.clone())),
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
        ready,
        options_a,
        definition_support,
        first_bridge_support,
    }
}

#[test]
fn transitive_datatype_definitions_close_sixteen_axis_service_paths() {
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
        let live = session.current_ontology();
        let support = explanation.source_axiom_ids(&live);
        assert!(
            support.is_superset(&workload.first_bridge_support),
            "{mode:?}: explanation {support:?}, expected {:?}",
            workload.first_bridge_support
        );
        assert!(
            support.is_superset(&workload.definition_support),
            "{mode:?}: explanation {support:?}, definitions {:?}",
            workload.definition_support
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
