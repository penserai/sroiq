//! Conformance, permutation-invariance, multi-thread determinism, OWL/XML
//! round-trip, and uncertainty-retention tests for independently authored
//! OWL 2 DL domain ontologies (`sroiq/corpus/independent-owl2/*`).

use sroiq_conformance::canonical::CanonicalFacts;
use sroiq_conformance::{
    canonical_facts_from_ontology, canonical_facts_from_ontology_with_threads, expected_path,
    ofn_path,
};
use sroiq_syntax::Ontology;
use sroiq_syntax::datatype::{DataRange, Datatype, Literal};
use sroiq_syntax::{Axiom, Concept};
use sroiq_tableau::{
    Consistency, IncompletenessReason, ProcessAdmission, ProcessAdmissionPolicy, ReasonerError,
    ReasonerSession, ResourceLimitKind,
};
use std::time::Duration;

const INDEPENDENT_FIXTURES: [&str; 6] = [
    "independent-owl2/clinical-triage-sroiq",
    "independent-owl2/grid-topology-nominals",
    "independent-owl2/supply-custody-datatypes",
    "independent-owl2/inconsistent-key-disjoint-sroiq",
    "independent-owl2/metrology-noninteger-bridges",
    "independent-owl2/metrology-facets-and-tz-partial-order",
];

fn parse_fixture(entry: &str) -> Ontology {
    let text = std::fs::read_to_string(ofn_path(entry))
        .unwrap_or_else(|e| panic!("read OFN for {entry}: {e}"));
    sroiq_io::ofn::parse(&text).unwrap_or_else(|errs| panic!("parse OFN for {entry}: {errs:?}"))
}

#[test]
fn independent_owl2_fixtures_match_hermit_across_threads_permutations_and_xml_roundtrip() {
    for entry in INDEPENDENT_FIXTURES {
        let expected = CanonicalFacts::parse_file(&expected_path(entry))
            .unwrap_or_else(|e| panic!("parse expected.txt for {entry}: {e}"));
        let expected_render = expected.render();

        let ontology = parse_fixture(entry);
        let actual = canonical_facts_from_ontology(&ontology)
            .unwrap_or_else(|e| panic!("reasoning {entry}: {e:?}"));
        assert_eq!(
            actual.render(),
            expected_render,
            "sequential canonical facts diverged from HermiT expected.txt for {entry}"
        );

        for threads in [1usize, 2, 4] {
            let threaded = canonical_facts_from_ontology_with_threads(&ontology, threads)
                .unwrap_or_else(|e| panic!("threaded({threads}) reasoning {entry}: {e:?}"));
            assert_eq!(
                threaded.render(),
                expected_render,
                "threads={threads} diverged for {entry}"
            );
        }

        // Reversed axiom order with preserved interner must produce byte-identical facts.
        let mut reversed_axioms: Vec<Axiom> = ontology.axioms_slice().to_vec();
        reversed_axioms.reverse();
        let reversed = ontology.with_replaced_parts(ontology.interner().clone(), reversed_axioms);
        let reversed_facts = canonical_facts_from_ontology(&reversed)
            .unwrap_or_else(|e| panic!("reversed reasoning {entry}: {e:?}"));
        assert_eq!(
            reversed_facts.render(),
            expected_render,
            "reversed axiom order diverged for {entry}"
        );

        // OWL/XML round-trip must preserve exact canonical facts.
        let xml = sroiq_io::xml::emit_owlxml(&ontology);
        let reparsed = sroiq_io::xml::parse_owlxml(&xml)
            .unwrap_or_else(|e| panic!("reparse OWL/XML for {entry}: {e}"));
        let xml_facts = canonical_facts_from_ontology(&reparsed)
            .unwrap_or_else(|e| panic!("OWL/XML reasoning {entry}: {e:?}"));
        assert_eq!(
            xml_facts.render(),
            expected_render,
            "OWL/XML round-trip diverged for {entry}"
        );
    }
}

#[test]
fn unsupported_custom_datatype_and_admission_exhaustion_retain_uncertainty() {
    let mut unsupported = parse_fixture("independent-owl2/supply-custody-datatypes");
    let dp = unsupported
        .interner_mut()
        .intern_data_property("urn:independent-owl2:supply-custody:customCert");
    let pkg = unsupported
        .interner()
        .get_individual("urn:independent-owl2:supply-custody:pkg_frozen")
        .unwrap();
    unsupported.add_axiom(Axiom::DataPropertyAssertion(
        dp,
        pkg,
        Literal::typed("CERT-1", Datatype::String),
    ));
    unsupported.add_axiom(Axiom::ClassAssertion(
        Concept::DataAllValuesFrom(
            dp,
            DataRange::Datatype(Datatype::Custom("urn:vendor:unregisteredDatatype".into())),
        ),
        pkg,
    ));

    let session = ReasonerSession::from_ontology(unsupported.clone()).unwrap();
    let report = session.check_consistency_report();
    assert_eq!(report.verdict, Consistency::Unknown);
    assert!(!report.incompleteness_reasons.is_empty());
    assert!(matches!(
        canonical_facts_from_ontology(&unsupported),
        Err(ReasonerError::IncompleteReasoning)
    ));

    // Exhausted process admission on a supported consistent ontology must also
    // surface explicit `Unknown` / `IncompleteReasoning`, never a false verdict.
    let triage = parse_fixture("independent-owl2/clinical-triage-sroiq");
    let zero_mem =
        ProcessAdmission::new(ProcessAdmissionPolicy::new(2, 0).with_wait_timeout(Duration::ZERO));
    let gated = ReasonerSession::from_ontology(triage)
        .unwrap()
        .with_process_admission(zero_mem);
    let gated_report = gated.check_consistency_report();
    assert_eq!(gated_report.verdict, Consistency::Unknown);
    assert!(
        gated_report
            .incompleteness_reasons
            .contains(&IncompletenessReason::ResourceLimit(
                ResourceLimitKind::ProcessMemory
            ))
    );
    assert!(matches!(
        gated.classify(),
        Err(ReasonerError::IncompleteReasoning)
    ));
    assert!(matches!(
        gated.realize(),
        Err(ReasonerError::IncompleteReasoning)
    ));
}
