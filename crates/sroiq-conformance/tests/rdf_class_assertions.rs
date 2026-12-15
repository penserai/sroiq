//! Original W3C regression and RDF class-assertion identity controls.
use sroiq_conformance::corpus_path;
use sroiq_syntax::{Axiom, Concept};
use sroiq_tableau::{Consistency, ReasonerSession};

fn consistent_rdf(text: &str) -> Consistency {
    let ontology = sroiq_io::rdf::parse_turtle(text.as_bytes()).unwrap();
    ReasonerSession::from_ontology(ontology)
        .unwrap()
        .check_consistency()
}

const PREFIX: &str = "@prefix : <urn:test:> . @prefix owl: <http://www.w3.org/2002/07/owl#> . @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .";

#[test]
fn original_w3c_nothing_001_keeps_its_anonymous_bottom_assertion() {
    let bytes =
        std::fs::read(corpus_path("owl2-tests/w3c-webont-nothing-001/premise.rdf")).unwrap();
    let ontology = sroiq_io::rdf::parse_rdfxml(&bytes).unwrap();
    assert_eq!(ontology.len(), 1);
    assert!(matches!(
        ontology.axioms_slice(),
        [Axiom::ClassAssertion(Concept::Bottom, _)]
    ));
    assert_eq!(
        ReasonerSession::from_ontology(ontology)
            .unwrap()
            .check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn named_and_blank_individuals_keep_top_bottom_and_anonymous_class_types() {
    for individual in [":a", "_:a"] {
        assert_eq!(
            consistent_rdf(&format!("{PREFIX} {individual} a owl:Nothing .")),
            Consistency::Inconsistent
        );
        assert_eq!(
            consistent_rdf(&format!("{PREFIX} {individual} a owl:Thing .")),
            Consistency::Consistent
        );
        assert_eq!(
            consistent_rdf(&format!(
                "{PREFIX} :C a owl:Class . {individual} a :C, [ a owl:Class; owl:complementOf :C ] ."
            )),
            Consistency::Inconsistent
        );
    }
}

#[test]
fn blank_labels_share_within_a_document_but_distinct_labels_can_differ() {
    assert_eq!(
        consistent_rdf(&format!(
            "{PREFIX} :C a owl:Class . _:a a :C . _:a a [ owl:complementOf :C ] ."
        )),
        Consistency::Inconsistent
    );
    assert_eq!(
        consistent_rdf(&format!(
            "{PREFIX} :C a owl:Class . _:a a :C . _:b a [ owl:complementOf :C ] ."
        )),
        Consistency::Consistent
    );
}

#[test]
fn anonymous_class_membership_does_not_make_an_individual_named_for_keys() {
    for (individual, expected) in [
        ("_:other", Consistency::Consistent),
        (":other", Consistency::Inconsistent),
    ] {
        // The empty key identifies all named C individuals. The other C member
        // differs from :named through its complemented nominal membership.
        let text = format!(
            "{PREFIX} :C a owl:Class; owl:hasKey () . :named a :C . {individual} a :C, [ owl:complementOf [ owl:oneOf (:named) ] ] ."
        );
        assert_eq!(consistent_rdf(&text), expected, "{individual}");
    }
}

#[test]
fn schema_type_markers_are_not_individual_class_assertions() {
    let text = format!(
        "{PREFIX} :o a owl:Ontology . :C a owl:Class . :r a owl:ObjectProperty . :d a owl:DatatypeProperty . :ann a owl:AnnotationProperty . :i a owl:NamedIndividual . [] a owl:Class; owl:complementOf :C ."
    );
    let ontology = sroiq_io::rdf::parse_turtle(text.as_bytes()).unwrap();
    assert_eq!(ontology.len(), 0);
    assert_eq!(ontology.interner().individual_count(), 0);
}

#[test]
fn unresolved_anonymous_class_assertion_fails_instead_of_disappearing() {
    assert!(
        sroiq_io::rdf::parse_turtle(format!("{PREFIX} :a a [ :unhandled :C ] .").as_bytes())
            .is_err()
    );
}

#[test]
fn original_w3c_anonymous_class_inclusion_is_preserved() {
    let bytes = std::fs::read(corpus_path(
        "owl2-tests/w3c-webont-description-logic-002/premise.rdf",
    ))
    .unwrap();
    let ontology = sroiq_io::rdf::parse_rdfxml(&bytes).unwrap();
    assert_eq!(
        ReasonerSession::from_ontology(ontology)
            .unwrap()
            .check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn original_w3c_thing_003_maps_builtins_and_refutes_an_explicit_domain_witness() {
    let bytes = std::fs::read(corpus_path("known-gaps/w3c-webont-thing-003/premise.rdf")).unwrap();
    let mut ontology = sroiq_io::rdf::parse_rdfxml(&bytes).unwrap();
    assert_eq!(
        ontology.axioms_slice(),
        [Axiom::EquivalentClasses(vec![
            Concept::Top,
            Concept::Bottom
        ])]
    );
    // The parser's mapping is checked independently of the known unseeded
    // consistency bug below. This anonymous Top witness makes the nonempty
    // OWL domain explicit; it is not added to the original official input.
    let witness = ontology.interner_mut().intern_anonymous_individual();
    ontology.add_axiom(Axiom::ClassAssertion(Concept::Top, witness));
    assert_eq!(
        ReasonerSession::from_ontology(ontology)
            .unwrap()
            .check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn unseeded_w3c_thing_003_requires_a_nonempty_domain() {
    let bytes = std::fs::read(corpus_path("known-gaps/w3c-webont-thing-003/premise.rdf")).unwrap();
    let ontology = sroiq_io::rdf::parse_rdfxml(&bytes).unwrap();
    assert_eq!(
        ReasonerSession::from_ontology(ontology)
            .unwrap()
            .check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn anonymous_and_builtin_class_operands_are_preserved_on_both_sides() {
    for (axioms, expected) in [
        (
            "[ owl:intersectionOf (:C :D) ] rdfs:subClassOf owl:Nothing . :a a :C, :D .",
            Consistency::Inconsistent,
        ),
        (
            "[ owl:intersectionOf (:C :D) ] owl:equivalentClass :E . :a a :C, :D, [ owl:complementOf :E ] .",
            Consistency::Inconsistent,
        ),
        (
            "[ owl:unionOf (:C :D) ] owl:disjointWith :C . :a a :C .",
            Consistency::Inconsistent,
        ),
        (
            "owl:Thing rdfs:subClassOf :C . :a a [ owl:complementOf :C ] .",
            Consistency::Inconsistent,
        ),
        (
            "owl:Nothing rdfs:subClassOf :C . :a a [ owl:complementOf :C ] .",
            Consistency::Consistent,
        ),
        (
            "owl:Nothing owl:disjointWith :C . :a a :C .",
            Consistency::Consistent,
        ),
    ] {
        assert_eq!(
            consistent_rdf(&format!(
                "{PREFIX} :C a owl:Class . :D a owl:Class . {axioms}"
            )),
            expected,
            "{axioms}"
        );
    }
}

#[test]
fn self_complement_equivalence_retains_both_operands() {
    let ontology = sroiq_io::rdf::parse_turtle(
        format!("{PREFIX} [ owl:complementOf :C ] owl:equivalentClass :C .").as_bytes(),
    )
    .unwrap();
    assert!(matches!(
        ontology.axioms_slice(),
        [Axiom::EquivalentClasses(operands)]
            if matches!(operands.as_slice(), [Concept::Not(left), right] if left.as_ref() == right)
    ));
}

#[test]
fn self_complement_equivalence_refutes_an_explicit_domain_witness() {
    assert_eq!(
        consistent_rdf(&format!(
            "{PREFIX} [ owl:complementOf :C ] owl:equivalentClass :C . :a a owl:Thing ."
        )),
        Consistency::Inconsistent
    );
}

#[test]
fn unresolved_binary_class_operands_fail_instead_of_disappearing() {
    for axioms in [
        "[] rdfs:subClassOf :C .",
        ":C owl:equivalentClass [] .",
        "[] owl:disjointWith :C .",
    ] {
        assert!(
            sroiq_io::rdf::parse_turtle(format!("{PREFIX} {axioms}").as_bytes()).is_err(),
            "{axioms}"
        );
    }
}

#[test]
fn xml_literal_attribute_order_does_not_violate_functionality() {
    let rdf = r#"<rdf:RDF
        xmlns:rdf="http://www.w3.org/1999/02/22-rdf-syntax-ns#"
        xmlns:owl="http://www.w3.org/2002/07/owl#"
        xmlns:xhtml="http://www.w3.org/1999/xhtml"
        xmlns:t="urn:test:">
      <owl:DatatypeProperty rdf:about="urn:test:fp"/>
      <owl:FunctionalProperty rdf:about="urn:test:fp"/>
      <owl:Thing>
        <t:fp rdf:parseType="Literal"><xhtml:img src="vn.png" alt="Venn"/></t:fp>
        <t:fp rdf:parseType="Literal"><xhtml:img alt="Venn" src="vn.png"></xhtml:img></t:fp>
      </owl:Thing>
    </rdf:RDF>"#;
    let ontology = sroiq_io::rdf::parse_rdfxml(rdf.as_bytes()).unwrap();

    assert_eq!(
        ReasonerSession::from_ontology(ontology)
            .unwrap()
            .check_consistency(),
        Consistency::Consistent
    );
}
