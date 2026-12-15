use sroiq_tableau::{AlchReasoner, Consistency};

fn consistency(body: &str) -> Consistency {
    let source = format!(
        "Prefix(:=<urn:derived-string:>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\nOntology(\n{body}\n)"
    );
    let ontology = sroiq_io::ofn::parse(&source).unwrap();
    AlchReasoner::new(ontology).unwrap().check_consistency()
}

#[test]
fn parsed_derived_string_value_spaces_ignore_source_type_tags() {
    assert_eq!(
        consistency(
            r#"DataPropertyAssertion(:p :a "part-2"^^xsd:string)
DataPropertyRange(:p xsd:NCName)"#
        ),
        Consistency::Consistent
    );
    assert_eq!(
        consistency(
            r#"DataPropertyAssertion(:p :a ":part-2"^^xsd:string)
DataPropertyRange(:p xsd:NCName)"#
        ),
        Consistency::Inconsistent
    );
}

#[test]
fn parsed_builtin_languages_compose_with_facets_and_cardinality() {
    assert_eq!(
        consistency(
            r#"ClassAssertion(DataMinCardinality(2 :p DatatypeRestriction(xsd:token xsd:length "0"^^xsd:integer)) :a)"#
        ),
        Consistency::Inconsistent
    );
    assert_eq!(
        consistency(
            r#"ClassAssertion(DataMinCardinality(2 :p DatatypeRestriction(xsd:NCName xsd:pattern "a|:"^^xsd:string)) :a)"#
        ),
        Consistency::Inconsistent
    );
    assert_eq!(
        consistency(
            r#"ClassAssertion(DataMinCardinality(3 :p DataIntersectionOf(DataComplementOf(xsd:NCName) xsd:Name)) :a)"#
        ),
        Consistency::Consistent
    );
    assert_eq!(
        consistency(
            r#"ClassAssertion(DataSomeValuesFrom(:p DataIntersectionOf(xsd:NCName DataComplementOf(xsd:Name))) :a)"#
        ),
        Consistency::Inconsistent
    );
}
