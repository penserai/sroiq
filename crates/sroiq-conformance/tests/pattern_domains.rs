use sroiq_tableau::{AlchReasoner, Consistency};

fn consistency(body: &str) -> Consistency {
    let source = format!(
        "Prefix(:=<urn:pattern:>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\nOntology(\n{body}\n)"
    );
    let ontology = sroiq_io::ofn::parse(&source).unwrap();
    AlchReasoner::new(ontology).unwrap().check_consistency()
}

#[test]
fn parsed_pattern_languages_drive_exact_cardinality() {
    for datatype in ["string", "anyURI"] {
        let body = format!(
            "ClassAssertion(DataMinCardinality(3 :p DatatypeRestriction(xsd:{datatype} xsd:pattern \"a|b\"^^xsd:string)) :a)"
        );
        assert_eq!(
            consistency(&body),
            Consistency::Inconsistent,
            "the xsd:{datatype} language contains exactly two values"
        );
    }
}

#[test]
fn parsed_xsd_dialect_and_length_product_reach_the_tableau() {
    assert_eq!(
        consistency(
            r#"ClassAssertion(DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:pattern "[a-z-[aeiou]]+"^^xsd:string xsd:length "2"^^xsd:integer)) :a)"#
        ),
        Consistency::Consistent
    );
    assert_eq!(
        consistency(
            r#"ClassAssertion(DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:pattern "[a-z]+"^^xsd:string xsd:length "0"^^xsd:integer)) :a)"#
        ),
        Consistency::Inconsistent
    );
    assert_eq!(
        consistency(
            r#"DataPropertyAssertion(:p :a "2bad"^^xsd:string)
DataPropertyRange(:p DatatypeRestriction(xsd:string xsd:pattern "\\i\\c*"^^xsd:string))"#
        ),
        Consistency::Inconsistent
    );
}
