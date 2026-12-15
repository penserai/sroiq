use sroiq_tableau::{AlchReasoner, Consistency};

fn consistency(body: &str) -> Consistency {
    let source = format!(
        "Prefix(:=<urn:length:>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\nOntology(\n{body}\n)"
    );
    let ontology = sroiq_io::ofn::parse(&source).unwrap();
    AlchReasoner::new(ontology).unwrap().check_consistency()
}

#[test]
fn parsed_length_restrictions_drive_exact_cardinality() {
    for datatype in ["string", "anyURI", "hexBinary", "base64Binary"] {
        let singleton = format!(
            "ClassAssertion(DataMinCardinality(2 :p DatatypeRestriction(xsd:{datatype} xsd:length \"0\"^^xsd:integer)) :a)"
        );
        assert_eq!(
            consistency(&singleton),
            Consistency::Inconsistent,
            "length zero has exactly one xsd:{datatype} value"
        );

        let large = format!(
            "ClassAssertion(DataMinCardinality(12 :p DatatypeRestriction(xsd:{datatype} xsd:length \"3\"^^xsd:integer)) :a)"
        );
        assert_eq!(
            consistency(&large),
            Consistency::Consistent,
            "xsd:{datatype} length three supplies twelve distinct values"
        );
    }
}

#[test]
fn parsed_lengths_count_characters_and_decoded_octets() {
    assert_eq!(
        consistency(
            "DataPropertyAssertion(:p :a \"é\")\nDataPropertyRange(:p DatatypeRestriction(xsd:string xsd:length \"1\"^^xsd:integer))"
        ),
        Consistency::Consistent
    );
    assert_eq!(
        consistency(
            "DataPropertyAssertion(:p :a \"a b\"^^xsd:anyURI)\nDataPropertyRange(:p DatatypeRestriction(xsd:anyURI xsd:length \"3\"^^xsd:integer))"
        ),
        Consistency::Consistent
    );
    for (datatype, lexical) in [("hexBinary", "00FF"), ("base64Binary", "AP8=")] {
        let body = format!(
            "DataPropertyAssertion(:p :a \"{lexical}\"^^xsd:{datatype})\nDataPropertyRange(:p DatatypeRestriction(xsd:{datatype} xsd:length \"1\"^^xsd:integer))"
        );
        assert_eq!(
            consistency(&body),
            Consistency::Inconsistent,
            "xsd:{datatype} length counts the decoded two-octet value"
        );
    }
}
