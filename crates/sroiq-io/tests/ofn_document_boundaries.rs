use sroiq_io::{ofn, parallel};

const PREFIX: &str = "Prefix(:=<urn:boundary:>)\n";

fn large_body() -> String {
    format!(
        "Annotation(:note \"{}\")\nClassAssertion(:A :a)\n",
        "x".repeat(6 * 1024 * 1024)
    )
}

#[test]
fn rejects_every_nontrivial_suffix_after_the_ontology() {
    for suffix in [
        ")",
        "Ontology()",
        "ClassAssertion(:B :b)",
        "garbage",
        "\"unterminated",
    ] {
        let text = format!("{PREFIX}Ontology(ClassAssertion(:A :a))\n{suffix}");
        assert!(ofn::parse(&text).is_err(), "suffix={suffix}");
        assert!(parallel::parse(&text).is_err(), "suffix={suffix}");
    }
}

#[test]
fn accepts_only_trivia_after_the_ontology() {
    let text = format!("{PREFIX}Ontology(ClassAssertion(:A :a))\n # ) Ontology( is a comment\n\t");
    assert_eq!(ofn::parse(&text).unwrap().len(), 1);
    assert_eq!(parallel::parse(&text).unwrap().len(), 1);
}

#[test]
fn large_parallel_documents_require_one_complete_wrapper() {
    let body = large_body();
    for ending in ["", ") Ontology()", ") )", ") ClassAssertion(:B :b)"] {
        let text = format!("{PREFIX}Ontology(\n{body}{ending}");
        assert!(parallel::parse(&text).is_err(), "ending={ending:?}");
    }
}

#[test]
fn axiom_text_inside_a_large_literal_is_not_a_chunk_boundary() {
    let payload = "ClassAssertion(:Fake :ghost)\n".repeat(220_000);
    let text =
        format!("{PREFIX}Ontology(\nAnnotation(:note \"{payload}\")\nClassAssertion(:Real :a)\n)");
    assert!(text.len() > 5 * 1024 * 1024);
    let serial = ofn::parse(&text).unwrap();
    let parallel = parallel::parse(&text).expect("literal contents must remain in the same axiom");
    assert_eq!(serial.len(), 1);
    assert_eq!(parallel.len(), 1);
    assert!(
        parallel
            .interner()
            .get_concept("urn:boundary:Fake")
            .is_none()
    );
    assert!(
        parallel
            .interner()
            .get_concept("urn:boundary:Real")
            .is_some()
    );
}

#[test]
fn large_empty_wrapper_keeps_its_closing_lookahead() {
    let padding = " ".repeat(6 * 1024 * 1024);
    assert!(
        parallel::parse(&format!("Ontology({padding})"))
            .unwrap()
            .is_empty()
    );
    assert!(parallel::parse(&format!("Ontology(\"bad\"{padding})")).is_err());
}

#[test]
fn worker_errors_use_document_coordinates() {
    // Multiple complete axioms force actual parallel dispatch. The last error
    // is on the same line as a chunk boundary, exercising column translation.
    for separator in [" ", "\n  "] {
        let body = format!("ClassAssertion(:A :a){separator}").repeat(260_000);
        let text = format!("{PREFIX}Ontology(\n{body}UnsupportedAxiom(:a))");
        assert!(text.len() > 5 * 1024 * 1024);
        let serial = ofn::parse(&text).unwrap_err();
        let parallel = parallel::parse(&text).unwrap_err();
        let expected = serial
            .iter()
            .find(|e| e.message.contains("unsupported axiom"))
            .unwrap();
        let actual = parallel
            .iter()
            .find(|e| e.message.contains("unsupported axiom"))
            .unwrap();
        assert_eq!((actual.line, actual.col), (expected.line, expected.col));
    }
}
