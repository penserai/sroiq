use sroiq_io::{emit, ofn, parallel};
use sroiq_syntax::{
    Axiom, Ontology,
    datatype::{Datatype, Literal},
};

fn document(value: &str) -> String {
    format!("Prefix(:=<urn:literal:>)\nOntology(DataPropertyAssertion(:p :a {value}))")
}

fn literal(ontology: &Ontology) -> &Literal {
    match ontology.axioms().next().unwrap().1 {
        Axiom::DataPropertyAssertion(_, _, value) => value,
        other => panic!("unexpected axiom: {other:?}"),
    }
}

#[test]
fn escapes_decode_into_the_literal_value() {
    for (source, expected) in [
        (r#""a\"b\\c""#, "a\"b\\c"),
        ("\"雪\nline\"", "雪\nline"),
        (r#""\\\"""#, "\\\""),
    ] {
        let parsed = ofn::parse(&document(source)).unwrap();
        assert_eq!(literal(&parsed).lexical, expected);
        assert_eq!(literal(&parsed).datatype, Datatype::String);
    }
}

#[test]
fn language_tags_survive_fast_and_escaped_paths() {
    for source in [r#""hello"@EN-us"#, r#""he\"llo"@EN-us"#] {
        let parsed = ofn::parse(&document(source)).unwrap();
        assert_eq!(literal(&parsed).lang.as_deref(), Some("en-us"));
        assert_eq!(
            literal(&parsed).datatype.iri(),
            "http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"
        );
    }
    for tag in ["i-klingon", "x-private", "zh-Hant-TW"] {
        assert!(
            ofn::parse(&document(&format!("\"hello\"@{tag}"))).is_ok(),
            "{tag}"
        );
    }
}

#[test]
fn invalid_escapes_and_language_suffixes_fail() {
    for source in [
        r#""bad\n""#,
        r#""bad\u0041""#,
        r#""bad\q""#,
        "\"bad\\\nline\"",
        r#""hello"@"#,
        r#""hello"@123"#,
        r#""hello"@en--US"#,
        r#""hello"@en_US"#,
        r#""hello"@en^^<http://www.w3.org/2001/XMLSchema#string>"#,
    ] {
        assert!(ofn::parse(&document(source)).is_err(), "{source}");
    }
}

#[test]
fn repeated_emit_parse_preserves_text_and_language() {
    for source in [r#""a\"b\\c""#, r#""a\"b\\c"@fr"#] {
        let original = ofn::parse(&document(source)).unwrap();
        let mut output = emit::emit(&original);
        for _ in 0..4 {
            let parsed = ofn::parse(&output).unwrap();
            assert_eq!(literal(&parsed), literal(&original));
            let next = emit::emit(&parsed);
            assert_eq!(next, output);
            output = next;
        }
    }
}

#[test]
fn parallel_workers_preserve_literal_identity() {
    let padding = "Annotation(:note \"padding\")\n".repeat(210_000);
    let text = format!(
        "Prefix(:=<urn:literal:>) Ontology({padding}DataPropertyAssertion(:p :a \"a\\\"b\\\\c\"@FR))"
    );
    assert!(text.len() > 5 * 1024 * 1024);
    let serial = ofn::parse(&text).unwrap();
    let parallel = parallel::parse(&text).unwrap();
    assert_eq!(literal(&parallel).lexical, "a\"b\\c");
    assert_eq!(literal(&parallel).lang.as_deref(), Some("fr"));
    assert_eq!(literal(&serial), literal(&parallel));
}

#[test]
fn tagged_values_agree_with_the_rdf_reader() {
    let ofn = ofn::parse(&document(r#""he\"llo\\"@EN"#)).unwrap();
    let rdf = sroiq_io::rdf::parse_turtle(
        br#"@prefix : <urn:literal:> .
@prefix owl: <http://www.w3.org/2002/07/owl#> .
:p a owl:DatatypeProperty . :a :p "he\"llo\\"@EN ."#,
    )
    .unwrap();
    let value = rdf
        .axioms()
        .find_map(|(_, axiom)| match axiom {
            Axiom::DataPropertyAssertion(_, _, value) => Some(value),
            _ => None,
        })
        .unwrap();
    assert_eq!(literal(&ofn), value);
}

#[test]
fn skipped_annotations_and_large_scans_validate_string_escapes() {
    for padding in [
        String::new(),
        "Annotation(:note \"padding\")\n".repeat(210_000),
    ] {
        let text =
            format!(r#"Prefix(:=<urn:literal:>) Ontology({padding}Annotation(:note "bad\q"))"#);
        assert!(ofn::parse(&text).is_err());
        assert!(parallel::parse(&text).is_err());
    }
}

proptest::proptest! {
    #[test]
    fn arbitrary_literal_text_round_trips(chars in proptest::collection::vec(proptest::char::any(), 0..80)) {
        let text: String = chars.into_iter().collect();
        let mut ontology = Ontology::new();
        let p = ontology.interner_mut().intern_data_property("urn:literal:p");
        let a = ontology.interner_mut().intern_individual("urn:literal:a");
        ontology.add_axiom(Axiom::DataPropertyAssertion(p, a, Literal::string_literal(text.clone())));
        let emitted = emit::emit(&ontology);
        let parsed = ofn::parse(&emitted).unwrap();
        proptest::prop_assert_eq!(&literal(&parsed).lexical, &text);
        proptest::prop_assert_eq!(emit::emit(&parsed), emitted);
    }
}
