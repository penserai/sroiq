use sroiq_io::{ofn, parallel};

const PREFIX: &str = "Prefix(:=<urn:shape:>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n";

fn document(axiom: &str) -> String {
    format!("{PREFIX}Ontology(\n{axiom}\n)")
}

// Minima are from the normative OWL 2 functional-style grammar, section 13.2.
fn variadic_cases() -> Vec<(&'static str, &'static str, &'static str, usize)> {
    vec![
        ("EquivalentClasses", "EquivalentClasses(", ":A", 2),
        ("DisjointClasses", "DisjointClasses(", ":A", 2),
        ("DisjointUnion", "DisjointUnion(:Head ", ":A", 2),
        (
            "EquivalentObjectProperties",
            "EquivalentObjectProperties(",
            ":r",
            2,
        ),
        (
            "DisjointObjectProperties",
            "DisjointObjectProperties(",
            ":r",
            2,
        ),
        (
            "EquivalentDataProperties",
            "EquivalentDataProperties(",
            ":p",
            2,
        ),
        ("DisjointDataProperties", "DisjointDataProperties(", ":p", 2),
        ("SameIndividual", "SameIndividual(", ":a", 2),
        ("DifferentIndividuals", "DifferentIndividuals(", ":a", 2),
        (
            "ObjectIntersectionOf",
            "ClassAssertion(ObjectIntersectionOf(",
            ":A",
            2,
        ),
        ("ObjectUnionOf", "ClassAssertion(ObjectUnionOf(", ":A", 2),
        ("ObjectOneOf", "ClassAssertion(ObjectOneOf(", ":a", 1),
        (
            "ObjectPropertyChain",
            "SubObjectPropertyOf(ObjectPropertyChain(",
            ":r",
            2,
        ),
        (
            "DataIntersectionOf",
            "DataPropertyRange(:p DataIntersectionOf(",
            "xsd:integer",
            2,
        ),
        (
            "DataUnionOf",
            "DataPropertyRange(:p DataUnionOf(",
            "xsd:integer",
            2,
        ),
        (
            "DataOneOf",
            "DataPropertyRange(:p DataOneOf(",
            "\"1\"^^xsd:integer",
            1,
        ),
        (
            "DatatypeRestriction",
            "DataPropertyRange(:p DatatypeRestriction(xsd:integer ",
            "xsd:minInclusive \"1\"^^xsd:integer",
            1,
        ),
    ]
}

fn variadic_axiom(name: &str, start: &str, item: &str, count: usize) -> String {
    let tail = if start.starts_with("ClassAssertion") {
        ") :a)"
    } else if name == "ObjectPropertyChain" {
        ") :s)"
    } else if start.starts_with("DataPropertyRange") {
        "))"
    } else {
        ")"
    };
    format!("{start}{}{tail}", vec![item; count].join(" "))
}

#[test]
fn variadic_minima_reject_missing_operands_and_accept_boundary_counts() {
    for (name, start, item, minimum) in variadic_cases() {
        for count in 0..=minimum + 1 {
            let axiom = variadic_axiom(name, start, item, count);
            let text = document(&axiom);
            let serial = ofn::parse(&text);
            assert_eq!(serial.is_ok(), count >= minimum, "{axiom}: {serial:?}");
            assert_eq!(parallel::parse(&text).is_ok(), count >= minimum, "{axiom}");
            if let Err(errors) = serial {
                assert!(
                    errors.iter().any(|e| e.message.contains(name)
                        && e.message.contains("at least")
                        && e.line > 0
                        && e.col > 0),
                    "{errors:?}"
                );
            }
        }
    }
}

#[test]
fn required_named_arguments_reject_compound_expressions() {
    for axiom in [
        "DisjointUnion(ObjectUnionOf(:A :B) :C :D)",
        "SubObjectPropertyOf(ObjectInverseOf(ObjectInverseOf(:r)) :s)",
    ] {
        assert!(ofn::parse(&document(axiom)).is_err(), "{axiom}");
    }
}

#[test]
fn valid_optional_and_singleton_forms_remain_accepted() {
    for axiom in [
        "HasKey(:A () ())",
        "HasKey(:A (:r) ())",
        "HasKey(:A () (:p))",
        "ClassAssertion(ObjectOneOf(:a) :a)",
        "DataPropertyRange(:p DataOneOf(\"1\"^^xsd:integer))",
        "ClassAssertion(ObjectMinCardinality(0 :r) :a)",
        "ClassAssertion(DataMaxCardinality(0 :p) :a)",
        "SubObjectPropertyOf(ObjectInverseOf(:r) :s)",
        "DisjointUnion(<urn:shape:Head> :A :B)",
        "EquivalentClasses(Annotation(:note \"ok\") :A :B)",
    ] {
        assert!(ofn::parse(&document(axiom)).is_ok(), "{axiom}");
    }
}

#[test]
fn arity_recovery_reports_later_axioms_too() {
    let text = document("EquivalentClasses(:A)\nDisjointClasses(:B)\nClassAssertion(:C :c)");
    let errors = ofn::parse(&text)
        .map(|_| ())
        .expect_err("malformed constructor must fail");
    for (name, line) in [("EquivalentClasses", 4), ("DisjointClasses", 5)] {
        assert!(
            errors
                .iter()
                .any(|e| e.line == line && e.message.contains(name)),
            "{errors:?}"
        );
    }
}

#[test]
fn parallel_workers_enforce_arities_with_document_locations() {
    let padding = "ClassAssertion(:A :a)\n".repeat(260_000);
    let text = document(&format!("{padding}EquivalentClasses(:A)"));
    assert!(text.len() > 5 * 1024 * 1024);
    let serial = ofn::parse(&text)
        .map(|_| ())
        .expect_err("malformed constructor must fail");
    let parallel = parallel::parse(&text)
        .map(|_| ())
        .expect_err("malformed constructor must fail");
    assert_eq!(serial, parallel);
}

#[test]
fn deeply_nested_inverse_is_rejected_without_recursive_role_parsing() {
    let axiom = format!(
        "SubObjectPropertyOf({}:r{} :s)",
        "ObjectInverseOf(".repeat(20_000),
        ")".repeat(20_000)
    );
    assert!(ofn::parse(&document(&axiom)).is_err());
}

#[test]
fn inverse_top_property_keeps_its_semantics() {
    use sroiq_syntax::{Axiom, Role, SubRoleExpression};
    let parsed = ofn::parse(&document("SubObjectPropertyOf(ObjectInverseOf(<http://www.w3.org/2002/07/owl#topObjectProperty>) :r)")).unwrap();
    assert!(matches!(
        parsed.axioms().next().unwrap().1,
        Axiom::SubObjectPropertyOf(SubRoleExpression::Role(Role::Top), _)
    ));
}

#[test]
fn emitter_uses_legal_forms_for_degenerate_internal_expressions() {
    use sroiq_io::emit;
    use sroiq_syntax::{
        Axiom, Concept, Ontology,
        datatype::{DataRange, Datatype},
    };
    let mut ontology = Ontology::new();
    let a = ontology.interner_mut().intern_individual("urn:shape:a");
    let p = ontology.interner_mut().intern_data_property("urn:shape:p");
    for c in [
        Concept::And(vec![]),
        Concept::Or(vec![]),
        Concept::And(vec![Concept::Top]),
        Concept::Or(vec![Concept::Nominal(a)]),
    ] {
        ontology.add_axiom(Axiom::ClassAssertion(c, a));
    }
    for dr in [
        DataRange::Intersection(vec![]),
        DataRange::Union(vec![]),
        DataRange::OneOf(vec![]),
        DataRange::Intersection(vec![DataRange::Datatype(Datatype::Integer)]),
        DataRange::Union(vec![DataRange::Datatype(Datatype::String)]),
        DataRange::Restriction {
            base: Datatype::Integer,
            facets: vec![],
        },
    ] {
        ontology.add_axiom(Axiom::DataPropertyRange(p, dr));
    }
    let output = emit::emit(&ontology);
    let parsed = ofn::parse(&output).expect("emitter must produce legal constructor arities");
    assert_eq!(parsed.len(), ontology.len());
    let axioms: Vec<_> = parsed.axioms().map(|(_, a)| a).collect();
    assert!(matches!(axioms[0], Axiom::ClassAssertion(Concept::Top, _)));
    assert!(matches!(
        axioms[1],
        Axiom::ClassAssertion(Concept::Bottom, _)
    ));
    assert!(matches!(axioms[2], Axiom::ClassAssertion(Concept::Top, _)));
    assert!(matches!(
        axioms[4],
        Axiom::DataPropertyRange(_, DataRange::Datatype(Datatype::RdfsLiteral))
    ));
    for index in [5, 6] {
        assert!(
            matches!(axioms[index], Axiom::DataPropertyRange(_, DataRange::Complement(inner)) if **inner == DataRange::Datatype(Datatype::RdfsLiteral))
        );
    }
    assert_eq!(emit::emit(&parsed), output);
}

#[test]
fn disjoint_union_head_preserves_builtin_class_meaning() {
    use sroiq_syntax::{Axiom, Concept};
    for (iri, expected) in [
        ("http://www.w3.org/2002/07/owl#Thing", Concept::Top),
        ("http://www.w3.org/2002/07/owl#Nothing", Concept::Bottom),
    ] {
        let parsed = ofn::parse(&document(&format!("DisjointUnion(<{iri}> :A :B)"))).unwrap();
        assert!(
            matches!(parsed.axioms().next().unwrap().1, Axiom::EquivalentClasses(parts) if parts[0] == expected)
        );
    }
}
