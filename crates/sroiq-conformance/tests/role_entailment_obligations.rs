use sroiq_conformance::owl2::{TestType, check_entailment};

fn check(premise: &str, conclusion: &str, entailed: bool) {
    let parse = |axioms: &str| {
        sroiq_io::ofn::parse(&format!(
        "Prefix(:=<urn:probe:>) Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) Ontology({axioms})"
    ))
        .unwrap()
    };
    // Check both polarities so a successful positive case cannot conceal a
    // vacuous adapter pass and a countermodel cannot count as Unknown.
    for kind in [TestType::PositiveEntailment, TestType::NegativeEntailment] {
        let result = check_entailment(
            "schema-probe".into(),
            kind,
            parse(premise),
            parse(conclusion),
        );
        assert_eq!(
            result.passed,
            entailed == (kind == TestType::PositiveEntailment),
            "{}: {}",
            kind,
            result.detail
        );
        assert!(!result.detail.contains("unknown"), "{}", result.detail);
        assert!(!result.detail.contains("unsupported"), "{}", result.detail);
    }
}

#[test]
fn role_equivalence_requires_every_direction_and_nary_member() {
    check(
        "SubObjectPropertyOf(:r :s)",
        "EquivalentObjectProperties(:r :s)",
        false,
    );
    check(
        "EquivalentObjectProperties(:r :s)",
        "EquivalentObjectProperties(:r :s :t)",
        false,
    );
    check(
        "EquivalentObjectProperties(:r :s :t)",
        "SubObjectPropertyOf(:t :r)",
        true,
    );
}

#[test]
fn role_inclusion_probes_inverse_and_chain_countermodels() {
    check(
        "SubObjectPropertyOf(:r :s) SubObjectPropertyOf(:s :t)",
        "SubObjectPropertyOf(:r :t)",
        true,
    );
    check(
        "SubObjectPropertyOf(:r :s)",
        "SubObjectPropertyOf(:s :r)",
        false,
    );
    check(
        "SubObjectPropertyOf(ObjectPropertyChain(:r :s) :t)",
        "SubObjectPropertyOf(ObjectPropertyChain(:r :s) :t)",
        true,
    );
    check(
        "SubObjectPropertyOf(ObjectPropertyChain(:r :s) :t)",
        "SubObjectPropertyOf(ObjectPropertyChain(:s :r) :t)",
        false,
    );
    check(
        "SubObjectPropertyOf(:r ObjectInverseOf(:s))",
        "SubObjectPropertyOf(ObjectInverseOf(:r) :s)",
        true,
    );
}

#[test]
fn transitivity_and_symmetry_need_all_models_not_just_current_facts() {
    check("", "TransitiveObjectProperty(:r)", false);
    check("", "SymmetricObjectProperty(:r)", false);
    check(
        "SubObjectPropertyOf(ObjectPropertyChain(:r :r) :r)",
        "TransitiveObjectProperty(:r)",
        true,
    );
    check(
        "EquivalentObjectProperties(:r ObjectInverseOf(:r))",
        "SymmetricObjectProperty(:r)",
        true,
    );
    check(
        "TransitiveObjectProperty(:r)",
        "SymmetricObjectProperty(:r)",
        false,
    );
}

#[test]
fn data_range_probe_quantifies_over_values_and_negative_assertion_is_dual() {
    check(
        "DataPropertyRange(:p xsd:integer)",
        "DataPropertyRange(:p xsd:decimal)",
        true,
    );
    check(
        "DataPropertyRange(:p xsd:integer)",
        "DataPropertyRange(:p xsd:nonNegativeInteger)",
        false,
    );
    check(
        "NegativeDataPropertyAssertion(:p :a \"2\"^^xsd:integer)",
        "NegativeDataPropertyAssertion(:p :a \"2\"^^xsd:integer)",
        true,
    );
    check(
        "",
        "NegativeDataPropertyAssertion(:p :a \"2\"^^xsd:integer)",
        false,
    );
}
