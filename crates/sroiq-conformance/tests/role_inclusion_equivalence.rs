use sroiq_conformance::{
    canonical::CanonicalFacts, canonical_facts_from_ontology, corpus_path, expected_path, ofn_path,
};
use sroiq_syntax::{Axiom, Concept, Ontology, Role, SubRoleExpression};
use sroiq_tableau::{AlchReasoner, Consistency};

#[test]
fn official_mutual_subproperties_are_consistent_in_both_syntaxes() {
    let name = "role-inclusion-equivalence";
    let rdf = std::fs::read(corpus_path("role-inclusion-equivalence/original.rdf")).unwrap();
    let ofn = std::fs::read_to_string(ofn_path(name)).unwrap();
    let expected = CanonicalFacts::parse_file(&expected_path(name)).unwrap();
    for ontology in [
        sroiq_io::rdf::parse_rdfxml(&rdf).unwrap(),
        sroiq_io::ofn::parse(&ofn).unwrap(),
    ] {
        assert_eq!(canonical_facts_from_ontology(&ontology).unwrap(), expected);
        assert_eq!(
            AlchReasoner::new(ontology).unwrap().check_consistency(),
            Consistency::Consistent
        );
    }
}

#[test]
fn equivalent_subproperty_cycle_propagates_without_collapsing_one_way_inclusion() {
    let rdf = std::fs::read(corpus_path("role-inclusion-equivalence/original.rdf")).unwrap();
    let original = sroiq_io::rdf::parse_rdfxml(&rdf).unwrap();
    let head = Role::Atomic(
        original
            .interner()
            .get_role("http://www.w3.org/2002/03owlt/equivalentProperty/conclusions003#hasHead")
            .unwrap(),
    );
    let leader = Role::Atomic(
        original
            .interner()
            .get_role("http://www.w3.org/2002/03owlt/equivalentProperty/conclusions003#hasLeader")
            .unwrap(),
    );
    for (mutual, expected) in [
        (true, Consistency::Inconsistent),
        (false, Consistency::Consistent),
    ] {
        let mut ontology = Ontology::with_interner(original.interner().clone());
        ontology.extend_axioms(original.axioms().filter(|(_, axiom)| mutual || !matches!(axiom, Axiom::SubObjectPropertyOf(SubRoleExpression::Role(sub), sup) if *sub == leader && *sup == head)).map(|(_, axiom)| axiom.clone()));
        let a = ontology.interner_mut().intern_individual("urn:a");
        let b = ontology.interner_mut().intern_individual("urn:b");
        let c = ontology.interner_mut().intern_concept("urn:C");
        ontology.add_axiom(Axiom::ClassAssertion(
            Concept::forall(head, Concept::Named(c)),
            a,
        ));
        ontology.add_axiom(Axiom::ObjectPropertyAssertion(leader, a, b));
        ontology.add_axiom(Axiom::ClassAssertion(Concept::not(Concept::Named(c)), b));
        assert_eq!(
            AlchReasoner::new(ontology).unwrap().check_consistency(),
            expected,
            "mutual={mutual}"
        );
    }
}
