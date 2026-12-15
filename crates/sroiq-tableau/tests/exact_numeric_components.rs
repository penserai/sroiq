use sroiq_syntax::datatype::constraints::finite_value_eq;
use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::{AlchReasoner, Consistency};

fn decimal(value: &str) -> Literal {
    Literal::typed(value, Datatype::Decimal)
}

fn rational(value: &str) -> Literal {
    Literal::typed(value, Datatype::OwlRational)
}

fn open(datatype: Datatype, lower: Literal, upper: Literal) -> DataRange {
    DataRange::Restriction {
        base: datatype,
        facets: vec![(Facet::MinExclusive, lower), (Facet::MaxExclusive, upper)],
    }
}

fn functional_dense_siblings(disjoint: bool) -> Ontology {
    let mut ontology = Ontology::new();
    let p = ontology.interner_mut().intern_data_property("p");
    let q = ontology.interner_mut().intern_data_property("q");
    let r = ontology.interner_mut().intern_data_property("r");
    let a = ontology.interner_mut().intern_individual("a");
    ontology.add_axiom(Axiom::SubDataPropertyOf(p, r));
    ontology.add_axiom(Axiom::SubDataPropertyOf(q, r));
    ontology.add_axiom(Axiom::FunctionalDataProperty(r));
    if disjoint {
        ontology.add_axiom(Axiom::DisjointDataProperties(vec![p, q]));
    }
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(p, open(Datatype::Decimal, decimal("0"), decimal("1"))),
        a,
    ));
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(
            q,
            open(Datatype::OwlRational, rational("1/3"), rational("2/3")),
        ),
        a,
    ));
    ontology
}

#[test]
fn functionality_intersects_decimal_and_rational_domains() {
    let mut reasoner = AlchReasoner::new(functional_dense_siblings(false)).unwrap();
    assert_eq!(reasoner.check_consistency(), Consistency::Consistent);
    assert!(reasoner.search_profile().symbolic_data_solves > 0);
}

#[test]
fn dense_functionality_and_disjointness_are_jointly_refuted() {
    let ontology = functional_dense_siblings(true);
    assert_eq!(
        AlchReasoner::new(ontology.clone())
            .unwrap()
            .check_consistency(),
        Consistency::Inconsistent
    );
    assert!(
        sroiq_tableau::explain_inconsistency(&ontology)
            .unwrap()
            .is_some()
    );
}

#[test]
fn three_disjoint_rational_siblings_exceed_a_qualified_maximum_two() {
    let mut ontology = Ontology::new();
    let properties = ["p", "q", "s"].map(|name| ontology.interner_mut().intern_data_property(name));
    let r = ontology.interner_mut().intern_data_property("r");
    let a = ontology.interner_mut().intern_individual("a");
    ontology.add_axiom(Axiom::DisjointDataProperties(properties.to_vec()));
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::DataMaxCardinality(2, r, DataRange::Datatype(Datatype::OwlReal)),
        a,
    ));
    for property in properties {
        ontology.add_axiom(Axiom::SubDataPropertyOf(property, r));
        ontology.add_axiom(Axiom::ClassAssertion(
            Concept::DataSomeValuesFrom(property, DataRange::Datatype(Datatype::OwlRational)),
            a,
        ));
    }
    assert_eq!(
        AlchReasoner::new(ontology).unwrap().check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn retained_decimal_witness_skips_a_rational_negative_alias() {
    let mut ontology = Ontology::new();
    let p = ontology.interner_mut().intern_data_property("p");
    let a = ontology.interner_mut().intern_individual("a");
    let excluded = rational("0");
    ontology.add_axiom(Axiom::NegativeDataPropertyAssertion(p, a, excluded.clone()));
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(p, DataRange::Datatype(Datatype::Decimal)),
        a,
    ));

    let mut reasoner = AlchReasoner::new(ontology).unwrap();
    assert_eq!(reasoner.check_consistency(), Consistency::Consistent);
    let node = reasoner.tableau.abox.node_for_individual(a).unwrap();
    let values = reasoner
        .tableau
        .index
        .data_values_for(node, p)
        .map(|(value, _)| reasoner.tableau.interner.resolve_literal(*value).unwrap())
        .collect::<Vec<_>>();
    assert!(!values.is_empty());
    assert!(
        values
            .iter()
            .all(|value| !finite_value_eq(value, &excluded, &reasoner.compiled.registry).unwrap())
    );
    assert!(reasoner.search_profile().symbolic_data_solves > 0);
}
