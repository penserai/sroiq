use sroiq_syntax::datatype::{DataRange, Datatype, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::precondition::AboxDelta;
use sroiq_tableau::{
    AlchReasoner, CompiledOntology, Consistency, IncompletenessReason, ReasonerError,
    ReasonerSession,
};
use std::sync::Arc;

const BOTTOM: &str = "http://www.w3.org/2002/07/owl#bottomDataProperty";
const TOP: &str = "http://www.w3.org/2002/07/owl#topDataProperty";
fn integer() -> DataRange {
    DataRange::Datatype(Datatype::Integer)
}

#[test]
fn empty_properties_reject_assertions_and_positive_restrictions_with_provenance() {
    for equivalent in [false, true] {
        for restriction in 0..4 {
            let mut o = Ontology::new();
            let bottom = o.interner_mut().intern_data_property(BOTTOM);
            let p = o.interner_mut().intern_data_property("p");
            let q = o.interner_mut().intern_data_property("q");
            let a = o.interner_mut().intern_individual("a");
            o.add_axiom(Axiom::SubDataPropertyOf(p, q));
            o.add_axiom(if equivalent {
                Axiom::EquivalentDataProperties(vec![q, bottom])
            } else {
                Axiom::SubDataPropertyOf(q, bottom)
            });
            o.add_axiom(match restriction {
                0 => Axiom::DataPropertyAssertion(p, a, Literal::int_literal("1")),
                1 => Axiom::ClassAssertion(Concept::data_exists(p, integer()), a),
                2 => Axiom::ClassAssertion(Concept::data_at_least(2, p, integer()), a),
                _ => {
                    Axiom::ClassAssertion(Concept::data_has_value(p, Literal::int_literal("1")), a)
                }
            });
            assert_eq!(
                AlchReasoner::new(o.clone()).unwrap().check_consistency(),
                Consistency::Inconsistent
            );
            let proof = sroiq_tableau::services::explain_inconsistency(&o)
                .unwrap()
                .unwrap();
            assert_eq!(
                proof.used_axioms(),
                o.axioms().map(|(id, _)| id).collect(),
                "restriction={restriction} equivalent={equivalent}: {}",
                proof.render()
            );
            for (removed, _) in o.axioms() {
                let mut subset = Ontology::with_interner(o.interner().clone());
                subset.extend_axioms(
                    o.axioms()
                        .filter(|(id, _)| *id != removed)
                        .map(|(_, ax)| ax.clone()),
                );
                assert_eq!(
                    AlchReasoner::new(subset).unwrap().check_consistency(),
                    Consistency::Consistent,
                    "each inclusion and positive requirement must be necessary"
                );
            }
        }
    }
}

#[test]
fn empty_property_restrictions_have_exact_zero_cardinality() {
    let mut o = Ontology::new();
    let bottom = o.interner_mut().intern_data_property(BOTTOM);
    let a = o.interner_mut().intern_individual("a");
    let c = o.interner_mut().intern_concept("C");
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(c), a));
    let session = ReasonerSession::from_ontology(o).unwrap();
    for (concept, expected) in [
        (Concept::data_forall(bottom, integer()), true),
        (Concept::data_at_most(0, bottom, integer()), true),
        (Concept::data_at_least(0, bottom, integer()), true),
        (Concept::data_exactly(0, bottom, integer()), true),
        (Concept::data_exists(bottom, integer()), false),
        (Concept::data_at_least(1, bottom, integer()), false),
        (
            Concept::data_has_value(bottom, Literal::int_literal("0")),
            false,
        ),
    ] {
        assert_eq!(
            session.is_instance_of(a, &concept).unwrap(),
            expected,
            "{concept:?}"
        );
    }
}

#[test]
fn bottom_domain_range_functionality_keys_and_superproperty_are_vacuous() {
    let mut o = Ontology::new();
    let bottom = o.interner_mut().intern_data_property(BOTTOM);
    let p = o.interner_mut().intern_data_property("p");
    let a = o.interner_mut().intern_individual("a");
    let b = o.interner_mut().intern_individual("b");
    let c = o.interner_mut().intern_concept("C");
    for ax in [
        Axiom::DataPropertyDomain(bottom, Concept::Bottom),
        Axiom::DataPropertyRange(
            bottom,
            DataRange::Complement(Box::new(DataRange::Datatype(Datatype::RdfsLiteral))),
        ),
        Axiom::FunctionalDataProperty(bottom),
        Axiom::SubDataPropertyOf(bottom, p),
        Axiom::DisjointDataProperties(vec![bottom, p]),
        Axiom::NegativeDataPropertyAssertion(bottom, a, Literal::int_literal("0")),
        Axiom::HasKey(Concept::Named(c), vec![], vec![bottom]),
        Axiom::ClassAssertion(Concept::Named(c), a),
        Axiom::ClassAssertion(Concept::Named(c), b),
        Axiom::DifferentIndividuals(vec![a, b]),
        Axiom::DataPropertyAssertion(p, a, Literal::int_literal("0")),
    ] {
        o.add_axiom(ax);
    }
    assert_eq!(
        AlchReasoner::new(o).unwrap().check_consistency(),
        Consistency::Consistent
    );
}

#[test]
fn bottom_branch_clash_can_retry_and_deltas_can_retract() {
    let mut o = Ontology::new();
    let bottom = o.interner_mut().intern_data_property(BOTTOM);
    let a = o.interner_mut().intern_individual("a");
    let safe = o.interner_mut().intern_concept("Safe");
    o.add_axiom(Axiom::ClassAssertion(
        Concept::Or(vec![
            Concept::data_exists(bottom, integer()),
            Concept::Named(safe),
        ]),
        a,
    ));
    let mut session = ReasonerSession::from_ontology(o).unwrap();
    assert!(session.is_instance_of(a, &Concept::Named(safe)).unwrap());
    let before = session.clone();
    let bad = Axiom::DataPropertyAssertion(bottom, a, Literal::int_literal("1"));
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![bad.clone()],
            removes: vec![],
        })
        .unwrap();
    assert_eq!(session.check_consistency(), Consistency::Inconsistent);
    assert_eq!(before.check_consistency(), Consistency::Consistent);
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![],
            removes: vec![bad],
        })
        .unwrap();
    assert_eq!(session.check_consistency(), Consistency::Consistent);
    assert!(session.is_instance_of(a, &Concept::Named(safe)).unwrap());
}

#[test]
fn top_is_legal_only_in_superproperty_position_and_invalid_edits_are_atomic() {
    let mut o = Ontology::new();
    let top = o.interner_mut().intern_data_property(TOP);
    let p = o.interner_mut().intern_data_property("p");
    let a = o.interner_mut().intern_individual("a");
    let c = o.interner_mut().intern_concept("C");
    o.add_axiom(Axiom::SubDataPropertyOf(p, top));
    o.add_axiom(Axiom::DataPropertyAssertion(
        p,
        a,
        Literal::int_literal("1"),
    ));
    let mut session = ReasonerSession::from_ontology(o.clone()).unwrap();
    assert_eq!(session.check_consistency(), Consistency::Consistent);
    let invalid = vec![
        Axiom::SubDataPropertyOf(top, p),
        Axiom::EquivalentDataProperties(vec![p, top]),
        Axiom::DisjointDataProperties(vec![p, top]),
        Axiom::DataPropertyAssertion(top, a, Literal::int_literal("1")),
        Axiom::NegativeDataPropertyAssertion(top, a, Literal::int_literal("1")),
        Axiom::DataPropertyRange(top, integer()),
        Axiom::DataPropertyDomain(top, Concept::Top),
        Axiom::FunctionalDataProperty(top),
        Axiom::HasKey(Concept::Named(c), vec![], vec![top]),
        Axiom::ClassAssertion(Concept::not(Concept::data_exists(top, integer())), a),
        Axiom::SubClassOf(Concept::data_at_most(1, top, integer()), Concept::Top),
        Axiom::EquivalentClasses(vec![
            Concept::Named(c),
            Concept::data_forall(top, integer()),
        ]),
        Axiom::DisjointClasses(vec![
            Concept::Named(c),
            Concept::data_at_least(2, top, integer()),
        ]),
        Axiom::DataPropertyDomain(p, Concept::data_has_value(top, Literal::int_literal("0"))),
    ];
    for axiom in invalid {
        let mut bad = o.clone();
        bad.add_axiom(axiom);
        assert!(matches!(
            CompiledOntology::compile(bad),
            Err(ReasonerError::InvalidArgument(_))
        ));
    }
    let count = session.compiled().source_ontology.len();
    let bad = Axiom::ClassAssertion(Concept::data_exists(top, integer()), a);
    assert!(matches!(
        session.apply_abox_delta(&AboxDelta {
            adds: vec![bad],
            removes: vec![]
        }),
        Err(ReasonerError::InvalidArgument(_))
    ));
    assert_eq!(session.compiled().source_ontology.len(), count);
    assert_eq!(session.check_consistency(), Consistency::Consistent);
}

#[test]
fn invalid_low_level_probe_is_unknown_and_survives_snapshot_extensions() {
    let mut o = Ontology::new();
    let top = o.interner_mut().intern_data_property(TOP);
    let a = o.interner_mut().intern_individual("a");
    let compiled = CompiledOntology::compile(o).unwrap();
    let augmented = compiled.extend_with_augmentation(Axiom::ClassAssertion(
        Concept::data_exists(top, integer()),
        a,
    ));
    let (augmented, _) = augmented.with_extended_concepts(&["C"]);
    let (augmented, _) = augmented.with_extended_data_properties(&["p"]);
    let (augmented, _) = augmented.with_extended_individuals(&["b"]);
    let session = ReasonerSession::from_compiled(Arc::new(augmented));
    assert_eq!(session.check_consistency(), Consistency::Unknown);
    assert_eq!(
        session.check_consistency_report().incompleteness_reasons,
        vec![IncompletenessReason::InvalidTopDataProperty]
    );
    assert!(matches!(
        session.classify(),
        Err(ReasonerError::IncompleteReasoning)
    ));
    assert!(matches!(
        session.realize(),
        Err(ReasonerError::IncompleteReasoning)
    ));
}
