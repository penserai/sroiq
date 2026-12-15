use sroiq_planning::{OracleSession, PddlSroiqMapping, PlannerDelta, PlannerFact, PlannerLiteral};
use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::ReasonerSession;

fn positive(predicate: &str, objects: &[&str]) -> PlannerLiteral {
    PlannerLiteral::Positive(PlannerFact {
        predicate: predicate.to_owned(),
        args: objects.iter().map(|s| (*s).to_owned()).collect(),
    })
}

#[test]
fn generated_looking_named_source_objects_classes_and_roles_are_addressable() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("__sroiq:concept:public");
    let r = o.interner_mut().intern_role("__sroiq:cascade:public");
    let i = o
        .interner_mut()
        .intern_individual("__sroiq:individual:public");
    let j = o.interner_mut().intern_individual("urn:source:j");
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(a), i));
    o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), i, j));
    let mut mapping = PddlSroiqMapping::new();
    mapping
        .map_concept("__sroiq:concept:public", "class")
        .map_role("__sroiq:cascade:public", "role")
        .map_individual("__sroiq:individual:public", "public-object")
        .map_individual("urn:source:j", "j");
    let oracle = OracleSession::new(ReasonerSession::from_ontology(o).unwrap(), mapping).unwrap();
    for fact in [
        positive("class", &["public-object"]),
        positive("role", &["public-object", "j"]),
    ] {
        assert!(oracle.evaluate(&fact, &PlannerDelta::default()).unwrap());
    }
}

#[test]
fn private_predicates_do_not_make_public_planner_mapping_ambiguous() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:source:A");
    let r = o.interner_mut().intern_role("urn:source:r");
    o.interner_mut().intern_private_concept("urn:private:class");
    let private_role = o.interner_mut().intern_anonymous_role();
    let private_role_label = o.interner().resolve_role(private_role).unwrap().to_owned();
    let i = o.interner_mut().intern_individual("urn:source:i");
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(a), i));
    o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), i, i));
    let mut mapping = PddlSroiqMapping::new();
    mapping
        .map_concept("urn:source:A", "a")
        .map_concept("urn:private:class", "a")
        .map_role("urn:source:r", "r")
        .map_role(&private_role_label, "r")
        .map_individual("urn:source:i", "i");
    let oracle = OracleSession::new(ReasonerSession::from_ontology(o).unwrap(), mapping).unwrap();
    for fact in [positive("a", &["i"]), positive("r", &["i", "i"])] {
        assert!(oracle.evaluate(&fact, &PlannerDelta::default()).unwrap());
    }
}

#[test]
fn anonymous_source_label_does_not_shadow_a_named_planner_object() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:source:A");
    let i = o.interner_mut().intern_individual("urn:source:i");
    let anonymous = o
        .interner_mut()
        .intern_anonymous_individual_with_label("urn:source:i");
    assert_ne!(i, anonymous);
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(a), i));
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(a), anonymous));
    let oracle = OracleSession::new(
        ReasonerSession::from_ontology(o).unwrap(),
        PddlSroiqMapping::new(),
    )
    .unwrap();
    assert!(
        oracle
            .evaluate(
                &positive("urn:source:A", &["urn:source:i"]),
                &PlannerDelta::default()
            )
            .unwrap()
    );
}

#[test]
fn materialized_planner_facts_exclude_private_predicates_and_anonymous_objects() {
    use sroiq_planning::materialise_planning_facts;
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:source:A");
    let b = o.interner_mut().intern_concept("urn:source:B");
    let private = o.interner_mut().intern_private_concept("urn:private:P");
    let r = o.interner_mut().intern_role("urn:source:r");
    let private_role = o.interner_mut().intern_anonymous_role();
    let i = o.interner_mut().intern_individual("urn:source:i");
    let anonymous = o
        .interner_mut()
        .intern_anonymous_individual_with_label("urn:source:anonymous");
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(a), i));
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(b), anonymous));
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(private), i));
    o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), i, i));
    o.add_axiom(Axiom::ObjectPropertyAssertion(
        Role::Atomic(r),
        i,
        anonymous,
    ));
    o.add_axiom(Axiom::ObjectPropertyAssertion(
        Role::Atomic(private_role),
        i,
        i,
    ));
    let facts = materialise_planning_facts(&o, &PddlSroiqMapping::new()).unwrap();
    assert_eq!(
        facts,
        vec![
            PlannerFact {
                predicate: "urn:source:A".into(),
                args: vec!["urn:source:i".into()]
            },
            PlannerFact {
                predicate: "urn:source:r".into(),
                args: vec!["urn:source:i".into(), "urn:source:i".into()]
            },
        ]
    );
}
