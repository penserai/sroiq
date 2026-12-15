use sroiq_syntax::datatype::Literal;
use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::{AlchReasoner, Consistency, ReasonerSession};

#[test]
fn anonymous_subjects_are_outside_empty_data_and_object_key_scope() {
    for named in [false, true] {
        for kind in 0..3 {
            let mut ontology = Ontology::new();
            let class = ontology.interner_mut().intern_concept("C");
            let a = ontology.interner_mut().intern_individual("a");
            let b = if named {
                ontology.interner_mut().intern_individual("b")
            } else {
                ontology.interner_mut().intern_anonymous_individual()
            };
            let value = ontology.interner_mut().intern_individual("value");
            let role = Role::Atomic(ontology.interner_mut().intern_role("r"));
            let property = ontology.interner_mut().intern_data_property("p");
            ontology.add_axiom(Axiom::HasKey(
                Concept::Named(class),
                if kind == 2 { vec![role] } else { vec![] },
                if kind == 1 { vec![property] } else { vec![] },
            ));
            for individual in [a, b] {
                ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(class), individual));
                if kind == 1 {
                    ontology.add_axiom(Axiom::DataPropertyAssertion(
                        property,
                        individual,
                        Literal::int_literal("0"),
                    ));
                }
                if kind == 2 {
                    ontology.add_axiom(Axiom::ObjectPropertyAssertion(role, individual, value));
                }
            }
            ontology.add_axiom(Axiom::DifferentIndividuals(vec![a, b]));
            let mut session = ReasonerSession::from_ontology(ontology).unwrap();
            let expected = if named {
                Consistency::Inconsistent
            } else {
                Consistency::Consistent
            };
            assert_eq!(
                session.check_consistency(),
                expected,
                "named={named}, kind={kind}"
            );
            // Growing the compiled vocabulary must not erase blank identity.
            session.intern_individuals(&["new-name"]);
            assert_eq!(
                session.check_consistency(),
                expected,
                "extended named={named}, kind={kind}"
            );
        }
    }
}

fn object_witness_case(
    named_witness: bool,
    alias: bool,
    conditional_alias: bool,
    named_first: bool,
) -> Ontology {
    let mut ontology = Ontology::new();
    let class = ontology.interner_mut().intern_concept("C");
    let spare = ontology.interner_mut().intern_concept("Spare");
    let role = Role::Atomic(ontology.interner_mut().intern_role("r"));
    let (witness, name) = if named_first {
        let name = ontology.interner_mut().intern_individual("witness-name");
        let witness = if named_witness {
            name
        } else {
            ontology.interner_mut().intern_anonymous_individual()
        };
        (witness, name)
    } else {
        let witness = if named_witness {
            ontology.interner_mut().intern_individual("witness")
        } else {
            ontology.interner_mut().intern_anonymous_individual()
        };
        let name = ontology.interner_mut().intern_individual("witness-name");
        (witness, name)
    };
    let a = ontology.interner_mut().intern_individual("a");
    let b = ontology.interner_mut().intern_individual("b");
    ontology.add_axiom(Axiom::HasKey(Concept::Named(class), vec![role], vec![]));
    for individual in [a, b] {
        ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(class), individual));
        ontology.add_axiom(Axiom::ObjectPropertyAssertion(role, individual, witness));
    }
    ontology.add_axiom(Axiom::DifferentIndividuals(vec![a, b]));
    if alias {
        ontology.add_axiom(Axiom::SameIndividual(vec![witness, name]));
    }
    if conditional_alias {
        ontology.add_axiom(Axiom::ClassAssertion(
            Concept::or([Concept::Nominal(name), Concept::Named(spare)]),
            witness,
        ));
    }
    ontology
}

#[test]
fn shared_object_key_witness_must_be_named_or_equal_to_a_named_individual() {
    for named in [false, true] {
        for alias in [false, true] {
            for named_first in [false, true] {
                assert_eq!(
                    AlchReasoner::new(object_witness_case(named, alias, false, named_first))
                        .unwrap()
                        .check_consistency(),
                    if named || alias {
                        Consistency::Inconsistent
                    } else {
                        Consistency::Consistent
                    },
                    "named={named} alias={alias} named_first={named_first}"
                );
            }
        }
    }
}

#[test]
fn branch_local_named_witness_scope_does_not_survive_backjump() {
    for named_first in [false, true] {
        assert_eq!(
            AlchReasoner::new(object_witness_case(false, false, true, named_first))
                .unwrap()
                .check_consistency(),
            Consistency::Consistent,
            "named_first={named_first}"
        );
    }
}

#[test]
fn anonymous_subject_merged_to_a_named_individual_enters_key_scope() {
    for conditional in [false, true] {
        let mut ontology = Ontology::new();
        let class = ontology.interner_mut().intern_concept("C");
        let spare = ontology.interner_mut().intern_concept("Spare");
        let blank = ontology.interner_mut().intern_anonymous_individual();
        let name = ontology.interner_mut().intern_individual("name");
        let other = ontology.interner_mut().intern_individual("other");
        ontology.add_axiom(Axiom::HasKey(Concept::Named(class), vec![], vec![]));
        ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(class), blank));
        ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(class), other));
        ontology.add_axiom(Axiom::DifferentIndividuals(vec![blank, other]));
        ontology.add_axiom(if conditional {
            Axiom::ClassAssertion(
                Concept::or([Concept::Nominal(name), Concept::Named(spare)]),
                blank,
            )
        } else {
            Axiom::SameIndividual(vec![blank, name])
        });
        assert_eq!(
            AlchReasoner::new(ontology).unwrap().check_consistency(),
            if conditional {
                Consistency::Consistent
            } else {
                Consistency::Inconsistent
            }
        );
    }
}
