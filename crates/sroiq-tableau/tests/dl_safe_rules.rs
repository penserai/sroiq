use sroiq_syntax::{Atom, Axiom, Concept, DlSafeRule, Ontology, Polarity, Role, Term};
use sroiq_tableau::{AlchReasoner, Consistency};

#[test]
fn conjunctive_rule_heads_are_all_derived_for_named_individuals() {
    let mut ontology = Ontology::new();
    let a = ontology.interner_mut().intern_concept("urn:test:A");
    let b = ontology.interner_mut().intern_concept("urn:test:B");
    let c = ontology.interner_mut().intern_concept("urn:test:C");
    let d = ontology.interner_mut().intern_concept("urn:test:D");
    let individual = ontology.interner_mut().intern_individual("urn:test:a");
    ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(a), individual));
    ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(c), individual));
    ontology.add_axiom(Axiom::DisjointClasses(vec![
        Concept::Named(c),
        Concept::Named(d),
    ]));
    ontology.add_axiom(Axiom::DlSafeRule(DlSafeRule {
        body: vec![Atom::Concept {
            c: a,
            polarity: Polarity::Pos,
            x: Term::Var(0),
        }],
        head: vec![
            Atom::Concept {
                c: b,
                polarity: Polarity::Pos,
                x: Term::Var(0),
            },
            Atom::Concept {
                c: d,
                polarity: Polarity::Pos,
                x: Term::Var(0),
            },
        ],
        num_vars: 1,
    }));

    assert_eq!(
        AlchReasoner::new(ontology).unwrap().check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn rule_variables_do_not_bind_anonymous_tableau_witnesses() {
    let mut ontology = Ontology::new();
    let trigger = ontology.interner_mut().intern_concept("urn:test:Trigger");
    let a = ontology.interner_mut().intern_concept("urn:test:A");
    let b = ontology.interner_mut().intern_concept("urn:test:B");
    let role = ontology.interner_mut().intern_role("urn:test:r");
    let root = ontology.interner_mut().intern_individual("urn:test:root");
    ontology.add_axiom(Axiom::SubClassOf(
        Concept::Named(trigger),
        Concept::exists(Role::Atomic(role), Concept::Named(a)),
    ));
    ontology.add_axiom(Axiom::DisjointClasses(vec![
        Concept::Named(a),
        Concept::Named(b),
    ]));
    ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(trigger), root));
    ontology.add_axiom(Axiom::DlSafeRule(DlSafeRule {
        body: vec![Atom::Concept {
            c: a,
            polarity: Polarity::Pos,
            x: Term::Var(0),
        }],
        head: vec![Atom::Concept {
            c: b,
            polarity: Polarity::Pos,
            x: Term::Var(0),
        }],
        num_vars: 1,
    }));

    assert_eq!(
        AlchReasoner::new(ontology).unwrap().check_consistency(),
        Consistency::Consistent
    );
}
