use sroiq_syntax::{Axiom, Concept, ConceptName, IndividualName, Ontology, Role};
use sroiq_tableau::{AboxDelta, Realization, ReasonerSession, el, ql, rl};
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug)]
enum Route {
    Rl,
    Ql,
    Sroiq,
}

fn fixture(route: Route, inconsistent: bool) -> (Ontology, ConceptName, IndividualName) {
    let mut ontology = Ontology::new();
    let named_type = ontology.interner_mut().intern_concept("NamedType");
    let blank_only = ontology.interner_mut().intern_concept("BlankOnly");
    let clash_left = ontology.interner_mut().intern_concept("ClashLeft");
    let clash_right = ontology.interner_mut().intern_concept("ClashRight");
    let named = ontology.interner_mut().intern_individual("named");
    let blank = ontology
        .interner_mut()
        .intern_anonymous_individual_with_label("document-local");
    let role = Role::Atomic(ontology.interner_mut().intern_role("related"));

    for axiom in [
        Axiom::ObjectPropertyDomain(role, Concept::Named(named_type)),
        Axiom::ObjectPropertyAssertion(role, named, blank),
        Axiom::ClassAssertion(Concept::Named(blank_only), blank),
    ] {
        ontology.add_axiom(axiom);
    }

    match route {
        Route::Rl => {
            ontology.add_axiom(Axiom::SymmetricObjectProperty(role));
        }
        Route::Ql => {
            let inv_role = Role::Atomic(ontology.interner_mut().intern_role("related_inv"));
            let ql_inert = ontology.interner_mut().intern_role("ql_inert");
            ontology.add_axiom(Axiom::InverseObjectProperties(role, inv_role));
            ontology.add_axiom(Axiom::ObjectPropertyAssertion(
                Role::Inverse(ql_inert),
                named,
                blank,
            ));
        }
        Route::Sroiq => {
            let gate = ontology.interner_mut().intern_concept("Gate");
            let choice_a = ontology.interner_mut().intern_concept("ChoiceA");
            let choice_b = ontology.interner_mut().intern_concept("ChoiceB");
            ontology.add_axiom(Axiom::SubClassOf(
                Concept::Named(gate),
                Concept::or([Concept::Named(choice_a), Concept::Named(choice_b)]),
            ));
        }
    }

    if inconsistent {
        ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(clash_left), blank));
        ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(clash_right), blank));
        ontology.add_axiom(Axiom::DisjointClasses(vec![
            Concept::Named(clash_left),
            Concept::Named(clash_right),
        ]));
    }

    (ontology, named_type, named)
}

fn expected(named_type: ConceptName, named: IndividualName) -> Realization {
    Realization {
        assertions: BTreeSet::from([(named_type, named)]),
    }
}

#[test]
fn rl_and_ql_project_blank_nodes_after_saturation() {
    let (rl_ontology, rl_type, rl_named) = fixture(Route::Rl, false);
    assert!(!el::realize_supported(&rl_ontology));
    assert!(rl::realize_supported(&rl_ontology));
    assert_eq!(
        rl::realize(&rl_ontology).unwrap().assertions,
        expected(rl_type, rl_named).assertions
    );
    assert_eq!(
        ReasonerSession::from_ontology(rl_ontology)
            .unwrap()
            .realize()
            .unwrap()
            .assertions,
        expected(rl_type, rl_named).assertions
    );

    let (ql_ontology, ql_type, ql_named) = fixture(Route::Ql, false);
    assert!(!el::realize_supported(&ql_ontology));
    assert!(!rl::realize_supported(&ql_ontology));
    assert!(ql::realize_supported(&ql_ontology));
    assert_eq!(
        ql::realize(&ql_ontology).unwrap().assertions,
        expected(ql_type, ql_named).assertions
    );
    assert_eq!(
        ReasonerSession::from_ontology(ql_ontology)
            .unwrap()
            .realize()
            .unwrap()
            .assertions,
        expected(ql_type, ql_named).assertions
    );
}

#[test]
fn full_sroiq_projects_blank_nodes_after_reasoning() {
    let (ontology, named_type, named) = fixture(Route::Sroiq, false);
    assert!(!el::realize_supported(&ontology));
    assert!(!rl::realize_supported(&ontology));
    assert!(!ql::realize_supported(&ontology));

    let expected = expected(named_type, named).assertions;
    assert_eq!(
        sroiq_tableau::realize(&ontology).unwrap().assertions,
        expected
    );
    assert_eq!(
        ReasonerSession::from_ontology(ontology)
            .unwrap()
            .realize()
            .unwrap()
            .assertions,
        expected
    );
}

#[test]
fn blank_node_clashes_still_make_every_route_inconsistent() {
    for route in [Route::Rl, Route::Ql, Route::Sroiq] {
        let (ontology, _, _) = fixture(route, true);
        let direct = match route {
            Route::Rl => rl::realize(&ontology).unwrap(),
            Route::Ql => ql::realize(&ontology).unwrap(),
            Route::Sroiq => sroiq_tableau::realize(&ontology).unwrap(),
        };
        assert!(
            direct.assertions.is_empty(),
            "{route:?} retained assertions after an anonymous-source clash: {direct:?}"
        );
        assert!(
            ReasonerSession::from_ontology(ontology)
                .unwrap()
                .realize()
                .unwrap()
                .assertions
                .is_empty()
        );
    }
}

#[test]
fn incremental_realization_deltas_never_export_blank_nodes() {
    let mut ontology = Ontology::new();
    let specific = ontology.interner_mut().intern_concept("Specific");
    let general = ontology.interner_mut().intern_concept("General");
    let named = ontology.interner_mut().intern_individual("named");
    let blank = ontology
        .interner_mut()
        .intern_anonymous_individual_with_label("document-local");
    ontology.add_axiom(Axiom::SubClassOf(
        Concept::Named(specific),
        Concept::Named(general),
    ));

    let mut session = ReasonerSession::from_ontology(ontology).unwrap();
    let blank_delta = session
        .apply_abox_delta(&AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::Named(specific), blank)],
            removes: Vec::new(),
        })
        .unwrap();
    assert!(blank_delta.is_empty());

    let named_delta = session
        .apply_abox_delta(&AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::Named(specific), named)],
            removes: Vec::new(),
        })
        .unwrap();
    assert_eq!(named_delta.added, BTreeSet::from([(specific, named)]));
    assert!(named_delta.removed.is_empty());
}
