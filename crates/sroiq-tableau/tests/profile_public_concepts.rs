use sroiq_syntax::{Axiom, Concept, ConceptName, Ontology, Role};
use sroiq_tableau::{ClassHierarchy, Realization, ReasonerSession, el, ql, rl, shif};
use std::collections::BTreeSet;
use std::sync::Mutex;

static PROFILE_TEST_LOCK: Mutex<()> = Mutex::new(());

fn sub(sub: ConceptName, sup: ConceptName) -> Axiom {
    Axiom::SubClassOf(Concept::Named(sub), Concept::Named(sup))
}

fn assert_hierarchy_eq(actual: &ClassHierarchy, expected: &ClassHierarchy) {
    assert_eq!(actual.concepts, expected.concepts);
    assert_eq!(actual.direct_subsumptions, expected.direct_subsumptions);
    assert_eq!(actual.unsatisfiable, expected.unsatisfiable);
    assert_eq!(actual.equivalence_classes, expected.equivalence_classes);
}

fn assert_realization_eq(actual: &Realization, expected: &Realization) {
    assert_eq!(actual.assertions, expected.assertions);
}

fn closed_public_relation(hierarchy: &ClassHierarchy) -> BTreeSet<(ConceptName, ConceptName)> {
    let mut relation = hierarchy.direct_subsumptions.clone();
    for class in &hierarchy.equivalence_classes {
        for &sub in class {
            for &sup in class {
                if sub != sup {
                    relation.insert((sub, sup));
                }
            }
        }
    }
    for &middle in &hierarchy.concepts {
        for &sub in &hierarchy.concepts {
            for &sup in &hierarchy.concepts {
                if relation.contains(&(sub, middle)) && relation.contains(&(middle, sup)) {
                    relation.insert((sub, sup));
                }
            }
        }
    }
    relation.retain(|(sub, sup)| sub != sup);
    relation
}

fn projection_fixture(ql_only: bool) -> (Ontology, ClassHierarchy, Realization) {
    let mut ontology = Ontology::new();
    let a = ontology.interner_mut().intern_concept("A");
    let hidden_middle = ontology
        .interner_mut()
        .intern_private_concept("__sroiq:concept:middle");
    let b = ontology.interner_mut().intern_concept("B");
    let hidden_left = ontology
        .interner_mut()
        .intern_private_concept("__sroiq:concept:disjoint-left");
    let hidden_right = ontology
        .interner_mut()
        .intern_private_concept("__sroiq:concept:disjoint-right");
    let impossible = ontology.interner_mut().intern_concept("Impossible");
    let x = ontology.interner_mut().intern_individual("x");
    let y = ontology.interner_mut().intern_individual("y");

    for axiom in [
        sub(a, hidden_middle),
        sub(hidden_middle, b),
        sub(impossible, hidden_left),
        sub(impossible, hidden_right),
        Axiom::DisjointClasses(vec![
            Concept::Named(hidden_left),
            Concept::Named(hidden_right),
        ]),
        Axiom::ClassAssertion(Concept::Named(a), x),
        Axiom::ClassAssertion(Concept::Named(hidden_middle), y),
    ] {
        ontology.add_axiom(axiom);
    }

    if ql_only {
        // QL accepts inverse ObjectPropertyAssertion natively; EL and RL
        // restrict assertions to atomic roles.
        let ql_inert = ontology.interner_mut().intern_role("ql_inert");
        ontology.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Inverse(ql_inert),
            x,
            y,
        ));
    } else {
        // RL and SHIF implement symmetry; EL rejects it. Public projection
        // must agree independently of which supported engine dispatch selects.
        let role = ontology.interner_mut().intern_role("related");
        ontology.add_axiom(Axiom::SymmetricObjectProperty(Role::Atomic(role)));
    }

    let expected_hierarchy = ClassHierarchy {
        concepts: vec![a, b, impossible],
        direct_subsumptions: BTreeSet::from([(a, b)]),
        unsatisfiable: BTreeSet::from([impossible]),
        equivalence_classes: Vec::new(),
    };
    let expected_realization = Realization {
        assertions: BTreeSet::from([(a, x), (b, y)]),
    };
    (ontology, expected_hierarchy, expected_realization)
}

#[test]
fn rl_projects_private_intermediates_after_closure() {
    let _guard = PROFILE_TEST_LOCK.lock().unwrap();
    let (ontology, expected_hierarchy, expected_realization) = projection_fixture(false);
    assert!(rl::classify_supported(&ontology));
    assert!(rl::realize_supported(&ontology));

    let classify_before = rl::rl_classify_count();
    assert_hierarchy_eq(&rl::classify(&ontology).unwrap(), &expected_hierarchy);
    assert_eq!(rl::rl_classify_count(), classify_before + 1);
    let realize_before = rl::rl_realize_count();
    assert_realization_eq(&rl::realize(&ontology).unwrap(), &expected_realization);
    assert_eq!(rl::rl_realize_count(), realize_before + 1);

    // Session dispatch may use a different complete engine as its supported
    // fragment expands. Its public semantic result must still be identical.
    let session = ReasonerSession::from_ontology(ontology).unwrap();
    assert_hierarchy_eq(&session.classify().unwrap(), &expected_hierarchy);
    assert_realization_eq(&session.realize().unwrap(), &expected_realization);
}

#[test]
fn ql_projects_private_intermediates_after_closure() {
    let _guard = PROFILE_TEST_LOCK.lock().unwrap();
    let (ontology, expected_hierarchy, expected_realization) = projection_fixture(true);
    assert!(!rl::classify_supported(&ontology));
    assert!(ql::classify_supported(&ontology));
    assert!(ql::realize_supported(&ontology));

    let classify_before = ql::ql_classify_count();
    assert_hierarchy_eq(&ql::classify(&ontology).unwrap(), &expected_hierarchy);
    assert_eq!(ql::ql_classify_count(), classify_before + 1);
    let realize_before = ql::ql_realize_count();
    assert_realization_eq(&ql::realize(&ontology).unwrap(), &expected_realization);
    assert_eq!(ql::ql_realize_count(), realize_before + 1);

    // Session dispatch may use a different complete engine as its supported
    // fragment expands. Its public semantic result must still be identical.
    let session = ReasonerSession::from_ontology(ontology).unwrap();
    assert_hierarchy_eq(&session.classify().unwrap(), &expected_hierarchy);
    assert_realization_eq(&session.realize().unwrap(), &expected_realization);
}

fn equivalence_fixture(ql_only: bool) -> (Ontology, ConceptName, ConceptName) {
    let mut ontology = Ontology::new();
    let a = ontology.interner_mut().intern_concept("A");
    let hidden = ontology
        .interner_mut()
        .intern_private_concept("__sroiq:concept:equivalent");
    let b = ontology.interner_mut().intern_concept("B");
    let x = ontology.interner_mut().intern_individual("x");
    let y = ontology.interner_mut().intern_individual("y");
    for axiom in [sub(a, hidden), sub(hidden, b), sub(b, a)] {
        ontology.add_axiom(axiom);
    }
    if ql_only {
        ontology.add_axiom(Axiom::DifferentIndividuals(vec![x, y]));
    }
    (ontology, a, b)
}

#[test]
fn profile_projection_preserves_public_equivalence_through_private_nodes() {
    let _guard = PROFILE_TEST_LOCK.lock().unwrap();
    let (rl_ontology, rl_a, rl_b) = equivalence_fixture(false);
    let rl_hierarchy = rl::classify(&rl_ontology).unwrap();
    assert_eq!(rl_hierarchy.concepts, vec![rl_a, rl_b]);
    assert_eq!(rl_hierarchy.equivalence_classes, vec![vec![rl_a, rl_b]]);
    assert!(rl_hierarchy.direct_subsumptions.is_empty());

    let (ql_ontology, ql_a, ql_b) = equivalence_fixture(true);
    let ql_hierarchy = ql::classify(&ql_ontology).unwrap();
    assert_eq!(ql_hierarchy.concepts, vec![ql_a, ql_b]);
    assert_eq!(ql_hierarchy.equivalence_classes, vec![vec![ql_a, ql_b]]);
    assert!(ql_hierarchy.direct_subsumptions.is_empty());
}

#[test]
fn profile_projection_matches_every_three_node_directed_graph() {
    let _guard = PROFILE_TEST_LOCK.lock().unwrap();
    let edges = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)];
    for mask in 0u32..64 {
        let mut ontology = Ontology::new();
        let a = ontology.interner_mut().intern_concept("A");
        let hidden = ontology
            .interner_mut()
            .intern_private_concept("__sroiq:concept:middle");
        let b = ontology.interner_mut().intern_concept("B");
        let nodes = [a, hidden, b];
        let mut reachable = [[false; 3]; 3];

        for (bit, &(from, to)) in edges.iter().enumerate() {
            if mask & (1 << bit) != 0 {
                ontology.add_axiom(sub(nodes[from], nodes[to]));
                reachable[from][to] = true;
            }
        }
        for middle in 0..3 {
            for from in 0..3 {
                for to in 0..3 {
                    reachable[from][to] |= reachable[from][middle] && reachable[middle][to];
                }
            }
        }
        let expected: BTreeSet<_> = [(0, 2), (2, 0)]
            .into_iter()
            .filter(|&(from, to)| reachable[from][to])
            .map(|(from, to)| (nodes[from], nodes[to]))
            .collect();

        let rl_hierarchy = rl::classify(&ontology).unwrap();
        assert_eq!(rl_hierarchy.concepts, vec![a, b], "RL mask={mask}");
        assert_eq!(
            closed_public_relation(&rl_hierarchy),
            expected,
            "RL mask={mask}"
        );

        let shif_hierarchy = shif::classify(&ontology).unwrap();
        assert_eq!(shif_hierarchy.concepts, vec![a, b], "SHIF mask={mask}");
        assert_eq!(
            closed_public_relation(&shif_hierarchy),
            expected,
            "SHIF mask={mask}"
        );

        let x = ontology.interner_mut().intern_individual("x");
        let y = ontology.interner_mut().intern_individual("y");
        ontology.add_axiom(Axiom::DifferentIndividuals(vec![x, y]));
        let ql_hierarchy = ql::classify(&ontology).unwrap();
        assert_eq!(ql_hierarchy.concepts, vec![a, b], "QL mask={mask}");
        assert_eq!(
            closed_public_relation(&ql_hierarchy),
            expected,
            "QL mask={mask}"
        );
    }
}

#[test]
fn shif_projects_private_closure_and_unsatisfiability_in_session_dispatch() {
    let _guard = PROFILE_TEST_LOCK.lock().unwrap();
    let mut ontology = Ontology::new();
    let a = ontology.interner_mut().intern_concept("A");
    let hidden_middle = ontology
        .interner_mut()
        .intern_private_concept("__sroiq:concept:middle");
    let b = ontology.interner_mut().intern_concept("B");
    let hidden_bottom = ontology
        .interner_mut()
        .intern_private_concept("__sroiq:concept:bottom");
    let impossible = ontology.interner_mut().intern_concept("Impossible");
    let role = ontology.interner_mut().intern_role("functional");
    for axiom in [
        sub(a, hidden_middle),
        sub(hidden_middle, b),
        sub(impossible, hidden_bottom),
        Axiom::SubClassOf(Concept::Named(hidden_bottom), Concept::Bottom),
        Axiom::FunctionalObjectProperty(Role::Atomic(role)),
    ] {
        ontology.add_axiom(axiom);
    }

    assert!(!el::classify_supported(&ontology));
    assert_eq!(
        shif::shif_horn_fraction(&ontology),
        (ontology.axioms().count(), ontology.axioms().count())
    );
    let expected = ClassHierarchy {
        concepts: vec![a, b, impossible],
        direct_subsumptions: BTreeSet::from([(a, b)]),
        unsatisfiable: BTreeSet::from([impossible]),
        equivalence_classes: Vec::new(),
    };
    assert_hierarchy_eq(&shif::classify(&ontology).unwrap(), &expected);
    assert_hierarchy_eq(
        &sroiq_tableau::classify_with_algo(&ontology, sroiq_tableau::ClassifyAlgo::Matrix).unwrap(),
        &expected,
    );
    assert_hierarchy_eq(&sroiq_tableau::classify(&ontology).unwrap(), &expected);

    let session = ReasonerSession::from_ontology(ontology).unwrap();
    assert_hierarchy_eq(&session.classify().unwrap(), &expected);
}

#[test]
fn coupled_shif_projects_private_horn_and_residue_intermediates() {
    let _guard = PROFILE_TEST_LOCK.lock().unwrap();
    let mut ontology = Ontology::new();
    let a = ontology.interner_mut().intern_concept("A");
    let hidden_middle = ontology
        .interner_mut()
        .intern_private_concept("__sroiq:concept:middle");
    let b = ontology.interner_mut().intern_concept("B");
    let x = ontology.interner_mut().intern_concept("X");
    let hidden_left = ontology
        .interner_mut()
        .intern_private_concept("__sroiq:concept:left");
    let hidden_right = ontology
        .interner_mut()
        .intern_private_concept("__sroiq:concept:right");
    let w = ontology.interner_mut().intern_concept("W");
    for axiom in [
        sub(a, hidden_middle),
        sub(hidden_middle, b),
        Axiom::SubClassOf(
            Concept::Named(x),
            Concept::or([Concept::Named(hidden_left), Concept::Named(hidden_right)]),
        ),
        sub(hidden_left, w),
        sub(hidden_right, w),
    ] {
        ontology.add_axiom(axiom);
    }

    let (in_fragment, total) = shif::shif_horn_fraction(&ontology);
    assert!(in_fragment > 0 && in_fragment < total);
    assert!(shif::classify_coupled_opt(&ontology).unwrap().is_some());
    let expected = ClassHierarchy {
        concepts: vec![a, b, x, w],
        direct_subsumptions: BTreeSet::from([(a, b), (x, w)]),
        unsatisfiable: BTreeSet::new(),
        equivalence_classes: Vec::new(),
    };
    assert_hierarchy_eq(&shif::classify_coupled(&ontology).unwrap(), &expected);
    assert_hierarchy_eq(
        &sroiq_tableau::classify_with_algo(&ontology, sroiq_tableau::ClassifyAlgo::Matrix).unwrap(),
        &expected,
    );
    assert_hierarchy_eq(&sroiq_tableau::classify(&ontology).unwrap(), &expected);

    let session = ReasonerSession::from_ontology(ontology).unwrap();
    assert_hierarchy_eq(&session.classify().unwrap(), &expected);
}

#[test]
fn private_only_profile_signatures_have_empty_public_results() {
    let _guard = PROFILE_TEST_LOCK.lock().unwrap();
    let mut ontology = Ontology::new();
    let hidden = ontology
        .interner_mut()
        .intern_private_concept("__sroiq:concept:only");
    let individual = ontology.interner_mut().intern_individual("x");
    ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(hidden), individual));

    let shif_hierarchy = shif::classify(&ontology).unwrap();
    assert!(shif_hierarchy.concepts.is_empty());
    assert!(shif_hierarchy.direct_subsumptions.is_empty());
    assert!(shif_hierarchy.unsatisfiable.is_empty());
    assert!(shif_hierarchy.equivalence_classes.is_empty());

    for (hierarchy, realization) in [
        (
            rl::classify(&ontology).unwrap(),
            rl::realize(&ontology).unwrap(),
        ),
        (
            ql::classify(&ontology).unwrap(),
            ql::realize(&ontology).unwrap(),
        ),
    ] {
        assert!(hierarchy.concepts.is_empty());
        assert!(hierarchy.direct_subsumptions.is_empty());
        assert!(hierarchy.unsatisfiable.is_empty());
        assert!(hierarchy.equivalence_classes.is_empty());
        assert!(realization.assertions.is_empty());
    }
}
