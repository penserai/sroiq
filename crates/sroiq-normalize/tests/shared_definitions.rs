use sroiq_normalize::Definition;
use sroiq_normalize::definitions::{self, DefinitionLimits};
use sroiq_normalize::shared_definitions::{SharedDefinitionError, SharedDefinitionLimits, prepare};
use sroiq_syntax::{Axiom, AxiomId, Concept, ConceptName, IndividualName, Ontology, Role};
use std::collections::BTreeSet;
use std::sync::Arc;

fn diamond(depth: usize) -> (Arc<Ontology>, ConceptName, IndividualName) {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    let b = source.interner_mut().intern_concept("B");
    let r = Role::Atomic(source.interner_mut().intern_role("r"));
    let i = source.interner_mut().intern_individual("i");
    let mut previous = source.interner_mut().intern_concept("D0");
    source.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::Named(previous),
        Concept::and([Concept::Named(a), Concept::Named(b)]),
    ]));
    for k in 1..=depth {
        let next = source.interner_mut().intern_concept(&format!("D{k}"));
        source.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::Named(next),
            Concept::and([
                Concept::Named(previous),
                Concept::exists(r, Concept::Named(previous)),
            ]),
        ]));
        previous = next;
    }
    source.add_axiom(Axiom::ClassAssertion(Concept::Named(previous), i));
    (Arc::new(source), previous, i)
}

#[test]
fn forty_level_diamond_is_linear_and_lifts_the_exact_original_equations() {
    let (source, last, i) = diamond(40);
    assert!(definitions::prepare(&source, DefinitionLimits::default()).is_none());
    let prepared = prepare(
        source.clone(),
        SharedDefinitionLimits::default(),
        &mut || false,
    )
    .unwrap()
    .unwrap();
    let stats = prepared.plan.shared_stats().unwrap();
    assert_eq!(prepared.executable.len(), source.len());
    assert_eq!(prepared.executable.imports(), source.imports());
    assert_eq!(prepared.plan.len(), 41);
    assert!(stats.expression_nodes < 8 * 42, "{stats:?}");
    assert!(stats.expression_edges < 12 * 42, "{stats:?}");
    assert!(stats.origin_nodes < 4 * 42, "{stats:?}");
    assert_eq!(stats.expanded_compatibility_nodes, 0);
    let fact = AxiomId::from_raw((source.len() - 1) as u32);
    let all: BTreeSet<_> = source.axioms().map(|(id, _)| id).collect();
    assert_eq!(prepared.origins.lift([fact]), all);
    let overlay = prepared
        .plan
        .rewrite_batch(
            &[Axiom::ClassAssertion(Concept::not(Concept::Named(last)), i)],
            DefinitionLimits::default(),
        )
        .unwrap();
    assert_eq!(
        overlay[0].1,
        source
            .axioms()
            .map(|(id, _)| id)
            .filter(|id| *id != fact)
            .collect()
    );
}

#[test]
fn every_admission_failure_and_cancellation_leaves_the_source_unchanged() {
    let (source, _, _) = diamond(6);
    let original = source.axioms_slice().to_vec();
    let symbols = source.interner().concept_count();
    let mut failures = Vec::new();
    for field in 0..13 {
        let mut l = SharedDefinitionLimits::default();
        match field {
            0 => l.axioms = 0,
            1 => l.source_nodes = 0,
            2 => l.origin_nodes = 0,
            3 => l.origin_edges = 0,
            4 => l.wrappers = 0,
            5 => l.wrapper_edges = 0,
            6 => l.work = 0,
            7 => l.bytes = 0,
            8 => l.expression.nodes = 0,
            9 => l.expression.edges = 0,
            10 => l.expression.work = 0,
            11 => l.expression.depth = 0,
            12 => l.lift_work = 0,
            _ => unreachable!(),
        }
        failures.push(prepare(source.clone(), l, &mut || false).unwrap_err());
    }
    assert!(
        failures
            .iter()
            .all(|e| *e == SharedDefinitionError::Resource)
    );
    let mut total_calls = 0;
    prepare(
        source.clone(),
        SharedDefinitionLimits::default(),
        &mut || {
            total_calls += 1;
            false
        },
    )
    .unwrap();
    for stop in [0, 1, 10, total_calls / 3, total_calls / 2, total_calls - 1] {
        let mut calls = 0;
        assert_eq!(
            prepare(
                source.clone(),
                SharedDefinitionLimits::default(),
                &mut || {
                    calls += 1;
                    calls > stop
                }
            )
            .unwrap_err(),
            SharedDefinitionError::Cancelled
        );
        assert_eq!(source.axioms_slice(), &original);
        assert_eq!(source.interner().concept_count(), symbols);
        assert!(
            prepare(
                source.clone(),
                SharedDefinitionLimits::default(),
                &mut || false
            )
            .unwrap()
            .is_some()
        );
    }
}

/// Independent scalar semantics. This interpreter does not use the expression
/// arena, normalization, retained models or the proposed wrapper dictionary.
fn eval(c: &Concept, x: usize, n: usize, classes: &[u64], edges: u64) -> bool {
    let edge = |r: Role, x: usize, y: usize| match r {
        Role::Atomic(_) => edges & (1 << (x * n + y)) != 0,
        Role::Inverse(_) => edges & (1 << (y * n + x)) != 0,
        Role::Top => true,
    };
    match c {
        Concept::Top => true,
        Concept::Bottom => false,
        Concept::Named(a) => classes[a.as_u32() as usize] & (1 << x) != 0,
        Concept::Nominal(i) => x == i.as_u32() as usize,
        Concept::Not(c) => !eval(c, x, n, classes, edges),
        Concept::And(cs) => cs.iter().all(|c| eval(c, x, n, classes, edges)),
        Concept::Or(cs) => cs.iter().any(|c| eval(c, x, n, classes, edges)),
        Concept::Exists(r, c) => (0..n).any(|y| edge(*r, x, y) && eval(c, y, n, classes, edges)),
        Concept::Forall(r, c) => (0..n).all(|y| !edge(*r, x, y) || eval(c, y, n, classes, edges)),
        Concept::AtLeast(k, r, c) => {
            (0..n)
                .filter(|&y| edge(*r, x, y) && eval(c, y, n, classes, edges))
                .count()
                >= *k as usize
        }
        Concept::AtMost(k, r, c) => {
            (0..n)
                .filter(|&y| edge(*r, x, y) && eval(c, y, n, classes, edges))
                .count()
                <= *k as usize
        }
        Concept::HasSelf(r) => edge(*r, x, x),
        _ => panic!("unported data is tested as a typed miss"),
    }
}
fn shape(d: &Definition) -> Concept {
    match d {
        Definition::And(cs) => Concept::And(cs.clone()),
        Definition::Or(cs) => Concept::Or(cs.clone()),
        Definition::Exists(r, c) => Concept::exists(*r, c.clone()),
        Definition::Forall(r, c) => Concept::forall(*r, c.clone()),
        Definition::AtLeast(k, r, c) => Concept::at_least(*k, *r, c.clone()),
        Definition::AtMost(k, r, c) => Concept::at_most(*k, *r, c.clone()),
        _ => panic!("unexpected wrapper kind"),
    }
}
fn holds(a: &Axiom, n: usize, classes: &[u64], edges: u64) -> bool {
    match a {
        Axiom::SubClassOf(a, b) => {
            (0..n).all(|x| !eval(a, x, n, classes, edges) || eval(b, x, n, classes, edges))
        }
        Axiom::EquivalentClasses(cs) => (0..n).all(|x| {
            cs.windows(2)
                .all(|p| eval(&p[0], x, n, classes, edges) == eval(&p[1], x, n, classes, edges))
        }),
        Axiom::ClassAssertion(c, i) => eval(c, i.as_u32() as usize, n, classes, edges),
        _ => panic!("fixture axiom"),
    }
}

#[test]
fn all_one_and_two_object_interpretations_extend_and_project_for_every_object_constructor() {
    let mut source = Ontology::new();
    let [a, b, d] = ["A", "B", "D"].map(|s| source.interner_mut().intern_concept(s));
    let r = Role::Atomic(source.interner_mut().intern_role("r"));
    let i = source.interner_mut().intern_individual("i");
    let ab = Concept::and([Concept::Named(a), Concept::not(Concept::Named(b))]);
    let cases = vec![
        Concept::Top,
        Concept::Bottom,
        ab.clone(),
        Concept::not(ab.clone()),
        Concept::Or(vec![]),
        Concept::And(vec![]),
        Concept::nominal(i),
        Concept::not(Concept::nominal(i)),
        Concept::exists(r, ab.clone()),
        Concept::not(Concept::exists(r, ab.clone())),
        Concept::forall(r.invert(), ab.clone()),
        Concept::not(Concept::forall(r, ab.clone())),
        Concept::at_least(0, r, ab.clone()),
        Concept::at_least(2, r, ab.clone()),
        Concept::at_most(1, r.invert(), ab.clone()),
        Concept::not(Concept::at_most(1, r, ab.clone())),
        Concept::has_self(r),
        Concept::not(Concept::has_self(r)),
        Concept::forall(Role::Top, ab),
    ];
    for expression in cases {
        let mut source = source.clone();
        source.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::Named(d),
            expression.clone(),
        ]));
        source.add_axiom(Axiom::SubClassOf(Concept::Named(d), Concept::Named(a)));
        source.add_axiom(Axiom::ClassAssertion(Concept::Named(d), i));
        let source = Arc::new(source);
        let p = prepare(
            source.clone(),
            SharedDefinitionLimits::default(),
            &mut || false,
        )
        .unwrap()
        .unwrap();
        for n in 1..=2 {
            for aa in 0..(1u64 << n) {
                for bb in 0..(1u64 << n) {
                    for edges in 0..(1u64 << (n * n)) {
                        let mut classes = vec![0; p.executable.interner().concept_count()];
                        classes[a.as_u32() as usize] = aa;
                        classes[b.as_u32() as usize] = bb;
                        for (&name, definition) in &p.structural_definitions {
                            let c = shape(definition);
                            classes[name.as_u32() as usize] = (0..n)
                                .filter(|&x| eval(&c, x, n, &classes, edges))
                                .fold(0, |row, x| row | (1 << x));
                        }
                        classes[d.as_u32() as usize] = (0..n)
                            .filter(|&x| eval(&expression, x, n, &classes, edges))
                            .fold(0, |row, x| row | (1 << x));
                        let original = source.axioms().all(|(_, ax)| holds(ax, n, &classes, edges));
                        let lowered = p
                            .executable
                            .axioms()
                            .all(|(_, ax)| holds(ax, n, &classes, edges));
                        assert_eq!(
                            original, lowered,
                            "{expression:?}, n={n}, a={aa}, b={bb}, r={edges}"
                        );
                        for query in [
                            expression.clone(),
                            Concept::not(Concept::Named(d)),
                            Concept::Named(d),
                        ] {
                            let rewritten = p
                                .plan
                                .rewrite_batch(
                                    &[Axiom::ClassAssertion(query.clone(), i)],
                                    DefinitionLimits::default(),
                                )
                                .unwrap();
                            let Axiom::ClassAssertion(c, _) = &rewritten[0].0 else {
                                unreachable!()
                            };
                            assert_eq!(
                                eval(&query, 0, n, &classes, edges),
                                eval(c, 0, n, &classes, edges)
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn equal_syntax_keeps_distinct_equation_origins_and_cyclic_sccs_remain_constraints() {
    let mut source = Ontology::new();
    let [a, d, e, cycle] =
        ["A", "D", "E", "Cycle"].map(|name| source.interner_mut().intern_concept(name));
    let [i, j] = ["i", "j"].map(|name| source.interner_mut().intern_individual(name));
    let d_eq = source.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::Named(d),
        Concept::Named(a),
    ]));
    let e_eq = source.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::Named(e),
        Concept::Named(a),
    ]));
    let df = source.add_axiom(Axiom::ClassAssertion(Concept::Named(d), i));
    let ef = source.add_axiom(Axiom::ClassAssertion(Concept::Named(e), j));
    let recursive = source.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::Named(cycle),
        Concept::Or(vec![Concept::Named(cycle), Concept::Named(a)]),
    ]));
    let p = prepare(
        Arc::new(source.clone()),
        SharedDefinitionLimits::default(),
        &mut || false,
    )
    .unwrap()
    .unwrap();
    assert_eq!(p.plan.len(), 2);
    let Some(Axiom::EquivalentClasses(parts)) = p.executable.axiom(recursive) else {
        panic!("recursive equation was removed")
    };
    assert_eq!(parts[0], Concept::Named(cycle));
    let Concept::Or(terms) = &parts[1] else {
        panic!("recursive constraint changed")
    };
    assert_eq!(
        terms
            .iter()
            .map(|c| c.as_named().unwrap())
            .collect::<BTreeSet<_>>(),
        BTreeSet::from([a, cycle])
    );
    assert_eq!(p.origins.lift([recursive]), BTreeSet::from([recursive]));
    assert_eq!(p.origins.lift([df]), BTreeSet::from([d_eq, df]));
    assert_eq!(p.origins.lift([ef]), BTreeSet::from([e_eq, ef]));
    assert_eq!(
        p.origins.lift([df, ef]),
        BTreeSet::from([d_eq, e_eq, df, ef])
    );
}

#[test]
fn prepared_definitions_reserve_absorbed_key_slots_before_complement_wrappers() {
    use sroiq_normalize::{AbsorptionPass, Clausifier};
    let mut source = Ontology::new();
    let [a, b] = ["A", "B"].map(|label| source.interner_mut().intern_concept(label));
    let r = Role::Atomic(source.interner_mut().intern_role("r"));
    let expression = Concept::forall(r, Concept::Named(a));
    let wrapper = source
        .interner_mut()
        .intern_structural_concept(&expression, "prepared");
    source.add_axiom(Axiom::HasKey(
        Concept::and([Concept::Named(a), Concept::Named(b)]),
        vec![r],
        vec![],
    ));
    let absorption = AbsorptionPass::extract(&source);
    assert_eq!(absorption.key_class_definitions.len(), 1);
    let mut definitions = sroiq_syntax::FxMap::default();
    definitions.insert(wrapper, Definition::Forall(r, Concept::Named(a)));
    let (compiled, _) =
        Clausifier::clausify_with_prepared_definitions_ref(&source, Some(&absorption), definitions);
    let (_, key, _, _) = &absorption.key_class_definitions[0];
    assert!(compiled.interner.is_private_concept(*key));
    assert!(compiled.normalization_error.is_none());
    assert_eq!(
        compiled.definitions.get(&wrapper),
        Some(&Definition::Forall(r, Concept::Named(a)))
    );
}

#[test]
fn adaptive_preparation_uses_small_expansions_and_keeps_large_graphs_shared() {
    let (small, _, _) = diamond(3);
    let direct = definitions::prepare(&small, DefinitionLimits::default()).unwrap();
    let adaptive =
        definitions::prepare_adaptive_owned(small.clone(), DefinitionLimits::default()).unwrap();
    assert!(adaptive.plan.shared_stats().is_none());
    assert_eq!(
        adaptive.executable.axioms_slice(),
        direct.executable.axioms_slice()
    );
    assert_eq!(
        adaptive.executable.interner().concept_count(),
        small.interner().concept_count()
    );
    for (id, _) in small.axioms() {
        assert_eq!(adaptive.origins.lift([id]), direct.origins.lift([id]));
    }
    let (large, last, individual) = diamond(40);
    let adaptive =
        definitions::prepare_adaptive_owned(large.clone(), DefinitionLimits::default()).unwrap();
    let stats = adaptive.plan.shared_stats().unwrap();
    assert!(stats.expression_nodes < 8 * 42);
    let overlay = adaptive
        .plan
        .rewrite_batch(
            &[Axiom::ClassAssertion(
                Concept::not(Concept::Named(last)),
                individual,
            )],
            DefinitionLimits::default(),
        )
        .unwrap();
    assert_eq!(overlay[0].1.len(), 41);
    // Caller limits cannot be enlarged by the adaptive probe.
    assert!(
        definitions::prepare_adaptive_owned(
            large,
            DefinitionLimits {
                max_nodes: 0,
                max_depth: 0
            }
        )
        .is_none()
    );
}

#[test]
fn source_symbol_string_bytes_are_admitted_before_interner_clones() {
    for kind in 0..3 {
        let (source, _, _) = diamond(2);
        let mut source = (*source).clone();
        let iri = "urn:long:".to_owned() + &"x".repeat(8_192);
        match kind {
            0 => {
                source.interner_mut().intern_concept(&iri);
            }
            1 => {
                source.interner_mut().intern_role(&iri);
            }
            _ => {
                source.interner_mut().intern_individual(&iri);
            }
        }
        let limits = SharedDefinitionLimits {
            bytes: 8_192,
            ..SharedDefinitionLimits::default()
        };
        let source = Arc::new(source);
        assert_eq!(
            prepare(source.clone(), limits, &mut || false).unwrap_err(),
            SharedDefinitionError::Resource
        );
        assert!(source.interner().get_concept("A").is_some());
    }
}

#[test]
fn adaptive_preparation_keeps_deep_universal_fillers_shared() {
    for (depth, expected_shared) in [(4, false), (5, true), (8, true)] {
        let mut source = Ontology::new();
        let [a, b] = ["A", "B"].map(|name| source.interner_mut().intern_concept(name));
        let r = sroiq_syntax::Role::Atomic(source.interner_mut().intern_role("r"));
        let i = source.interner_mut().intern_individual("i");
        let mut previous = source.interner_mut().intern_concept("D0");
        source.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::Named(previous),
            Concept::and([Concept::Named(a), Concept::Named(b)]),
        ]));
        for level in 1..=depth {
            let next = source.interner_mut().intern_concept(&format!("D{level}"));
            source.add_axiom(Axiom::EquivalentClasses(vec![
                Concept::Named(next),
                Concept::and([
                    Concept::forall(r, Concept::Named(previous)),
                    Concept::exists(r, Concept::Named(previous)),
                ]),
            ]));
            previous = next;
        }
        source.add_axiom(Axiom::ClassAssertion(Concept::Named(previous), i));
        let source = Arc::new(source);
        // Even depth eight fits the old eager size/depth limits. Routing is
        // therefore sensitive to quantified shape, not merely failed cloning.
        assert!(
            definitions::prepare(
                &source,
                DefinitionLimits {
                    max_nodes: 65_536,
                    max_depth: 64,
                }
            )
            .is_some()
        );
        let prepared =
            definitions::prepare_adaptive_owned(source, DefinitionLimits::default()).unwrap();
        assert_eq!(
            prepared.plan.shared_stats().is_some(),
            expected_shared,
            "depth {depth}"
        );
    }
}
