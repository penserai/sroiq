//! A nominal cover plus explicit distinctness fixes the complete domain at one
//! or two objects. Exhaustive scalar interpretations are therefore a complete
//! oracle for these sources; finite UNSAT is not generalized to arbitrary OWL.
use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::{CompiledOntology, DefinitionPreparation, ForallMode, ReasonerSession};
use std::sync::Arc;

fn eval(c: &Concept, x: usize, n: usize, rows: &[u64; 3], edges: u64) -> bool {
    let edge = |r: Role, x: usize, y: usize| match r {
        Role::Atomic(_) => edges & (1 << (x * n + y)) != 0,
        Role::Inverse(_) => edges & (1 << (y * n + x)) != 0,
        Role::Top => true,
    };
    match c {
        Concept::Top => true,
        Concept::Bottom => false,
        Concept::Named(c) => rows[c.as_u32() as usize] & (1 << x) != 0,
        Concept::Not(c) => !eval(c, x, n, rows, edges),
        Concept::And(cs) => cs.iter().all(|c| eval(c, x, n, rows, edges)),
        Concept::Or(cs) => cs.iter().any(|c| eval(c, x, n, rows, edges)),
        Concept::Exists(r, c) => (0..n).any(|y| edge(*r, x, y) && eval(c, y, n, rows, edges)),
        Concept::Forall(r, c) => (0..n).all(|y| !edge(*r, x, y) || eval(c, y, n, rows, edges)),
        Concept::HasSelf(r) => edge(*r, x, x),
        Concept::Nominal(i) => x == i.as_u32() as usize,
        _ => panic!("fixture constructor"),
    }
}

#[test]
fn complete_closed_domain_query_oracle_exercises_the_lowered_tableau_in_both_modes() {
    let mut checks = 0usize;
    for n in 1..=2 {
        let mut skeleton = Ontology::new();
        let [a, b, d] = ["A", "B", "D"].map(|s| skeleton.interner_mut().intern_concept(s));
        let r = Role::Atomic(skeleton.interner_mut().intern_role("r"));
        let individuals: Vec<_> = (0..n)
            .map(|i| skeleton.interner_mut().intern_individual(&format!("i{i}")))
            .collect();
        skeleton.add_axiom(Axiom::SubClassOf(
            Concept::Top,
            Concept::or(individuals.iter().copied().map(Concept::Nominal)),
        ));
        if n == 2 {
            skeleton.add_axiom(Axiom::DifferentIndividuals(individuals.clone()));
        }
        let expressions = vec![
            Concept::forall(r, Concept::Named(a)),
            Concept::forall(r, Concept::and([Concept::Named(a), Concept::Named(b)])),
            Concept::exists(r, Concept::Named(a)),
            Concept::exists(
                r,
                Concept::or([Concept::Named(a), Concept::not(Concept::Named(b))]),
            ),
            Concept::not(Concept::forall(r.invert(), Concept::Named(a))),
            Concept::and([
                Concept::forall(r, Concept::Named(a)),
                Concept::not(Concept::Named(b)),
            ]),
            Concept::or([Concept::forall(r, Concept::Named(a)), Concept::Named(b)]),
            Concept::not(Concept::exists(r, Concept::not(Concept::Named(a)))),
            Concept::and([
                Concept::exists(r, Concept::Named(a)),
                Concept::forall(r, Concept::Named(b)),
            ]),
            Concept::has_self(r),
            Concept::Nominal(individuals[0]),
            Concept::not(Concept::Nominal(individuals[0])),
        ];
        for expression in expressions {
            let mut source = skeleton.clone();
            source.add_axiom(Axiom::EquivalentClasses(vec![
                Concept::Named(d),
                expression.clone(),
            ]));
            source.add_axiom(Axiom::SubClassOf(Concept::Named(d), Concept::Named(b)));
            source.add_axiom(Axiom::SubClassOf(
                Concept::forall(r, Concept::Named(b)),
                Concept::Named(d),
            ));
            let mut models = Vec::new();
            for aa in 0..(1u64 << n) {
                for bb in 0..(1u64 << n) {
                    for edges in 0..(1u64 << (n * n)) {
                        let mut rows = [aa, bb, 0];
                        rows[2] = (0..n)
                            .filter(|&x| eval(&expression, x, n, &rows, edges))
                            .fold(0, |row, x| row | (1 << x));
                        if (0..n).all(|x| {
                            (!eval(&Concept::Named(d), x, n, &rows, edges)
                                || eval(&Concept::Named(b), x, n, &rows, edges))
                                && (!eval(
                                    &Concept::forall(r, Concept::Named(b)),
                                    x,
                                    n,
                                    &rows,
                                    edges,
                                ) || eval(&Concept::Named(d), x, n, &rows, edges))
                        }) {
                            models.push((rows, edges));
                        }
                    }
                }
            }
            assert!(
                !models.is_empty(),
                "control must be satisfiable: {expression:?}"
            );
            for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
                for policy in [
                    DefinitionPreparation::Adaptive,
                    DefinitionPreparation::Original,
                    DefinitionPreparation::BoundedExpansion,
                    DefinitionPreparation::Shared,
                ] {
                    let compiled = Arc::new(
                        CompiledOntology::compile_with_definition_preparation(
                            source.clone(),
                            policy,
                        )
                        .unwrap(),
                    );
                    if policy == DefinitionPreparation::Shared {
                        assert!(compiled.definition_plan.shared_stats().is_some());
                    }
                    let session = ReasonerSession::from_compiled(compiled)
                        .with_forall_mode(mode)
                        .with_finite_models(false)
                        .with_conditioned_models(false)
                        .with_countermodel_reuse(false)
                        .with_positive_implications(false)
                        .with_population_reasoning(false);
                    for (x, &individual) in individuals.iter().enumerate() {
                        for c in [
                            Concept::Named(a),
                            Concept::Named(b),
                            Concept::Named(d),
                            Concept::not(Concept::Named(d)),
                            expression.clone(),
                        ] {
                            let expected = models
                                .iter()
                                .all(|(rows, edges)| eval(&c, x, n, rows, *edges));
                            assert_eq!(
                                session.is_instance_of(individual, &c).unwrap(),
                                expected,
                                "n={n}, {expression:?}, query={c:?}, object={x}, {mode:?}, {policy:?}"
                            );
                            checks += 1;
                        }
                    }
                }
            }
        }
    }
    assert_eq!(checks, 1440);
}

#[test]
fn deep_universal_definitions_complete_classification_and_realization_in_both_modes() {
    let mut source = Ontology::new();
    let [a, b] = ["A", "B"].map(|name| source.interner_mut().intern_concept(name));
    let r = Role::Atomic(source.interner_mut().intern_role("r"));
    let i = source.interner_mut().intern_individual("i");
    let names: Vec<_> = (0..=8)
        .map(|level| source.interner_mut().intern_concept(&format!("D{level}")))
        .collect();
    source.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::Named(names[0]),
        Concept::and([Concept::Named(a), Concept::Named(b)]),
    ]));
    for pair in names.windows(2) {
        source.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::Named(pair[1]),
            Concept::and([
                Concept::forall(r, Concept::Named(pair[0])),
                Concept::exists(r, Concept::Named(pair[0])),
            ]),
        ]));
    }
    source.add_axiom(Axiom::ClassAssertion(Concept::Named(names[8]), i));
    source.add_axiom(Axiom::ObjectPropertyAssertion(r, i, i));
    for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
        let original = Arc::new(
            CompiledOntology::compile_with_definition_preparation(
                source.clone(),
                DefinitionPreparation::Original,
            )
            .unwrap(),
        );
        let adaptive = Arc::new(
            CompiledOntology::compile_with_definition_preparation(
                source.clone(),
                DefinitionPreparation::Adaptive,
            )
            .unwrap(),
        );
        assert!(adaptive.definition_plan.shared_stats().is_some());
        let original = ReasonerSession::from_compiled(original).with_forall_mode(mode);
        let adaptive = ReasonerSession::from_compiled(adaptive).with_forall_mode(mode);
        let expected = original.classify().unwrap();
        let actual = adaptive.classify().unwrap();
        assert_eq!(actual.concepts, expected.concepts);
        assert_eq!(actual.direct_subsumptions, expected.direct_subsumptions);
        assert_eq!(actual.equivalence_classes, expected.equivalence_classes);
        assert_eq!(actual.unsatisfiable, expected.unsatisfiable);
        let expected: std::collections::BTreeSet<_> =
            original.realize().unwrap().assertions.into_iter().collect();
        let actual: std::collections::BTreeSet<_> =
            adaptive.realize().unwrap().assertions.into_iter().collect();
        assert_eq!(actual, expected);
        for name in &names {
            assert!(
                actual.contains(&(*name, i)),
                "missing source-named direct type"
            );
        }
    }
}
