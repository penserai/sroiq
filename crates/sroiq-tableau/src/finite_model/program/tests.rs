use super::*;
use sroiq_syntax::{Axiom, ConceptName, IndividualName, Role};

fn limits() -> CandidateLimits {
    CandidateLimits {
        time: std::time::Duration::from_secs(10),
        ..CandidateLimits::default()
    }
}
fn fixture() -> (Arc<Ontology>, ConceptName, ConceptName, IndividualName) {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:A");
    let b = o.interner_mut().intern_concept("urn:B");
    let i = o.interner_mut().intern_individual("urn:i");
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(a), i));
    (Arc::new(o), a, b, i)
}

#[test]
fn independent_scalar_exhaustive_named_overlays() {
    // Every Boolean interpretation over two distinct named objects. This
    // oracle does not call the encoder, evaluator, arena or normalizer.
    for truth_mask in 0u8..16 {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("urn:A");
        let b = o.interner_mut().intern_concept("urn:B");
        let i = o.interner_mut().intern_individual("urn:i");
        let j = o.interner_mut().intern_individual("urn:j");
        o.add_axiom(Axiom::DifferentIndividuals(vec![i, j]));
        let truth = |c: usize, x: usize| truth_mask & (1 << (c * 2 + x)) != 0;
        for (c, name) in [a, b].into_iter().enumerate() {
            for (x, individual) in [i, j].into_iter().enumerate() {
                let expression = Concept::Named(name);
                o.add_axiom(Axiom::ClassAssertion(
                    if truth(c, x) {
                        expression
                    } else {
                        Concept::not(expression)
                    },
                    individual,
                ));
            }
        }
        let source = Arc::new(o);
        let program = PreparedCandidate::prepare(Arc::clone(&source), &limits(), None).unwrap();
        let concepts = [
            Concept::Top,
            Concept::Bottom,
            Concept::Named(a),
            Concept::Named(b),
        ];
        let scalar = |c: usize, x: usize| match c {
            0 => true,
            1 => false,
            _ => truth(c - 2, x),
        };
        for (c, expression) in concepts.iter().enumerate() {
            let result = program.find_witness(
                &source,
                ModelQuery::Satisfiable(expression),
                &limits(),
                None,
            );
            assert_eq!(result.is_ok(), (0..2).any(|x| scalar(c, x)));
            if let Err(miss) = result {
                assert_eq!(miss, CandidateMiss::BoundedUnsat);
            }
            for (x, individual) in [i, j].into_iter().enumerate() {
                assert_eq!(
                    program
                        .find_witness(
                            &source,
                            ModelQuery::NotInstance(individual, expression),
                            &limits(),
                            None
                        )
                        .is_ok(),
                    !scalar(c, x)
                );
            }
            for (d, sup) in concepts.iter().enumerate() {
                let result = program.find_witness(
                    &source,
                    ModelQuery::NotSubsumed(expression, sup),
                    &limits(),
                    None,
                );
                assert_eq!(
                    result.is_ok(),
                    (0..2).any(|x| scalar(c, x) && !scalar(d, x))
                );
            }
        }
    }
}

#[test]
fn individual_free_scalar_queries_pin_an_exact_witness_without_copying_the_base() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:A");
    let b = o.interner_mut().intern_concept("urn:B");
    let c = o.interner_mut().intern_concept("urn:C");
    let r = o.interner_mut().intern_role("urn:r");
    o.add_axiom(Axiom::SubClassOf(
        Concept::Named(a),
        Concept::exists(Role::Atomic(r), Concept::Named(b)),
    ));
    o.add_axiom(Axiom::DisjointClasses(vec![
        Concept::Named(b),
        Concept::Named(c),
    ]));
    let source = Arc::new(o);
    let l = limits();
    let program = Arc::new(
        PreparedCandidate::prepare_with_fresh_objects(Arc::clone(&source), 2, &l, None).unwrap(),
    );
    let pool = super::super::native::NativePool::default();
    pool.install(0, Some(Arc::clone(&program)));
    let concepts = [
        Concept::Top,
        Concept::Bottom,
        Concept::Named(a),
        Concept::Named(b),
        Concept::Named(c),
    ];
    for sub in &concepts {
        for sup in &concepts {
            let query = ModelQuery::NotSubsumed(sub, sup);
            let direct_budget = Budget::new(&l, None);
            let direct = program.witness_with_budget(&source, query, &direct_budget);
            // The retained query uses the complete existential disjunction.
            // Agreement checks the object-zero symmetry break independently
            // of the scalar overlay implementation.
            let complete = pool.witness(0, &program, &source, query, &Budget::new(&l, None));
            assert_eq!(direct.is_ok(), complete.is_ok(), "query={query:?}");
            if let Ok(witness) = direct {
                assert_eq!(witness.object(), 0, "query={query:?}");
            }
            assert_eq!(direct_budget.copied_cnf_bytes.get(), 0);
        }
    }
}

#[test]
fn declared_only_classes_builtins_and_opposite_queries_do_not_leak() {
    let (source, a, b, i) = fixture();
    let program = PreparedCandidate::prepare(Arc::clone(&source), &limits(), None).unwrap();
    for _ in 0..3 {
        let witness = program
            .find_witness(
                &source,
                ModelQuery::Satisfiable(&Concept::Named(b)),
                &limits(),
                None,
            )
            .unwrap();
        assert!(witness.model().interpretation().classes[b.as_u32() as usize][witness.object()]);
        let denial = program
            .find_witness(
                &source,
                ModelQuery::NotInstance(i, &Concept::Named(b)),
                &limits(),
                None,
            )
            .unwrap();
        assert!(!denial.model().interpretation().classes[b.as_u32() as usize][denial.object()]);
        assert!(matches!(
            program.find_witness(
                &source,
                ModelQuery::NotInstance(i, &Concept::Named(a)),
                &limits(),
                None
            ),
            Err(CandidateMiss::BoundedUnsat)
        ));
    }
    let mut o = Ontology::new();
    let thing = o
        .interner_mut()
        .intern_concept("http://www.w3.org/2002/07/owl#Thing");
    let nothing = o
        .interner_mut()
        .intern_concept("http://www.w3.org/2002/07/owl#Nothing");
    let source = Arc::new(o);
    let program = PreparedCandidate::prepare(Arc::clone(&source), &limits(), None).unwrap();
    assert!(
        program
            .find_witness(
                &source,
                ModelQuery::Satisfiable(&Concept::Named(thing)),
                &limits(),
                None
            )
            .is_ok()
    );
    assert!(matches!(
        program.find_witness(
            &source,
            ModelQuery::Satisfiable(&Concept::Named(nothing)),
            &limits(),
            None
        ),
        Err(CandidateMiss::BoundedUnsat)
    ));
}

#[test]
fn complete_source_semantics_aliases_inverse_self_vacuity_and_counts() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:A");
    let b = o.interner_mut().intern_concept("urn:B");
    let i = o.interner_mut().intern_individual("urn:i");
    let alias = o.interner_mut().intern_individual("urn:alias");
    let j = o.interner_mut().intern_individual("urn:j");
    let r = Role::Atomic(o.interner_mut().intern_role("urn:r"));
    o.extend_axioms([
        Axiom::SameIndividual(vec![i, alias]),
        Axiom::DifferentIndividuals(vec![i, j]),
        Axiom::ObjectPropertyAssertion(r, i, j),
        Axiom::ObjectPropertyAssertion(r, j, j),
        Axiom::EquivalentClasses(vec![Concept::Named(a), Concept::Nominal(i)]),
        Axiom::EquivalentClasses(vec![Concept::Named(b), Concept::HasSelf(r)]),
        Axiom::ClassAssertion(Concept::at_least(1, r.invert(), Concept::Nominal(alias)), j),
        Axiom::ClassAssertion(Concept::at_most(1, r, Concept::Nominal(j)), i),
        Axiom::ClassAssertion(Concept::forall(r.invert(), Concept::Bottom), i),
    ]);
    let source = Arc::new(o);
    let program = PreparedCandidate::prepare(Arc::clone(&source), &limits(), None).unwrap();
    let witness = program
        .find_witness(
            &source,
            ModelQuery::NotSubsumed(&Concept::Named(a), &Concept::Named(b)),
            &limits(),
            None,
        )
        .unwrap();
    let m = witness.model().interpretation();
    assert_eq!(m.objects, 2);
    assert_eq!(
        m.individuals[i.as_u32() as usize],
        m.individuals[alias.as_u32() as usize]
    );
    assert!(m.classes[a.as_u32() as usize][witness.object()]);
    assert!(!m.classes[b.as_u32() as usize][witness.object()]);
    assert!(
        program
            .find_witness(
                &source,
                ModelQuery::NotInstance(alias, &Concept::Named(b)),
                &limits(),
                None
            )
            .is_ok()
    );
}

#[test]
fn foreign_source_unsupported_limits_cancellation_and_small_domain_are_misses() {
    let (source, a, _, _) = fixture();
    let program = PreparedCandidate::prepare(Arc::clone(&source), &limits(), None).unwrap();
    let replacement = Arc::new((*source).clone());
    assert!(matches!(
        program.find_model(&replacement, &limits(), None),
        Err(CandidateMiss::Rejected)
    ));
    assert!(matches!(
        program.find_witness(
            &source,
            ModelQuery::Satisfiable(&Concept::not(Concept::Named(a))),
            &limits(),
            None
        ),
        Err(CandidateMiss::Unsupported)
    ));
    let cancelled = CancellationToken::new();
    cancelled.cancel();
    assert!(matches!(
        program.find_model(&source, &limits(), Some(&cancelled)),
        Err(CandidateMiss::Cancelled)
    ));
    for limits in [
        CandidateLimits {
            operations: 0,
            ..limits()
        },
        CandidateLimits {
            rust_bytes: 0,
            ..limits()
        },
        CandidateLimits {
            variables: 0,
            ..limits()
        },
        CandidateLimits {
            sat_bytes: 0,
            ..limits()
        },
    ] {
        assert!(matches!(
            program.find_model(&source, &limits, None),
            Err(CandidateMiss::Budget)
        ));
    }
    assert!(program.find_model(&source, &limits(), None).is_ok());
    let mut o = Ontology::new();
    let c = o.interner_mut().intern_concept("urn:RequiresTwo");
    let r = Role::Atomic(o.interner_mut().intern_role("urn:r"));
    o.add_axiom(Axiom::SubClassOf(
        Concept::Named(c),
        Concept::at_least(2, r, Concept::Top),
    ));
    let source = Arc::new(o);
    let program = PreparedCandidate::prepare(Arc::clone(&source), &limits(), None).unwrap();
    assert!(matches!(
        program.find_witness(
            &source,
            ModelQuery::Satisfiable(&Concept::Named(c)),
            &limits(),
            None
        ),
        Err(CandidateMiss::BoundedUnsat)
    ));
}

#[test]
fn corrupted_cnf_and_query_violating_source_model_are_rejected() {
    let (source, a, _, i) = fixture();
    let mut program = PreparedCandidate::prepare(Arc::clone(&source), &limits(), None).unwrap();
    let original = std::mem::replace(&mut program.data.cnf.flat, vec![1, 0]);
    // Remove the source assertion. The solver may satisfy the denial, but the
    // ORIGINAL source evaluator must reject that reconstructed proposal.
    assert!(matches!(
        program.find_witness(
            &source,
            ModelQuery::NotInstance(i, &Concept::Named(a)),
            &limits(),
            None
        ),
        Err(CandidateMiss::Rejected)
    ));
    program.data.cnf.flat = original;
    program.data.cnf.flat.push(i32::MIN);
    program.data.cnf.flat.push(0);
    assert!(matches!(
        program.find_model(&source, &limits(), None),
        Err(CandidateMiss::Rejected)
    ));
}

#[test]
fn fresh_carriers_do_not_create_names_reflexivity_or_negative_verdicts() {
    let mut o = Ontology::new();
    let root = o.interner_mut().intern_concept("urn:Root");
    let other = o.interner_mut().intern_concept("urn:Other");
    let i = o.interner_mut().intern_individual("urn:i");
    let r = Role::Atomic(o.interner_mut().intern_role("urn:r"));
    o.extend_axioms([
        Axiom::ClassAssertion(Concept::Named(root), i),
        Axiom::IrreflexiveObjectProperty(r),
    ]);
    let source = Arc::new(o);
    let base = PreparedCandidate::prepare(Arc::clone(&source), &limits(), None).unwrap();
    let other = Concept::Named(other);
    let root = Concept::Named(root);
    let query = ModelQuery::NotSubsumed(&other, &root);
    assert!(matches!(
        base.find_witness(&source, query, &limits(), None),
        Err(CandidateMiss::BoundedUnsat)
    ));
    let extended =
        PreparedCandidate::prepare_with_fresh_objects(Arc::clone(&source), 1, &limits(), None)
            .unwrap();
    let witness = extended
        .find_witness(&source, query, &limits(), None)
        .unwrap();
    assert_eq!(witness.model().interpretation().objects, 2);
    assert_eq!(witness.model().interpretation().individuals.len(), 1);
    assert!(
        !witness.model().interpretation().roles[r.name().unwrap().as_u32() as usize]
            .contains(&(witness.object(), witness.object()))
    );
    assert_eq!(source.interner().individual_count(), 1);
    assert!(matches!(
        PreparedCandidate::prepare_with_fresh_objects(
            Arc::clone(&source),
            usize::MAX,
            &limits(),
            None
        ),
        Err(CandidateMiss::Budget)
    ));
    let mut o = Ontology::new();
    let c = o.interner_mut().intern_concept("urn:RequiresTwo");
    let r = Role::Atomic(o.interner_mut().intern_role("urn:r"));
    o.add_axiom(Axiom::SubClassOf(
        Concept::Named(c),
        Concept::at_least(2, r, Concept::Top),
    ));
    let source = Arc::new(o);
    let extended =
        PreparedCandidate::prepare_with_fresh_objects(Arc::clone(&source), 1, &limits(), None)
            .unwrap();
    assert!(
        extended
            .find_witness(
                &source,
                ModelQuery::Satisfiable(&Concept::Named(c)),
                &limits(),
                None
            )
            .is_ok()
    );
}

#[test]
fn signed_equivalence_reduction_preserves_queries_and_role_reconstruction() {
    let mut ontology = Ontology::new();
    let a = Concept::Named(ontology.interner_mut().intern_concept("urn:A"));
    let b = Concept::Named(ontology.interner_mut().intern_concept("urn:B"));
    let c = Concept::Named(ontology.interner_mut().intern_concept("urn:C"));
    let d = Concept::Named(ontology.interner_mut().intern_concept("urn:D"));
    let r = Role::Atomic(ontology.interner_mut().intern_role("urn:r"));
    let s = Role::Atomic(ontology.interner_mut().intern_role("urn:s"));
    ontology.extend_axioms([
        Axiom::EquivalentClasses(vec![a.clone(), Concept::not(b.clone())]),
        Axiom::SubClassOf(b.clone(), c.clone()),
        Axiom::SubClassOf(c.clone(), d.clone()),
        Axiom::SubClassOf(d.clone(), b.clone()),
        Axiom::EquivalentObjectProperties(vec![r, s]),
        Axiom::SubClassOf(a.clone(), Concept::exists(r, b.clone())),
    ]);
    let source = Arc::new(ontology);
    let limits = limits();
    let original = PreparedCandidate::prepare_extended_with_budget(
        Arc::clone(&source),
        1,
        &Budget::new(&limits, None),
    )
    .unwrap();
    let reduced = original
        .reduce_equivalences_with_budget(&Budget::new(&limits, None))
        .unwrap();
    assert!(reduced.base_shape().0 < original.base_shape().0);
    for left in [&a, &b, &c, &d, &Concept::Top, &Concept::Bottom] {
        for right in [&a, &b, &c, &d, &Concept::Top, &Concept::Bottom] {
            let query = ModelQuery::NotSubsumed(left, right);
            let before = original.find_witness(&source, query, &limits, None);
            let after = reduced.find_witness(&source, query, &limits, None);
            match (before, after) {
                (Ok(_), Ok(witness)) => {
                    assert!(Arc::ptr_eq(witness.model().source(), &source));
                    let model = witness.model().interpretation();
                    assert_eq!(model.roles[0], model.roles[1]);
                    assert!(
                        !model.classes[0]
                            .iter()
                            .zip(&model.classes[1])
                            .any(|(a, b)| a == b)
                    );
                }
                (Err(CandidateMiss::BoundedUnsat), Err(CandidateMiss::BoundedUnsat)) => {}
                (before, after) => panic!("query {query:?}: {before:?} versus {after:?}"),
            }
        }
    }
}
