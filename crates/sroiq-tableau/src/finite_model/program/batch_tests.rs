use super::*;
use sroiq_syntax::{Axiom, ConceptName};

fn limits() -> CandidateLimits {
    CandidateLimits {
        time: std::time::Duration::from_secs(10),
        ..CandidateLimits::default()
    }
}

#[test]
fn exhaustive_batch_denials_match_scalar_one_and_two_object_truth_tables() {
    // Independent oracle: every Boolean assignment and every ordered pair of
    // denials, including constants and duplicates. Neither the encoder nor the
    // query evaluator computes the expected answer.
    for objects in 1..=2 {
        for mask in 0..(1usize << (2 * objects)) {
            let mut o = Ontology::new();
            let names = [
                o.interner_mut().intern_concept("urn:A"),
                o.interner_mut().intern_concept("urn:B"),
            ];
            let individuals: Vec<_> = (0..objects)
                .map(|i| o.interner_mut().intern_individual(&format!("urn:i{i}")))
                .collect();
            if objects == 2 {
                o.add_axiom(Axiom::DifferentIndividuals(individuals.clone()));
            }
            let truth = |c: usize, x: usize| mask & (1 << (c * objects + x)) != 0;
            for (c, &name) in names.iter().enumerate() {
                for (x, &individual) in individuals.iter().enumerate() {
                    let concept = Concept::Named(name);
                    o.add_axiom(Axiom::ClassAssertion(
                        if truth(c, x) {
                            concept
                        } else {
                            Concept::not(concept)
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
                Concept::Named(names[0]),
                Concept::Named(names[1]),
            ];
            let scalar = |c: usize, x: usize| match c {
                0 => true,
                1 => false,
                _ => truth(c - 2, x),
            };
            for first in 0..4 * objects {
                for second in 0..4 * objects {
                    let targets = [first, second];
                    let denials: Vec<_> = targets
                        .iter()
                        .map(|&k| (individuals[k % objects], concepts[k / objects].clone()))
                        .collect();
                    let allowed = targets.iter().all(|&k| !scalar(k / objects, k % objects));
                    let lim = limits();
                    let result = program.batch_model_with_budget(
                        &source,
                        &denials,
                        &Budget::new(&lim, None),
                    );
                    assert_eq!(
                        result.is_ok(),
                        allowed,
                        "objects={objects} mask={mask} targets={targets:?}"
                    );
                    match result {
                        Err(miss) => assert_eq!(miss, CandidateMiss::BoundedUnsat),
                        Ok(model) => {
                            let m = model.interpretation();
                            for &k in &targets {
                                if k / objects >= 2 {
                                    let x =
                                        m.individuals[individuals[k % objects].as_u32() as usize];
                                    assert!(
                                        !m.classes[names[k / objects - 2].as_u32() as usize][x]
                                    );
                                }
                            }
                            assert!(
                                validate::validate_model(
                                    &source,
                                    UncheckedModel::new(&source, m.into_owned()),
                                    &lim,
                                    None
                                )
                                .is_ok()
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn conflicting_joint_denials_do_not_decide_either_constituent() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:A");
    let b = o.interner_mut().intern_concept("urn:B");
    let i = o.interner_mut().intern_individual("urn:i");
    o.add_axiom(Axiom::ClassAssertion(
        Concept::Or(vec![Concept::Named(a), Concept::Named(b)]),
        i,
    ));
    let source = Arc::new(o);
    let lim = limits();
    let program = PreparedCandidate::prepare(Arc::clone(&source), &lim, None).unwrap();
    let denials = [(i, Concept::Named(a)), (i, Concept::Named(b))];
    assert!(matches!(
        program.batch_model_with_budget(&source, &denials, &Budget::new(&lim, None)),
        Err(CandidateMiss::BoundedUnsat)
    ));
    for target in &denials {
        assert!(
            program
                .batch_model_with_budget(
                    &source,
                    std::slice::from_ref(target),
                    &Budget::new(&lim, None)
                )
                .is_ok()
        );
    }
}

#[test]
fn batch_checks_source_owner_alias_images_and_every_denial() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:A");
    let b = o.interner_mut().intern_concept("urn:B");
    let i = o.interner_mut().intern_individual("urn:i");
    let j = o.interner_mut().intern_individual("urn:j");
    o.extend_axioms([
        Axiom::SameIndividual(vec![i, j]),
        Axiom::ClassAssertion(Concept::Named(a), i),
    ]);
    let source = Arc::new(o);
    let lim = limits();
    let program = PreparedCandidate::prepare(Arc::clone(&source), &lim, None).unwrap();
    let denials = [(j, Concept::Named(b)), (i, Concept::Named(b))];
    let model = program
        .batch_model_with_budget(&source, &denials, &Budget::new(&lim, None))
        .unwrap();
    assert_eq!(
        model.interpretation().individuals[i.as_u32() as usize],
        model.interpretation().individuals[j.as_u32() as usize]
    );
    let wrong_source = Arc::new(source.as_ref().clone());
    assert!(matches!(
        program.batch_model_with_budget(&wrong_source, &denials, &Budget::new(&lim, None)),
        Err(CandidateMiss::Rejected)
    ));
    // A valid source model is insufficient when even its final target fails.
    let targets = [(j, Concept::Named(b)), (i, Concept::Named(a))];
    assert!(matches!(
        check_denials(
            Arc::clone(&model),
            &source,
            &targets,
            &Budget::new(&lim, None)
        ),
        Err(CandidateMiss::Rejected)
    ));
    let unknown = [(i, Concept::Named(ConceptName::from_raw(u32::MAX)))];
    assert!(matches!(
        program.batch_model_with_budget(&source, &unknown, &Budget::new(&lim, None)),
        Err(CandidateMiss::Unsupported)
    ));
    let unknown = [(IndividualName::from_raw(u32::MAX), Concept::Bottom)];
    assert!(matches!(
        program.batch_model_with_budget(&source, &unknown, &Budget::new(&lim, None)),
        Err(CandidateMiss::Unsupported)
    ));
    assert!(matches!(
        program.batch_model_with_budget(&source, &[], &Budget::new(&lim, None)),
        Err(CandidateMiss::Unsupported)
    ));
    let oversized = vec![(i, Concept::Named(b)); super::super::MAX_INSTANCE_DENIALS + 1];
    assert!(matches!(
        program.batch_model_with_budget(&source, &oversized, &Budget::new(&lim, None)),
        Err(CandidateMiss::Unsupported)
    ));
}

#[test]
fn batch_work_bytes_and_solver_reservations_share_exact_allowances() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:A");
    let b = o.interner_mut().intern_concept("urn:B");
    let i = o.interner_mut().intern_individual("urn:i");
    let source = Arc::new(o);
    let lim = limits();
    let program = PreparedCandidate::prepare(Arc::clone(&source), &lim, None).unwrap();
    let targets = [(i, Concept::Named(a)), (i, Concept::Named(b))];
    let budget = Budget::new(&lim, None);
    program
        .batch_model_with_budget(&source, &targets, &budget)
        .unwrap();
    let measured = (budget.work.get(), budget.bytes.get());
    for which in 0..2 {
        for short in [false, true] {
            let mut bound = limits();
            if which == 0 {
                bound.operations = measured.0 - usize::from(short);
            } else {
                bound.rust_bytes = measured.1 - usize::from(short);
            }
            let result =
                program.batch_model_with_budget(&source, &targets, &Budget::new(&bound, None));
            assert_eq!(result.is_ok(), !short, "which={which} short={short}");
            if let Err(miss) = result {
                assert_eq!(miss, CandidateMiss::Budget);
            }
        }
    }
    // Each bound is imposed on the already prepared immutable program so
    // construction cannot hide an overlay or extraction overrun.
    for which in 0..4 {
        for short in [false, true] {
            let mut bound = limits();
            let delta = usize::from(short);
            match which {
                0 => bound.objects = program.data.objects - delta,
                1 => bound.variables = program.data.cnf.variables - delta,
                2 => bound.clauses = program.data.cnf.clauses + 2 - delta,
                _ => bound.cnf_literals = program.data.cnf.flat.len() + 4 - delta,
            }
            let result =
                program.batch_model_with_budget(&source, &targets, &Budget::new(&bound, None));
            assert_eq!(
                result.is_ok(),
                !short,
                "structural bound={which} short={short}"
            );
            if let Err(miss) = result {
                assert_eq!(miss, CandidateMiss::Budget);
            }
        }
    }
    let tiny = CandidateLimits {
        propagations: 11,
        ..limits()
    };
    let budget = Budget::new(&tiny, None).with_sat_slices(4);
    for _ in 0..4 {
        assert_eq!(budget.reserve_sat_propagations(), Ok(2));
    }
    assert_eq!(budget.sat_reserved.get(), 8);
    assert_eq!(
        budget.reserve_sat_propagations(),
        Err(CandidateMiss::Budget)
    );
    assert_eq!(budget.sat_reserved.get(), 8);
    let cancelled = CancellationToken::new();
    cancelled.cancel();
    assert!(matches!(
        program.batch_model_with_budget(&source, &targets, &Budget::new(&lim, Some(&cancelled))),
        Err(CandidateMiss::Cancelled)
    ));
    let expired = CandidateLimits {
        time: std::time::Duration::ZERO,
        ..limits()
    };
    assert!(matches!(
        program.batch_model_with_budget(&source, &targets, &Budget::new(&expired, None)),
        Err(CandidateMiss::Budget)
    ));
}

#[test]
fn nominal_inverse_universal_cardinality_and_integer_source_models_are_not_unioned() {
    use sroiq_syntax::{Role, datatype::Literal};
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:A");
    let b = o.interner_mut().intern_concept("urn:B");
    let i = o.interner_mut().intern_individual("urn:i");
    let j = o.interner_mut().intern_individual("urn:j");
    let r = Role::Atomic(o.interner_mut().intern_role("urn:r"));
    let p = o.interner_mut().intern_data_property("urn:p");
    o.extend_axioms([
        Axiom::DifferentIndividuals(vec![i, j]),
        Axiom::ClassAssertion(
            Concept::Or(vec![
                Concept::Named(a),
                Concept::exists(r, Concept::Named(b)),
            ]),
            i,
        ),
        Axiom::ClassAssertion(Concept::at_least(1, r, Concept::Top), i),
        Axiom::ClassAssertion(Concept::forall(r, Concept::Nominal(j)), i),
        Axiom::ClassAssertion(Concept::forall(r.invert(), Concept::Nominal(i)), j),
        Axiom::ClassAssertion(Concept::at_most(2, Role::Top, Concept::Top), i),
        Axiom::DataPropertyAssertion(p, j, Literal::int_literal("7")),
    ]);
    let source = Arc::new(o);
    let lim = limits();
    let program = PreparedCandidate::prepare(Arc::clone(&source), &lim, None).unwrap();
    let targets = [(i, Concept::Named(a)), (j, Concept::Named(b))];
    assert!(matches!(
        program.batch_model_with_budget(&source, &targets, &Budget::new(&lim, None)),
        Err(CandidateMiss::BoundedUnsat)
    ));
    for target in &targets {
        let model = program
            .batch_model_with_budget(
                &source,
                std::slice::from_ref(target),
                &Budget::new(&lim, None),
            )
            .unwrap();
        let m = model.interpretation();
        assert_eq!(m.objects, 2);
        assert_ne!(
            m.individuals[i.as_u32() as usize],
            m.individuals[j.as_u32() as usize]
        );
        assert!(m.data[p.as_u32() as usize].contains(&(m.individuals[j.as_u32() as usize], 7)));
    }
}
