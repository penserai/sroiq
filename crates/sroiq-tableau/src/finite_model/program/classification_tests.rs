use super::*;
use sroiq_syntax::{Axiom, ConceptName};
fn limits() -> CandidateLimits {
    CandidateLimits {
        time: std::time::Duration::from_secs(10),
        ..CandidateLimits::default()
    }
}

#[test]
fn exhaustive_5120_joint_subsumption_cases_match_independent_object_truth_tables() {
    let mut checked = 0;
    for objects in 1..=2 {
        for mask in 0..(1usize << (2 * objects)) {
            let mut o = Ontology::new();
            let a = o.interner_mut().intern_concept("urn:A");
            let b = o.interner_mut().intern_concept("urn:B");
            let individuals: Vec<_> = (0..objects)
                .map(|i| o.interner_mut().intern_individual(&format!("urn:i{i}")))
                .collect();
            if objects == 2 {
                o.add_axiom(Axiom::DifferentIndividuals(individuals.clone()));
            }
            o.add_axiom(Axiom::SubClassOf(
                Concept::Top,
                Concept::one_of(individuals.clone()),
            ));
            let truth = |c: usize, x: usize| match c {
                0 => true,
                1 => false,
                _ => mask & (1 << ((c - 2) * objects + x)) != 0,
            };
            for (c, name) in [a, b].into_iter().enumerate() {
                for (x, &i) in individuals.iter().enumerate() {
                    let k = Concept::Named(name);
                    o.add_axiom(Axiom::ClassAssertion(
                        if truth(c + 2, x) { k } else { Concept::not(k) },
                        i,
                    ));
                }
            }
            let source = Arc::new(o);
            let lim = limits();
            let program = PreparedCandidate::prepare(Arc::clone(&source), &lim, None).unwrap();
            let concepts = [
                Concept::Top,
                Concept::Bottom,
                Concept::Named(a),
                Concept::Named(b),
            ];
            for first in 0..16 {
                for second in 0..16 {
                    let targets: Vec<_> = [first, second]
                        .iter()
                        .map(|&k| (concepts[k / 4].clone(), concepts[k % 4].clone()))
                        .collect();
                    let count = [first, second]
                        .iter()
                        .filter(|&&k| (0..objects).any(|x| truth(k / 4, x) && !truth(k % 4, x)))
                        .count();
                    let allowed = count == 2;
                    for quota in 1..=2 {
                        let coverage = program.covering_classification_model_with_budget(
                            &source,
                            &targets,
                            quota,
                            &Budget::new(&lim, None),
                        );
                        assert_eq!(
                            coverage.is_ok(),
                            count >= quota,
                            "coverage objects={objects} mask={mask} targets={first},{second} quota={quota}"
                        );
                        match coverage {
                            Ok((_, actual)) => assert_eq!(actual, count),
                            Err(miss) => assert_eq!(miss, CandidateMiss::BoundedUnsat),
                        }
                    }
                    let result = program.classification_model_with_budget(
                        &source,
                        &targets,
                        &Budget::new(&lim, None),
                    );
                    assert_eq!(
                        result.is_ok(),
                        allowed,
                        "objects={objects} mask={mask} targets={first},{second}"
                    );
                    match result {
                        Ok(model) => {
                            for (a, b) in &targets {
                                assert!(
                                    model
                                        .witness(
                                            &source,
                                            ModelQuery::NotSubsumed(a, b),
                                            &crate::finite_model::QueryLimits::default(),
                                            None
                                        )
                                        .unwrap()
                                        .is_some()
                                );
                            }
                        }
                        Err(miss) => assert_eq!(miss, CandidateMiss::BoundedUnsat),
                    }
                    checked += 1;
                }
            }
        }
    }
    assert_eq!(checked, 5120);
}

fn free(objects: usize) -> (Arc<Ontology>, Concept, Concept) {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:A");
    let b = o.interner_mut().intern_concept("urn:B");
    let names: Vec<_> = (0..objects)
        .map(|i| o.interner_mut().intern_individual(&format!("urn:i{i}")))
        .collect();
    if objects > 1 {
        o.add_axiom(Axiom::DifferentIndividuals(names.clone()));
    }
    o.add_axiom(Axiom::SubClassOf(Concept::Top, Concept::one_of(names)));
    (Arc::new(o), Concept::Named(a), Concept::Named(b))
}
#[test]
fn separate_witnesses_and_private_clauses_preserve_ordinary_fallback() {
    for objects in 1..=2 {
        let (source, a, b) = free(objects);
        let lim = limits();
        let p = PreparedCandidate::prepare(Arc::clone(&source), &lim, None).unwrap();
        let before = (
            p.data.cnf.variables,
            p.data.cnf.clauses,
            p.data.cnf.flat.clone(),
        );
        let targets = [(a.clone(), b.clone()), (b.clone(), a.clone())];
        let joint = p.classification_model_with_budget(&source, &targets, &Budget::new(&lim, None));
        assert_eq!(joint.is_ok(), objects == 2);
        for (a, b) in &targets {
            p.find_witness(&source, ModelQuery::NotSubsumed(a, b), &lim, None)
                .unwrap();
        }
        assert_eq!(
            (
                p.data.cnf.variables,
                p.data.cnf.clauses,
                p.data.cnf.flat.clone()
            ),
            before
        );
    }
}
#[test]
fn source_valid_model_must_witness_every_target_even_after_the_first() {
    let (source, a, b) = free(1);
    let lim = limits();
    let p = PreparedCandidate::prepare(Arc::clone(&source), &lim, None).unwrap();
    let model = p
        .model_with_budget(
            &source,
            Some(ModelQuery::NotSubsumed(&a, &b)),
            &Budget::new(&lim, None),
        )
        .unwrap();
    assert!(matches!(
        check_classification_targets(
            model,
            &source,
            &[(a.clone(), b.clone()), (b, a)],
            &Budget::new(&lim, None)
        ),
        Err(CandidateMiss::Rejected)
    ));
}
#[test]
fn classification_batch_rejects_wrong_owners_invalid_symbols_and_oversized_inputs_before_copy() {
    let (source, a, b) = free(1);
    let lim = limits();
    let p = PreparedCandidate::prepare(Arc::clone(&source), &lim, None).unwrap();
    let other = Arc::new((*source).clone());
    assert!(matches!(
        p.classification_model_with_budget(
            &other,
            &[(a.clone(), b.clone())],
            &Budget::new(&lim, None)
        ),
        Err(CandidateMiss::Rejected)
    ));
    for targets in [
        vec![],
        vec![(a.clone(), b.clone()); MAX_CLASSIFICATION_TARGETS + 1],
        vec![(Concept::Top, Concept::Named(ConceptName::from_raw(1000)))],
        vec![(Concept::And(vec![a.clone(), b.clone()]), Concept::Bottom)],
    ] {
        let budget = Budget::new(&lim, None);
        assert!(matches!(
            p.classification_model_with_budget(&source, &targets, &budget),
            Err(CandidateMiss::Unsupported)
        ));
        assert_eq!(budget.copied_cnf_bytes.get(), 0);
    }
    let token = CancellationToken::new();
    token.cancel();
    assert!(matches!(
        p.classification_model_with_budget(&source, &[(a, b)], &Budget::new(&lim, Some(&token))),
        Err(CandidateMiss::Cancelled)
    ));
}
#[test]
fn classification_batch_charges_exact_work_and_bytes_and_conservative_structural_admission() {
    let (source, a, b) = free(2);
    let lim = limits();
    let p = PreparedCandidate::prepare(Arc::clone(&source), &lim, None).unwrap();
    let targets = [(a, b)];
    let budget = Budget::new(&lim, None);
    p.classification_model_with_budget(&source, &targets, &budget)
        .unwrap();
    for which in 0..6 {
        for short in [false, true] {
            let mut bound = limits();
            let d = usize::from(short);
            match which {
                0 => bound.operations = budget.work.get() - d,
                1 => bound.rust_bytes = budget.bytes.get() - d,
                2 => bound.objects = p.data.objects - d,
                3 => bound.variables = p.data.cnf.variables + p.data.objects + 1 - d,
                4 => bound.clauses = p.data.cnf.clauses + 4 * p.data.objects + 2 - d,
                _ => bound.cnf_literals = p.data.cnf.flat.len() + 14 * p.data.objects + 4 - d,
            }
            let result =
                p.classification_model_with_budget(&source, &targets, &Budget::new(&bound, None));
            assert_eq!(result.is_ok(), !short, "bound={which} short={short}");
            if let Err(m) = result {
                assert_eq!(m, CandidateMiss::Budget);
            }
        }
    }
    let cap = CandidateLimits {
        propagations: 13,
        ..limits()
    };
    let budget = Budget::new(&cap, None).with_sat_slices(4);
    for _ in 0..4 {
        assert_eq!(budget.reserve_sat_propagations(), Ok(3));
    }
    assert_eq!(budget.sat_reserved.get(), 12);
    assert_eq!(
        budget.reserve_sat_propagations(),
        Err(CandidateMiss::Budget)
    );
}

#[test]
fn batch_models_preserve_nominal_alias_inverse_universal_cardinality_and_integer_constraints() {
    use sroiq_syntax::{Role, datatype::Literal};
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:A");
    let b = o.interner_mut().intern_concept("urn:B");
    let i = o.interner_mut().intern_individual("urn:i");
    let j = o.interner_mut().intern_individual("urn:j");
    let alias = o.interner_mut().intern_individual("urn:alias");
    let r = Role::Atomic(o.interner_mut().intern_role("urn:r"));
    let dp = o.interner_mut().intern_data_property("urn:p");
    o.extend_axioms([
        Axiom::SameIndividual(vec![i, alias]),
        Axiom::DifferentIndividuals(vec![i, j]),
        Axiom::ClassAssertion(Concept::Named(a), i),
        Axiom::ClassAssertion(Concept::not(Concept::Named(b)), i),
        Axiom::ClassAssertion(Concept::Named(b), j),
        Axiom::ClassAssertion(Concept::not(Concept::Named(a)), j),
        Axiom::ClassAssertion(Concept::at_least(1, r, Concept::Top), i),
        Axiom::ClassAssertion(Concept::forall(r, Concept::Nominal(j)), i),
        Axiom::ClassAssertion(Concept::forall(r.invert(), Concept::Nominal(i)), j),
        Axiom::ClassAssertion(Concept::at_most(2, Role::Top, Concept::Top), i),
        Axiom::DataPropertyAssertion(dp, j, Literal::int_literal("7")),
    ]);
    let source = Arc::new(o);
    let lim = limits();
    let p = PreparedCandidate::prepare(Arc::clone(&source), &lim, None).unwrap();
    let model = p
        .classification_model_with_budget(
            &source,
            &[
                (Concept::Named(a), Concept::Named(b)),
                (Concept::Named(b), Concept::Named(a)),
            ],
            &Budget::new(&lim, None),
        )
        .unwrap();
    let m = model.interpretation();
    assert_eq!(m.objects, 2);
    assert_eq!(
        m.individuals[i.as_u32() as usize],
        m.individuals[alias.as_u32() as usize]
    );
    assert!(m.data[dp.as_u32() as usize].contains(&(m.individuals[j.as_u32() as usize], 7)));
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

#[test]
fn private_gate_upper_limit_is_checked_before_copying_a_large_carrier() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:A");
    let b = o.interner_mut().intern_concept("urn:B");
    o.interner_mut().intern_individual("urn:i");
    let source = Arc::new(o);
    let lim = limits();
    let p = PreparedCandidate::prepare_with_fresh_objects(Arc::clone(&source), 255, &lim, None)
        .unwrap();
    assert_eq!(p.data.objects, 256);
    let targets = vec![(Concept::Named(a), Concept::Named(b)); 64];
    let budget = Budget::new(&lim, None);
    assert!(matches!(
        p.classification_model_with_budget(&source, &targets, &budget),
        Err(CandidateMiss::Budget)
    ));
    assert_eq!(budget.copied_cnf_bytes.get(), 0);
    assert!(
        p.classification_model_with_budget(&source, &targets[..63], &Budget::new(&lim, None))
            .is_ok()
    );
}

#[test]
fn coverage_cardinality_counts_actual_distinct_object_witnesses() {
    for objects in 1..=2 {
        let (source, a, b) = free(objects);
        let lim = limits();
        let p = PreparedCandidate::prepare(Arc::clone(&source), &lim, None).unwrap();
        let targets = [
            (a.clone(), b.clone()),
            (b.clone(), a.clone()),
            (Concept::Top, Concept::Bottom),
            (a.clone(), a.clone()),
            (Concept::Bottom, b.clone()),
        ];
        for quota in 1..=5 {
            let r = p.covering_classification_model_with_budget(
                &source,
                &targets,
                quota,
                &Budget::new(&lim, None),
            );
            assert_eq!(r.is_ok(), quota <= if objects == 1 { 2 } else { 3 });
            if let Ok((m, count)) = r {
                let actual = targets
                    .iter()
                    .filter(|(a, b)| {
                        m.witness(
                            &source,
                            ModelQuery::NotSubsumed(a, b),
                            &crate::finite_model::QueryLimits::default(),
                            None,
                        )
                        .unwrap()
                        .is_some()
                    })
                    .count();
                assert_eq!(actual, count);
                assert!(count >= quota);
            }
        }
        for quota in [0, 6] {
            assert_eq!(
                p.covering_classification_model_with_budget(
                    &source,
                    &targets,
                    quota,
                    &Budget::new(&lim, None)
                )
                .unwrap_err(),
                CandidateMiss::Unsupported
            );
        }
        let other = Arc::new(source.as_ref().clone());
        assert_eq!(
            p.covering_classification_model_with_budget(
                &other,
                &targets,
                1,
                &Budget::new(&lim, None)
            )
            .unwrap_err(),
            CandidateMiss::Rejected
        );
    }
}
