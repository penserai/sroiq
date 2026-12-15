use super::*;
use crate::finite_model::{UncheckedModel, validate_model};
use sroiq_syntax::{
    Axiom, ConceptName, Role, RoleName,
    datatype::{DataRange, Datatype},
};
use std::collections::BTreeSet;

fn model(source: &Arc<Ontology>, interpretation: Interpretation) -> Arc<OwnedValidatedModel> {
    Arc::new(
        validate_model(
            source,
            UncheckedModel::new(source, interpretation),
            &CandidateLimits::default(),
            None,
        )
        .unwrap()
        .into_owned(Arc::clone(source))
        .unwrap(),
    )
}

fn empty(source: &Ontology, objects: usize) -> Interpretation {
    let i = source.interner();
    Interpretation {
        objects,
        individuals: vec![0; i.individual_count()],
        classes: vec![vec![false; objects]; i.concept_count()],
        roles: vec![BTreeSet::new(); i.role_count()],
        data: vec![BTreeSet::new(); i.data_property_count()],
    }
}

#[test]
fn ownership_and_witnesses_require_the_exact_source() {
    let mut source = Ontology::new();
    let c = source.interner_mut().intern_concept("urn:C");
    let a = source.interner_mut().intern_individual("urn:a");
    source.add_axiom(Axiom::ClassAssertion(Concept::Named(c), a));
    let source = Arc::new(source);
    let mut i = empty(&source, 2);
    i.classes[c.as_u32() as usize][0] = true;
    let checked = validate_model(
        &source,
        UncheckedModel::new(&source, i.clone()),
        &CandidateLimits::default(),
        None,
    )
    .unwrap();
    let replacement = Arc::new((*source).clone());
    assert!(matches!(
        checked.into_owned(Arc::clone(&replacement)),
        Err(ModelRejection::SourceMismatch)
    ));
    let m = model(&source, i);
    let c = Concept::Named(c);
    assert!(matches!(
        m.witness(
            &replacement,
            ModelQuery::Satisfiable(&c),
            &QueryLimits::default(),
            None
        ),
        Err(ModelRejection::SourceMismatch)
    ));
    let w = m
        .witness(
            &source,
            ModelQuery::Satisfiable(&c),
            &QueryLimits::default(),
            None,
        )
        .unwrap()
        .unwrap();
    assert_eq!(w.object(), 0);
    assert_eq!(w.query(), &WitnessQuery::Satisfiable(c.clone()));
    assert!(Arc::ptr_eq(w.model().source(), &source));
    assert!(
        m.witness(
            &source,
            ModelQuery::NotInstance(a, &c),
            &QueryLimits::default(),
            None
        )
        .unwrap()
        .is_none()
    );
    let bottom = Concept::Bottom;
    let w = m
        .witness(
            &source,
            ModelQuery::NotSubsumed(&c, &bottom),
            &QueryLimits::default(),
            None,
        )
        .unwrap()
        .unwrap();
    assert_eq!(w.query(), &WitnessQuery::NotSubsumed(c, bottom));
    let w = m
        .witness(
            &source,
            ModelQuery::NotInstance(a, &Concept::Bottom),
            &QueryLimits::default(),
            None,
        )
        .unwrap()
        .unwrap();
    assert_eq!(w.object(), 0);
    assert_eq!(w.query(), &WitnessQuery::NotInstance(a, Concept::Bottom));
}

// Independent scalar recursion, deliberately without the validator's row cache.
fn truth(i: &Interpretation, c: &Concept, x: usize) -> bool {
    let edge = |r: Role, y: usize| match r {
        Role::Top => true,
        Role::Atomic(r) => i.roles[r.as_u32() as usize].contains(&(x, y)),
        Role::Inverse(r) => i.roles[r.as_u32() as usize].contains(&(y, x)),
    };
    match c {
        Concept::Top => true,
        Concept::Bottom => false,
        Concept::Named(c) => i.classes[c.as_u32() as usize][x],
        Concept::Nominal(a) => i.individuals[a.as_u32() as usize] == x,
        Concept::Not(c) => !truth(i, c, x),
        Concept::And(cs) => cs.iter().all(|c| truth(i, c, x)),
        Concept::Or(cs) => cs.iter().any(|c| truth(i, c, x)),
        Concept::HasSelf(r) => edge(*r, x),
        Concept::Exists(r, c) => (0..i.objects).any(|y| edge(*r, y) && truth(i, c, y)),
        Concept::Forall(r, c) => (0..i.objects).all(|y| !edge(*r, y) || truth(i, c, y)),
        Concept::AtLeast(n, r, c) => {
            (0..i.objects)
                .filter(|&y| edge(*r, y) && truth(i, c, y))
                .count() as u64
                >= u64::from(*n)
        }
        Concept::AtMost(n, r, c) => {
            (0..i.objects)
                .filter(|&y| edge(*r, y) && truth(i, c, y))
                .count() as u64
                <= u64::from(*n)
        }
        _ => panic!("unsupported oracle expression"),
    }
}

#[test]
fn exhaustive_two_object_query_witnesses_match_independent_semantics() {
    exhaustive_queries(false);
}
#[test]
fn compact_exhaustive_queries_match_original_scalar_semantics() {
    exhaustive_queries(true);
}
fn exhaustive_queries(compact: bool) {
    let mut source = Ontology::new();
    let c = source.interner_mut().intern_concept("urn:C");
    let d = source.interner_mut().intern_concept("urn:D");
    let a = source.interner_mut().intern_individual("urn:a");
    let b = source.interner_mut().intern_individual("urn:b");
    let role = source.interner_mut().intern_role("urn:r");
    let source = Arc::new(source);
    let mut expressions = vec![
        Concept::Top,
        Concept::Bottom,
        Concept::Named(c),
        Concept::Named(d),
        Concept::Nominal(a),
        Concept::Nominal(b),
        Concept::And(vec![]),
        Concept::Or(vec![]),
    ];
    let filler = Concept::Or(vec![Concept::Named(c), Concept::Nominal(b)]);
    for r in [Role::Atomic(role), Role::Inverse(role), Role::Top] {
        expressions.extend([
            Concept::HasSelf(r),
            Concept::Exists(r, Box::new(filler.clone())),
            Concept::Forall(r, Box::new(filler.clone())),
        ]);
        for n in [0, 1, 2, 3, u32::MAX] {
            expressions.extend([
                Concept::AtLeast(n, r, Box::new(filler.clone())),
                Concept::AtMost(n, r, Box::new(filler.clone())),
            ]);
        }
    }
    for e in expressions.clone() {
        expressions.push(Concept::Not(Box::new(e)));
    }
    // All class rows, all binary relations, and both aliased/distinct names.
    let limits = QueryLimits {
        time: Duration::from_secs(1),
        ..QueryLimits::default()
    };
    let mut checked = 0;
    for classes in 0..16 {
        for edges in 0..16 {
            for b_object in 0..2 {
                let mut i = empty(&source, 2);
                i.individuals[1] = b_object;
                for class in 0..2 {
                    for x in 0..2 {
                        i.classes[class][x] = classes & (1 << (2 * class + x)) != 0;
                    }
                }
                for x in 0..2 {
                    for y in 0..2 {
                        if edges & (1 << (2 * x + y)) != 0 {
                            i.roles[0].insert((x, y));
                        }
                    }
                }
                let scalar = i.clone();
                let m = model(&source, i);
                let m = if compact {
                    let limits = CandidateLimits::default();
                    let (m, result) = m.compact_with_budget(&Budget::new(&limits, None));
                    result.unwrap();
                    assert!(m.is_compact());
                    assert_eq!(m.interpretation().as_ref(), &scalar);
                    m
                } else {
                    m
                };
                for e in &expressions {
                    let w = m
                        .witness(&source, ModelQuery::Satisfiable(e), &limits, None)
                        .unwrap();
                    assert_eq!(
                        w.as_ref().map(ModelWitness::object),
                        (0..2).find(|&x| truth(&scalar, e, x))
                    );
                    for ind in [a, b] {
                        let w = m
                            .witness(&source, ModelQuery::NotInstance(ind, e), &limits, None)
                            .unwrap();
                        let x = scalar.individuals[ind.as_u32() as usize];
                        assert_eq!(
                            w.as_ref().map(ModelWitness::object),
                            (!truth(&scalar, e, x)).then_some(x)
                        );
                    }
                    let w = m
                        .witness(
                            &source,
                            ModelQuery::NotSubsumed(e, &Concept::Named(d)),
                            &limits,
                            None,
                        )
                        .unwrap();
                    assert_eq!(
                        w.as_ref().map(ModelWitness::object),
                        (0..2).find(
                            |&x| truth(&scalar, e, x) && !truth(&scalar, &Concept::Named(d), x)
                        )
                    );
                    checked += 4;
                }
            }
        }
    }
    assert_eq!(checked, 192_512);
}

#[test]
fn whole_query_admission_precedes_vacuity_or_short_circuiting() {
    admission(false);
}
#[test]
fn compact_query_admission_cannot_bypass_unsupported_or_foreign_syntax() {
    admission(true);
}
fn admission(compact: bool) {
    let mut source = Ontology::new();
    let p = source.interner_mut().intern_data_property("urn:p");
    let a = source.interner_mut().intern_individual("urn:a");
    let source = Arc::new(source);
    let m = model(&source, empty(&source, 1));
    let m = if compact {
        let limits = CandidateLimits::default();
        let (m, result) = m.compact_with_budget(&Budget::new(&limits, None));
        result.unwrap();
        m
    } else {
        m
    };
    let unsupported = Concept::DataSomeValuesFrom(p, DataRange::Datatype(Datatype::Integer));
    for c in [
        unsupported.clone(),
        Concept::And(vec![Concept::Bottom, unsupported.clone()]),
        Concept::Or(vec![Concept::Top, unsupported.clone()]),
        Concept::AtMost(0, Role::Top, Box::new(unsupported.clone())),
    ] {
        for q in [
            ModelQuery::Satisfiable(&c),
            ModelQuery::NotSubsumed(&Concept::Bottom, &c),
            ModelQuery::NotInstance(a, &c),
        ] {
            assert!(matches!(
                m.witness(&source, q, &QueryLimits::default(), None),
                Err(ModelRejection::Unsupported)
            ));
        }
    }
    for bad in [
        Concept::Named(ConceptName::from_raw(999)),
        Concept::Nominal(IndividualName::from_raw(999)),
        Concept::HasSelf(Role::Atomic(RoleName::from_raw(999))),
    ] {
        assert!(matches!(
            m.witness(
                &source,
                ModelQuery::Satisfiable(&bad),
                &QueryLimits::default(),
                None
            ),
            Err(ModelRejection::Malformed)
        ));
    }
    assert!(matches!(
        m.witness(
            &source,
            ModelQuery::NotInstance(IndividualName::from_raw(999), &Concept::Top),
            &QueryLimits::default(),
            None
        ),
        Err(ModelRejection::Malformed)
    ));
}

#[test]
fn query_limits_and_cancellation_cannot_fabricate_a_witness() {
    let source = Arc::new(Ontology::new());
    let m = model(&source, empty(&source, 2));
    let c = Concept::And(vec![Concept::Top; 300]);
    for limits in [
        QueryLimits {
            nodes: 0,
            ..QueryLimits::default()
        },
        QueryLimits {
            expression_cells: 0,
            ..QueryLimits::default()
        },
        QueryLimits {
            operations: 0,
            ..QueryLimits::default()
        },
        QueryLimits {
            time: Duration::ZERO,
            ..QueryLimits::default()
        },
    ] {
        assert!(matches!(
            m.witness(&source, ModelQuery::Satisfiable(&c), &limits, None),
            Err(ModelRejection::Resource(
                crate::finite_model::CandidateMiss::Budget
            ))
        ));
    }
    let token = CancellationToken::new();
    token.cancel();
    assert!(matches!(
        m.witness(
            &source,
            ModelQuery::Satisfiable(&Concept::Top),
            &QueryLimits::default(),
            Some(&token)
        ),
        Err(ModelRejection::Resource(
            crate::finite_model::CandidateMiss::Cancelled
        ))
    ));
    let mut both_stages = 0;
    for checks in 0..8 {
        let token = CancellationToken::after_checks(checks);
        if matches!(
            m.witness(
                &source,
                ModelQuery::Satisfiable(&c),
                &QueryLimits::default(),
                Some(&token)
            ),
            Err(ModelRejection::Resource(
                crate::finite_model::CandidateMiss::Cancelled
            ))
        ) {
            both_stages += 1;
        }
    }
    assert!(both_stages >= 4);
    assert!(
        m.witness(
            &source,
            ModelQuery::Satisfiable(&Concept::Top),
            &QueryLimits::default(),
            None
        )
        .unwrap()
        .is_some()
    );
}

#[test]
fn builtin_rows_and_punned_iris_keep_separate_interpretations() {
    let mut source = Ontology::new();
    let thing = source
        .interner_mut()
        .intern_concept("http://www.w3.org/2002/07/owl#Thing");
    let nothing = source
        .interner_mut()
        .intern_concept("http://www.w3.org/2002/07/owl#Nothing");
    let top = source
        .interner_mut()
        .intern_role("http://www.w3.org/2002/07/owl#topObjectProperty");
    let bottom = source
        .interner_mut()
        .intern_role("http://www.w3.org/2002/07/owl#bottomObjectProperty");
    let c = source.interner_mut().intern_concept("urn:punned");
    let a = source.interner_mut().intern_individual("urn:punned");
    let source = Arc::new(source);
    let mut i = empty(&source, 2);
    i.classes[thing.as_u32() as usize] = vec![true; 2];
    i.roles[top.as_u32() as usize] = BTreeSet::from([(0, 0), (0, 1), (1, 0), (1, 1)]);
    let m = model(&source, i);
    for (concept, expected) in [
        (Concept::Named(thing), true),
        (Concept::Named(nothing), false),
        (Concept::HasSelf(Role::Atomic(top)), true),
        (
            Concept::Exists(Role::Atomic(bottom), Box::new(Concept::Top)),
            false,
        ),
        (
            Concept::Forall(Role::Atomic(bottom), Box::new(Concept::Bottom)),
            true,
        ),
        (Concept::Named(c), false),
        (Concept::Nominal(a), true),
    ] {
        assert_eq!(
            m.witness(
                &source,
                ModelQuery::Satisfiable(&concept),
                &QueryLimits::default(),
                None
            )
            .unwrap()
            .is_some(),
            expected
        );
    }
}

#[test]
fn compact_named_queries_keep_carrier_boundaries_and_source_ownership() {
    for n in [1usize, 2, 63, 64, 65, 256] {
        let mut source = Ontology::new();
        let c = source.interner_mut().intern_concept("urn:C");
        let a = source.interner_mut().intern_individual("urn:a");
        let source = Arc::new(source);
        let mut scalar = empty(&source, n);
        scalar.classes[0][n - 1] = true;
        scalar.individuals[0] = n - 1;
        let m = model(&source, scalar.clone());
        let limits = CandidateLimits::default();
        let (m, packed) = m.compact_with_budget(&Budget::new(&limits, None));
        packed.unwrap();
        assert!(m.is_compact());
        assert_eq!(m.interpretation().as_ref(), &scalar);
        let no_expansion = CandidateLimits {
            rust_bytes: 0,
            ..CandidateLimits::default()
        };
        let budget = Budget::new(&no_expansion, None);
        assert_eq!(
            m.witness_with_budget(
                &source,
                ModelQuery::Satisfiable(&Concept::Named(c)),
                &budget
            )
            .unwrap()
            .unwrap()
            .object(),
            n - 1
        );
        assert_eq!(budget.bytes.get(), 0);
        let replacement = Arc::new((*source).clone());
        assert_eq!(
            m.witness(
                &replacement,
                ModelQuery::Satisfiable(&Concept::Top),
                &QueryLimits::default(),
                None
            )
            .unwrap_err(),
            ModelRejection::SourceMismatch
        );
        for lhs in [Concept::Top, Concept::Bottom, Concept::Named(c)] {
            let actual = m
                .witness(
                    &source,
                    ModelQuery::Satisfiable(&lhs),
                    &QueryLimits::default(),
                    None,
                )
                .unwrap();
            assert_eq!(
                actual.map(|w| w.object()),
                (0..n).find(|&x| truth(&scalar, &lhs, x))
            );
            for rhs in [Concept::Top, Concept::Bottom, Concept::Named(c)] {
                let actual = m
                    .witness(
                        &source,
                        ModelQuery::NotSubsumed(&lhs, &rhs),
                        &QueryLimits::default(),
                        None,
                    )
                    .unwrap();
                assert_eq!(
                    actual.map(|w| w.object()),
                    (0..n).find(|&x| truth(&scalar, &lhs, x) && !truth(&scalar, &rhs, x))
                );
            }
            let actual = m
                .witness(
                    &source,
                    ModelQuery::NotInstance(a, &lhs),
                    &QueryLimits::default(),
                    None,
                )
                .unwrap();
            assert_eq!(
                actual.map(|w| w.object()),
                (!truth(&scalar, &lhs, n - 1)).then_some(n - 1)
            );
        }
        let zero = QueryLimits {
            expression_cells: 0,
            ..QueryLimits::default()
        };
        assert_eq!(
            m.witness(&source, ModelQuery::Satisfiable(&Concept::Top), &zero, None)
                .unwrap_err(),
            ModelRejection::Resource(CandidateMiss::Budget)
        );
    }
}

#[test]
fn compact_conversion_failure_preserves_checked_model_and_owner_lifetimes() {
    let source = Arc::new(Ontology::new());
    let original = empty(&source, 1);
    let m = model(&source, original.clone());
    let limits = CandidateLimits {
        rust_bytes: 0,
        ..CandidateLimits::default()
    };
    let (m, result) = m.compact_with_budget(&Budget::new(&limits, None));
    assert_eq!(result, Err(CandidateMiss::Budget));
    assert!(!m.is_compact());
    assert_eq!(m.interpretation().as_ref(), &original);
    assert!(Arc::ptr_eq(m.source(), &source));
    let shared = Arc::clone(&m);
    let limits = CandidateLimits::default();
    let (m, result) = m.compact_with_budget(&Budget::new(&limits, None));
    assert_eq!(result, Err(CandidateMiss::Rejected));
    assert!(Arc::ptr_eq(&m, &shared));
    drop(shared);
    let (m, result) = m.compact_with_budget(&Budget::new(&limits, None));
    result.unwrap();
    let source_weak = Arc::downgrade(&source);
    let model_weak = Arc::downgrade(&m);
    let witness = m
        .witness(
            &source,
            ModelQuery::Satisfiable(&Concept::Top),
            &QueryLimits::default(),
            None,
        )
        .unwrap()
        .unwrap();
    drop(source);
    drop(m);
    assert!(source_weak.upgrade().is_some());
    assert!(model_weak.upgrade().is_some());
    assert_eq!(witness.model().interpretation().as_ref(), &original);
    drop(witness);
    assert!(source_weak.upgrade().is_none());
    assert!(model_weak.upgrade().is_none());
}
