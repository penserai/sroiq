use super::super::{Evaluator, ModelRejection, validate, validate_scalar};
use super::*;
use crate::CancellationToken;
use crate::finite_model::{CandidateLimits, Interpretation, UncheckedModel};
use sroiq_syntax::datatype::{DataRange, Datatype, Literal};
use sroiq_syntax::{Axiom, Concept, FxMap, Ontology, Role, RoleName, SubRoleExpression};
use std::collections::BTreeSet;
use std::time::Duration;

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

fn compare(source: &Ontology, model: Interpretation) -> Result<(), ModelRejection> {
    let limits = CandidateLimits {
        time: Duration::from_secs(60),
        ..CandidateLimits::default()
    };
    let dense = validate(
        source,
        UncheckedModel::new(source, model.clone()),
        &Budget::new(&limits, None),
    )
    .map(|_| ());
    let scalar = validate_scalar(
        source,
        UncheckedModel::new(source, model),
        &Budget::new(&limits, None),
    )
    .map(|_| ());
    assert_eq!(dense, scalar);
    dense
}

fn check_membership(model: &Interpretation) {
    let limits = CandidateLimits {
        time: Duration::from_secs(60),
        ..CandidateLimits::default()
    };
    let sparse_budget = Budget::new(&limits, None);
    let scalar_budget = Budget::new(&limits, None);
    let sparse = Evaluator::<_, true> {
        m: model,
        budget: &sparse_budget,
        cache: FxMap::default(),
        cells: 0,
    };
    let scalar = Evaluator::<_, false> {
        m: model,
        budget: &scalar_budget,
        cache: FxMap::default(),
        cells: 0,
    };
    for role in 0..model.roles.len() {
        let r = Role::Atomic(RoleName::from_raw(role as u32));
        for role in [r, r.invert()] {
            assert_eq!(sparse.relation(role), scalar.relation(role));
        }
    }
    // No additional role projection buffers are charged or retained.
    assert_eq!(sparse_budget.bytes.get(), 0);
    assert_eq!(
        sparse_budget.work.get(),
        2 * model.roles.iter().map(BTreeSet::len).sum::<usize>()
    );
}

#[test]
fn exhaustive_three_object_graphs_preserve_relations_and_inverse() {
    for n in 1..=3 {
        for mask in 0u64..1 << (n * n) {
            let mut model = empty(&Ontology::new(), n);
            model.roles = (0..3)
                .map(|role| {
                    (0..n)
                        .flat_map(|x| (0..n).map(move |y| (x, y)))
                        .filter(|&(x, y)| {
                            let set = mask & (1 << (x * n + y)) != 0;
                            match role {
                                0 => set,
                                1 => !set,
                                _ => x == y,
                            }
                        })
                        .collect()
                })
                .collect();
            check_membership(&model);
        }
    }
}

#[test]
fn sparse_dense_and_maximum_carrier_relations_match_scalar() {
    for n in [8, 9, 16, 17, 64, 65, 127, 256] {
        let mut model = empty(&Ontology::new(), n);
        model.roles = (0..5)
            .map(|role| {
                (0..n)
                    .flat_map(|x| (0..n).map(move |y| (x, y)))
                    .filter(|&(x, y)| match role {
                        0 => false,
                        1 => true,
                        2 => x == y,
                        3 => (31 * x + 17 * y + 19 * role) % 37 == 0,
                        _ => (13 * x + 23 * y + role) % 11 != 0,
                    })
                    .collect()
            })
            .collect();
        check_membership(&model);
    }
}

#[test]
fn expression_and_all_query_denials_match_scalar_over_three_object_graphs() {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_individual("urn:a");
    let b = source.interner_mut().intern_individual("urn:b");
    let c = Concept::Named(source.interner_mut().intern_concept("urn:C"));
    let r = Role::Atomic(source.interner_mut().intern_role("urn:r"));
    let expressions = [
        Concept::Top,
        Concept::Bottom,
        c.clone(),
        Concept::not(c.clone()),
        Concept::Nominal(a),
        Concept::Nominal(b),
        Concept::And(vec![]),
        Concept::Or(vec![]),
        Concept::and([c.clone(), Concept::Nominal(a)]),
        Concept::or([c.clone(), Concept::Nominal(b)]),
        Concept::exists(r, c.clone()),
        Concept::forall(r, c.clone()),
        Concept::exists(r.invert(), Concept::not(c.clone())),
        Concept::forall(r.invert(), Concept::Nominal(b)),
        Concept::at_least(0, r, c.clone()),
        Concept::at_least(2, r.invert(), c.clone()),
        Concept::at_most(1, r, c.clone()),
        Concept::at_most(u32::MAX, r, c.clone()),
        Concept::not(Concept::at_least(1, r.invert(), c.clone())),
        Concept::HasSelf(r),
        Concept::HasSelf(r.invert()),
        Concept::HasSelf(Role::Top),
        Concept::exists(Role::Top, c.clone()),
        Concept::forall(Role::Top, c),
    ];
    for mask in 0u64..512 {
        let mut model = empty(&source, 3);
        model.individuals = vec![(mask as usize) % 3, (mask as usize / 3) % 3];
        model.classes[0] = (0..3).map(|x| mask & (1 << x) != 0).collect();
        model.roles[0] = (0..3)
            .flat_map(|x| (0..3).map(move |y| (x, y)))
            .filter(|&(x, y)| mask & (1 << (3 * x + y)) != 0)
            .collect();
        let limits = CandidateLimits::default();
        let dense_budget = Budget::new(&limits, None);
        let scalar_budget = Budget::new(&limits, None);
        let mut dense = Evaluator::<_, true> {
            m: &model,
            budget: &dense_budget,
            cache: FxMap::default(),
            cells: 0,
        };
        let mut scalar = Evaluator::<_, false> {
            m: &model,
            budget: &scalar_budget,
            cache: FxMap::default(),
            cells: 0,
        };
        for role in [r, r.invert(), Role::Top] {
            assert_eq!(dense.relation(role), scalar.relation(role));
        }
        for expression in &expressions {
            let actual = dense.expression(expression).unwrap();
            let expected = scalar.expression(expression).unwrap();
            assert_eq!(actual, expected, "mask {mask}, expression {expression:?}");
            // Satisfiable and not-instance witnesses, with aliased names too.
            assert_eq!(
                actual.iter().position(|&x| x),
                expected.iter().position(|&x| x)
            );
            for name in [a, b] {
                assert_eq!(
                    !actual[dense.individual(name)],
                    !expected[scalar.individual(name)]
                );
            }
            // A source model alone never supplies a denial: compare the
            // actual non-subsumption witness predicate for every query pair.
            for right in &expressions {
                let d = dense.expression(right).unwrap();
                let s = scalar.expression(right).unwrap();
                assert_eq!(
                    actual.iter().zip(d).position(|(&a, b)| a && !b),
                    expected.iter().zip(s).position(|(&a, b)| a && !b)
                );
            }
        }
    }
}

#[test]
fn all_axiom_branches_include_mixed_data_nominals_and_builtin_roles() {
    let mut base = Ontology::new();
    let a = base.interner_mut().intern_individual("urn:a");
    let b = base.interner_mut().intern_individual("urn:b");
    let c = Concept::Named(base.interner_mut().intern_concept("urn:C"));
    let d = Concept::Named(base.interner_mut().intern_concept("urn:D"));
    let r = Role::Atomic(base.interner_mut().intern_role("urn:r"));
    let s = Role::Atomic(base.interner_mut().intern_role("urn:s"));
    let top = Role::Atomic(base.interner_mut().intern_role(super::super::TOP_ROLE));
    let bottom = Role::Atomic(base.interner_mut().intern_role(super::super::BOTTOM_ROLE));
    let p = base.interner_mut().intern_data_property("urn:p");
    let q = base.interner_mut().intern_data_property("urn:q");
    let axioms = [
        Axiom::SubClassOf(Concept::forall(r, c.clone()), d.clone()),
        Axiom::EquivalentClasses(vec![c.clone(), Concept::exists(s.invert(), d.clone())]),
        Axiom::DisjointClasses(vec![c.clone(), d.clone()]),
        Axiom::ClassAssertion(
            Concept::and([Concept::Nominal(b), Concept::at_most(1, r, c.clone())]),
            a,
        ),
        Axiom::ObjectPropertyAssertion(r, a, b),
        Axiom::NegativeObjectPropertyAssertion(s.invert(), a, b),
        Axiom::SameIndividual(vec![a, b]),
        Axiom::DifferentIndividuals(vec![a, b]),
        Axiom::ObjectPropertyDomain(r.invert(), c.clone()),
        Axiom::ObjectPropertyRange(s, d.clone()),
        Axiom::SubObjectPropertyOf(SubRoleExpression::Role(r), s),
        Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(vec![r, s.invert(), top]), s),
        Axiom::EquivalentObjectProperties(vec![r, s]),
        Axiom::DisjointObjectProperties(vec![r, s]),
        Axiom::InverseObjectProperties(r, s),
        Axiom::SymmetricObjectProperty(r),
        Axiom::ReflexiveObjectProperty(s),
        Axiom::IrreflexiveObjectProperty(r),
        Axiom::AsymmetricObjectProperty(s),
        Axiom::FunctionalObjectProperty(r),
        Axiom::InverseFunctionalObjectProperty(s),
        Axiom::TransitiveObjectProperty(r),
        Axiom::SubClassOf(Concept::exists(bottom, Concept::Top), Concept::Bottom),
        Axiom::SubClassOf(Concept::Top, Concept::forall(top, Concept::Top)),
        Axiom::DataPropertyAssertion(p, a, Literal::int_literal("+001")),
        Axiom::NegativeDataPropertyAssertion(q, b, Literal::int_literal("-1")),
        Axiom::DataPropertyDomain(p, c),
        Axiom::DataPropertyRange(q, DataRange::Datatype(Datatype::PositiveInteger)),
        Axiom::FunctionalDataProperty(p),
        Axiom::SubDataPropertyOf(p, q),
        Axiom::EquivalentDataProperties(vec![p, q]),
        Axiom::DisjointDataProperties(vec![p, q]),
    ];
    let mut counts = [0, 0];
    for seed in 0..64 {
        let mut model = empty(&base, 3);
        model.individuals = vec![seed % 3, (seed / 3) % 3];
        for (k, row) in model.classes.iter_mut().enumerate() {
            *row = (0..3).map(|x| (seed + 3 * k + x) % 4 < 2).collect();
        }
        for (k, row) in model.roles.iter_mut().take(2).enumerate() {
            *row = (0..3)
                .flat_map(|x| (0..3).map(move |y| (x, y)))
                .filter(|&(x, y)| (seed + 3 * k + 5 * x + y) % 7 < 3)
                .collect();
        }
        model.roles[2] = (0..3).flat_map(|x| (0..3).map(move |y| (x, y))).collect();
        for (k, row) in model.data.iter_mut().enumerate() {
            *row = (0..3)
                .flat_map(|x| (-1..=1).map(move |y| (x, y)))
                .filter(|&(x, y)| (seed + x + k + (y + 1) as usize) % 3 == 0)
                .collect();
        }
        for axiom in &axioms {
            let mut source = base.clone();
            source.add_axiom(axiom.clone());
            match compare(&source, model.clone()) {
                Ok(()) => counts[0] += 1,
                Err(ModelRejection::Violated(_)) => counts[1] += 1,
                result => panic!("unexpected rejection: {result:?}"),
            }
        }
    }
    assert!(counts.into_iter().all(|n| n > 0));
}

#[test]
fn malformed_and_builtin_rejections_precede_original_edge_folding() {
    let mut source = Ontology::new();
    source.interner_mut().intern_individual("urn:a");
    source.interner_mut().intern_concept(super::super::THING);
    source.interner_mut().intern_concept(super::super::NOTHING);
    source.interner_mut().intern_role(super::super::TOP_ROLE);
    source.interner_mut().intern_role(super::super::BOTTOM_ROLE);
    source
        .interner_mut()
        .intern_data_property(super::super::BOTTOM_DATA);
    let mut good = empty(&source, 2);
    good.classes[0].fill(true);
    good.roles[0] = BTreeSet::from([(0, 0), (0, 1), (1, 0), (1, 1)]);
    let mut corruptions = Vec::new();
    for field in 0..13 {
        let mut bad = good.clone();
        let expected = if field < 9 {
            ModelRejection::Malformed
        } else {
            ModelRejection::Builtin
        };
        match field {
            0 => bad.objects = 0,
            1 => bad.individuals.clear(),
            2 => bad.individuals[0] = 2,
            3 => bad.classes.clear(),
            4 => {
                bad.classes[0].pop();
            }
            5 => bad.roles.clear(),
            6 => {
                bad.roles[1].insert((2, 0));
            }
            7 => bad.data.clear(),
            8 => {
                bad.data[0].insert((2, 0));
            }
            9 => bad.classes[0][0] = false,
            10 => bad.classes[1][0] = true,
            11 => {
                bad.roles[0].remove(&(0, 1));
            }
            _ => {
                bad.roles[1].insert((0, 0));
            }
        }
        corruptions.push((bad, expected));
    }
    let mut bad = good.clone();
    bad.data[0].insert((0, 1));
    corruptions.push((bad, ModelRejection::Builtin));
    let limits = CandidateLimits {
        rust_bytes: 0,
        ..CandidateLimits::default()
    };
    for (bad, expected) in corruptions {
        let budget = Budget::new(&limits, None);
        assert_eq!(
            validate(&source, UncheckedModel::new(&source, bad), &budget).unwrap_err(),
            expected
        );
        assert_eq!(budget.bytes.get(), 0);
    }
    assert!(
        validate(
            &source,
            UncheckedModel::new(&source, good),
            &Budget::new(&limits, None)
        )
        .is_ok()
    );
}

#[test]
fn bounded_counters_exact_work_and_zero_projection_bytes() {
    let r = Role::Atomic(RoleName::from_raw(0));
    let edges = BTreeSet::from([(0, 0), (8, 8), (8, 0)]);
    let filler = vec![true; 9];
    let concept = Concept::at_least(1, r, Concept::Top);
    let limits = CandidateLimits {
        rust_bytes: 0,
        ..CandidateLimits::default()
    };
    let budget = Budget::new(&limits, None);
    let result = restriction(&edges, false, &concept, &filler, &budget).unwrap();
    assert_eq!(
        result,
        [true, false, false, false, false, false, false, false, true]
    );
    assert_eq!(budget.work.get(), 12);
    assert_eq!(budget.bytes.get(), 0);
    for (operations, success) in [(12, true), (11, false)] {
        let limits = CandidateLimits {
            rust_bytes: 0,
            operations,
            ..CandidateLimits::default()
        };
        let result = restriction(
            &edges,
            false,
            &concept,
            &filler,
            &Budget::new(&limits, None),
        );
        assert_eq!(result.is_ok(), success);
        if !success {
            assert_eq!(result.unwrap_err(), CandidateMiss::Budget);
        }
    }
    assert_eq!(
        restriction(
            &BTreeSet::new(),
            false,
            &concept,
            &[true; 257],
            &Budget::new(&limits, None)
        )
        .unwrap_err(),
        CandidateMiss::Budget
    );
    let all = (0..256).map(|y| (0, y)).collect();
    for (k, expected) in [(0, true), (256, true), (257, false), (u32::MAX, false)] {
        let c = Concept::at_least(k, r, Concept::Top);
        let actual =
            restriction(&all, false, &c, &[true; 256], &Budget::new(&limits, None)).unwrap();
        assert_eq!(actual[0], expected);
        assert!(actual[1..].iter().all(|&v| v == (k == 0)));
    }
}

#[test]
fn relation_and_restriction_cancellation_cannot_escape_and_retry_is_fresh() {
    let edges = (0..128)
        .flat_map(|x| (0..128).map(move |y| (x, y)))
        .collect();
    let r = Role::Atomic(RoleName::from_raw(0));
    let c = Concept::forall(r, Concept::Top);
    let limits = CandidateLimits::default();
    for inverse in [false, true] {
        let mut cancelled = 0;
        let mut completed = false;
        for cut in 0..128 {
            let token = CancellationToken::after_checks(cut);
            let budget = Budget::new(&limits, Some(&token));
            match restriction(&edges, inverse, &c, &[true; 128], &budget) {
                Err(CandidateMiss::Cancelled) => cancelled += 1,
                Ok(row) => {
                    assert!(row.iter().all(|&v| v));
                    completed = true;
                    break;
                }
                result => panic!("unexpected restriction result: {result:?}"),
            }
        }
        assert!(completed && cancelled > 4);
        assert!(
            restriction(
                &edges,
                inverse,
                &c,
                &[true; 128],
                &Budget::new(&limits, None)
            )
            .unwrap()
            .iter()
            .all(|&v| v)
        );
        let token = CancellationToken::after_checks(4);
        assert_eq!(
            relation(&edges, inverse, &Budget::new(&limits, Some(&token))).unwrap_err(),
            CandidateMiss::Cancelled
        );
    }
    let limits = CandidateLimits {
        time: Duration::ZERO,
        ..CandidateLimits::default()
    };
    assert_eq!(
        restriction(&edges, false, &c, &[true; 128], &Budget::new(&limits, None)).unwrap_err(),
        CandidateMiss::Budget
    );
}

#[test]
fn validation_preserves_one_budget_and_original_source_owner() {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_individual("urn:a");
    let r = Role::Atomic(source.interner_mut().intern_role("urn:r"));
    source.add_axiom(Axiom::ObjectPropertyAssertion(r, a, a));
    let mut model = empty(&source, 9);
    model.roles[0].insert((0, 0));
    let limits = CandidateLimits::default();
    let budget = Budget::new(&limits, None);
    validate(
        &source,
        UncheckedModel::new(&source, model.clone()),
        &budget,
    )
    .unwrap();
    let work = budget.work.get();
    let bytes = budget.bytes.get();
    for (operations, rust_bytes, success) in [(work, bytes, true), (work - 1, bytes, false)] {
        let limits = CandidateLimits {
            operations,
            rust_bytes,
            ..CandidateLimits::default()
        };
        let result = validate(
            &source,
            UncheckedModel::new(&source, model.clone()),
            &Budget::new(&limits, None),
        );
        assert_eq!(result.is_ok(), success);
        if !success {
            assert_eq!(
                result.unwrap_err(),
                ModelRejection::Resource(CandidateMiss::Budget)
            );
        }
    }
    let other = source.clone();
    assert_eq!(
        validate(
            &other,
            UncheckedModel::new(&source, model.clone()),
            &Budget::new(&limits, None)
        )
        .unwrap_err(),
        ModelRejection::SourceMismatch
    );
    let mut changed = source.clone();
    changed.add_axiom(Axiom::NegativeObjectPropertyAssertion(r, a, a));
    assert!(matches!(
        compare(&changed, model.clone()),
        Err(ModelRejection::Violated(_))
    ));
    let mut cancellations = 0;
    let mut completed = false;
    for cut in 0..20 {
        let token = CancellationToken::after_checks(cut);
        match validate(
            &source,
            UncheckedModel::new(&source, model.clone()),
            &Budget::new(&limits, Some(&token)),
        ) {
            Err(ModelRejection::Resource(CandidateMiss::Cancelled)) => cancellations += 1,
            Ok(_) => {
                completed = true;
                break;
            }
            result => panic!("unexpected validation result: {result:?}"),
        }
    }
    assert!(completed && cancellations > 3);
    assert!(compare(&source, model).is_ok());
}
