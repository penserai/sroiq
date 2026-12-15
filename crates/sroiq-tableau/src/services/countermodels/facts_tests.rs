use super::*;
use crate::CancellationToken;
use crate::finite_model::{
    CandidateLimits, Interpretation, QueryLimits, UncheckedModel, validate_model,
};
use sroiq_syntax::{Axiom, IndividualName};

fn checked(
    source: &Arc<Ontology>,
    classes: Vec<Vec<bool>>,
    objects: usize,
) -> Arc<OwnedValidatedModel> {
    let model = Interpretation {
        objects,
        classes,
        individuals: vec![0; source.interner().individual_count()],
        roles: vec![],
        data: vec![],
    };
    Arc::new(
        validate_model(
            source,
            UncheckedModel::new(source, model),
            &CandidateLimits::default(),
            None,
        )
        .unwrap()
        .into_owned(Arc::clone(source))
        .unwrap(),
    )
}

#[test]
fn exhaustive_counterexample_closure_matches_original_object_semantics_in_both_storages() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:A");
    let private = o.interner_mut().intern_anonymous_concept();
    let b = o.interner_mut().intern_concept("urn:B");
    let c = o.interner_mut().intern_concept("urn:C");
    let source = Arc::new(o);
    let concepts = [
        Concept::Named(a),
        Concept::Named(b),
        Concept::Named(c),
        Concept::Top,
        Concept::Bottom,
    ];
    for mask in 0u16..512 {
        let mut labels = vec![vec![false; 3]; 4];
        for (k, n) in [a, b, c].into_iter().enumerate() {
            for x in 0..3 {
                labels[n.as_u32() as usize][x] = mask & (1 << (3 * k + x)) != 0;
            }
        }
        let mut model = checked(&source, labels.clone(), 3);
        for compact in [false, true] {
            if compact {
                let limits = CandidateLimits::default();
                let (m, result) = model.compact_with_budget(&Budget::new(&limits, None));
                result.unwrap();
                model = m;
            }
            let mut facts = CheckedFacts::new(&source, 3).unwrap();
            facts.observe(&model, None, MAX_WORK).unwrap();
            let member = |i: usize, x: usize| match concepts[i] {
                Concept::Named(n) => labels[n.as_u32() as usize][x],
                Concept::Top => true,
                Concept::Bottom => false,
                _ => unreachable!(),
            };
            for i in 0..concepts.len() {
                let q = ModelQuery::Satisfiable(&concepts[i]);
                let expected = (0..3).any(|x| member(i, x));
                assert_eq!(
                    facts.contains(&source, q),
                    expected,
                    "mask={mask} compact={compact}"
                );
                assert_eq!(
                    model
                        .witness(&source, q, &QueryLimits::default(), None)
                        .unwrap()
                        .is_some(),
                    expected
                );
                for j in 0..concepts.len() {
                    let q = ModelQuery::NotSubsumed(&concepts[i], &concepts[j]);
                    let expected = (0..3).any(|x| member(i, x) && !member(j, x));
                    assert_eq!(
                        facts.contains(&source, q),
                        expected,
                        "mask={mask} compact={compact} i={i} j={j}"
                    );
                    assert_eq!(
                        model
                            .witness(&source, q, &QueryLimits::default(), None)
                            .unwrap()
                            .is_some(),
                        expected
                    );
                }
            }
            assert!(!facts.contains(&source, ModelQuery::Satisfiable(&Concept::Named(private))));
            assert!(!facts.contains(
                &source,
                ModelQuery::Satisfiable(&Concept::Named(ConceptName::from_raw(999)))
            ));
        }
    }
}

#[test]
fn facts_from_different_models_are_not_a_joint_interpretation_or_positive_entailment() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:A");
    let b = o.interner_mut().intern_concept("urn:B");
    o.add_axiom(Axiom::DisjointClasses(vec![
        Concept::Named(a),
        Concept::Named(b),
    ]));
    let source = Arc::new(o);
    let first = checked(&source, vec![vec![true], vec![false]], 1);
    let second = checked(&source, vec![vec![false], vec![true]], 1);
    let mut facts = CheckedFacts::new(&source, 1).unwrap();
    facts.observe(&first, None, MAX_WORK).unwrap();
    assert!(!facts.contains(&source, ModelQuery::Satisfiable(&Concept::Named(b))));
    facts.observe(&second, None, MAX_WORK).unwrap();
    for c in [a, b] {
        assert!(facts.contains(&source, ModelQuery::Satisfiable(&Concept::Named(c))));
    }
    for (x, y) in [(a, b), (b, a)] {
        assert!(facts.contains(
            &source,
            ModelQuery::NotSubsumed(&Concept::Named(x), &Concept::Named(y))
        ));
    }
    assert!(!facts.contains(
        &source,
        ModelQuery::NotSubsumed(&Concept::Named(a), &Concept::Top)
    ));
    assert!(!facts.contains(
        &source,
        ModelQuery::NotSubsumed(&Concept::Bottom, &Concept::Named(a))
    ));
    assert!(!facts.contains(
        &source,
        ModelQuery::Satisfiable(&Concept::And(vec![Concept::Named(a), Concept::Named(b)]))
    ));
    assert!(!facts.contains(
        &source,
        ModelQuery::NotInstance(IndividualName::from_raw(0), &Concept::Named(a))
    ));
    let count = facts.stats().derived_facts;
    facts.observe(&first, None, MAX_WORK).unwrap();
    assert_eq!(facts.stats().derived_facts, count);
}

#[test]
fn foreign_owners_cancellation_and_partial_work_publish_no_fact_delta() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:A");
    let source = Arc::new(o);
    let foreign = Arc::new((*source).clone());
    let model = checked(&source, vec![vec![true, false]], 2);
    let wrong = checked(&foreign, vec![vec![true, false]], 2);
    let mut facts = CheckedFacts::new(&source, 2).unwrap();
    assert!(matches!(
        facts.observe(&wrong, None, MAX_WORK),
        Err(CandidateMiss::Unsupported)
    ));
    for work in [0, 1, 2, 3] {
        assert!(matches!(
            facts.observe(&model, None, work),
            Err(CandidateMiss::Budget)
        ));
        assert_eq!(facts.stats().derived_facts, 0);
        assert!(!facts.contains(&source, ModelQuery::Satisfiable(&Concept::Top)));
    }
    let tiny_memory = CandidateLimits {
        rust_bytes: 0,
        ..CandidateLimits::default()
    };
    assert!(
        CheckedFacts::new_with_budget(&source, 2, Some(&Budget::new(&tiny_memory, None))).is_none()
    );
    assert!(matches!(
        facts.observe(&model, Some(&Budget::new(&tiny_memory, None)), MAX_WORK),
        Err(CandidateMiss::Budget)
    ));
    let tiny_work = CandidateLimits {
        operations: 0,
        ..CandidateLimits::default()
    };
    assert!(matches!(
        facts.observe(&model, Some(&Budget::new(&tiny_work, None)), MAX_WORK),
        Err(CandidateMiss::Budget)
    ));
    assert_eq!(facts.stats().derived_facts, 0);
    let token = CancellationToken::new();
    token.cancel();
    let limits = CandidateLimits::default();
    assert!(matches!(
        facts.observe(&model, Some(&Budget::new(&limits, Some(&token))), MAX_WORK),
        Err(CandidateMiss::Cancelled)
    ));
    assert_eq!(facts.stats().derived_facts, 0);
    facts.observe(&model, None, MAX_WORK).unwrap();
    assert!(facts.contains(&source, ModelQuery::Satisfiable(&Concept::Named(a))));
    assert!(!facts.contains(&foreign, ModelQuery::Satisfiable(&Concept::Named(a))));
    assert!(facts.stats().bytes < MAX_BYTES);
}

#[test]
fn word_boundaries_padding_and_resource_caps_match_actual_model_queries() {
    for count in [1, 61, 62, 63, 64, 65, 126, 127, 128, 510] {
        let mut o = Ontology::new();
        let names: Vec<_> = (0..count)
            .map(|n| o.interner_mut().intern_concept(&format!("urn:C{n}")))
            .collect();
        let source = Arc::new(o);
        let labels: Vec<_> = (0..count)
            .map(|n| vec![n % 3 == 0, n % 3 == 1, n % 3 == 2])
            .collect();
        let model = checked(&source, labels, 3);
        let mut facts = CheckedFacts::new(&source, 3).unwrap();
        facts.observe(&model, None, MAX_WORK).unwrap();
        let concepts = [
            Concept::Named(names[0]),
            Concept::Named(names[count / 2]),
            Concept::Named(names[count - 1]),
            Concept::Top,
            Concept::Bottom,
        ];
        for a in &concepts {
            for b in &concepts {
                let q = ModelQuery::NotSubsumed(a, b);
                assert_eq!(
                    facts.contains(&source, q),
                    model
                        .witness(&source, q, &QueryLimits::default(), None)
                        .unwrap()
                        .is_some()
                );
            }
        }
        assert!(facts.stats().bytes < MAX_BYTES);
    }
    let mut too_many = Ontology::new();
    for n in 0..511 {
        too_many.interner_mut().intern_concept(&format!("urn:C{n}"));
    }
    assert!(CheckedFacts::new(&Arc::new(too_many), 1).is_none());
    let empty = Arc::new(Ontology::new());
    assert!(CheckedFacts::new(&empty, 0).is_none());
    let boundary = checked(&empty, vec![], MAX_OBJECTS);
    let mut boundary_facts = CheckedFacts::new(&empty, MAX_OBJECTS).unwrap();
    boundary_facts.observe(&boundary, None, MAX_WORK).unwrap();
    assert!(boundary_facts.contains(&empty, ModelQuery::Satisfiable(&Concept::Top)));
    assert!(boundary_facts.stats().bytes < MAX_BYTES);
    assert!(CheckedFacts::new(&empty, MAX_OBJECTS + 1).is_none());
}
