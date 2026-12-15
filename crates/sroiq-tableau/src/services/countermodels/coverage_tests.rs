use super::*;
use crate::finite_model::{Interpretation, UncheckedModel, validate_model};
use sroiq_syntax::{Concept, ConceptName, IndividualName};
use std::collections::BTreeSet;

fn source() -> Arc<Ontology> {
    let mut o = Ontology::new();
    for name in ["urn:A", "urn:B", "urn:C"] {
        o.interner_mut().intern_concept(name);
    }
    o.interner_mut().intern_individual("urn:i");
    o.interner_mut().intern_individual("urn:alias");
    o.interner_mut().intern_role("urn:r");
    Arc::new(o)
}
fn model(source: &Arc<Ontology>, mask: u16, role: bool) -> Arc<OwnedValidatedModel> {
    let interpretation = Interpretation {
        objects: 3,
        individuals: vec![0, 0],
        classes: (0..3)
            .map(|a| (0..3).map(|x| mask & (1 << (a * 3 + x)) != 0).collect())
            .collect(),
        roles: vec![if role {
            BTreeSet::from([(0, 0)])
        } else {
            BTreeSet::new()
        }],
        data: vec![],
    };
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
fn budget_limits() -> CandidateLimits {
    CandidateLimits {
        time: Duration::from_secs(2),
        ..CandidateLimits::default()
    }
}
fn assert_counts(retained: &Retained) {
    let index = retained.coverage.as_ref().unwrap();
    let mut counts = vec![0u16; index.layout.facts()];
    // Independent recount through the ordinary checked query evaluator.
    let cs = [
        Concept::Named(ConceptName::from_raw(0)),
        Concept::Named(ConceptName::from_raw(1)),
        Concept::Named(ConceptName::from_raw(2)),
        Concept::Top,
        Concept::Bottom,
    ];
    for entry in &retained.models {
        for a in &cs {
            let mut queries = vec![ModelQuery::Satisfiable(a)];
            queries.extend(cs.iter().map(|b| ModelQuery::NotSubsumed(a, b)));
            queries.extend((0..2).map(|i| ModelQuery::NotInstance(IndividualName::from_raw(i), a)));
            for query in queries {
                if entry
                    .model
                    .witness(entry.model.source(), query, &QueryLimits::default(), None)
                    .unwrap()
                    .is_some()
                {
                    counts[index.layout.fact(query).unwrap()] += 1;
                }
            }
        }
    }
    assert_eq!(counts, index.counts);
    for (i, count) in counts.into_iter().enumerate() {
        assert_eq!(index.unique[i / 64] & (1 << (i % 64)) != 0, count == 1);
    }
    assert!(retained.estimated_bytes() <= MAX_RETAINED_BYTES);
    assert!(retained.coverage_stats.peak_estimated_bytes <= MAX_RETAINED_BYTES);
}

#[test]
fn complementary_anonymous_witness_survives_fifo_churn_and_redundant_incoming_can_decline() {
    let source = source();
    let rare = model(&source, 2, false); // A only on unnamed object 1
    let ordinary = model(&source, 0, false);
    let redundant = model(&source, 0, true); // different role, identical named coverage
    let mut covered = Retained::default();
    let mut fifo = Retained::default();
    for model in [&rare, &ordinary, &redundant] {
        covered.insert_model(Arc::clone(model), 2, true).unwrap();
        fifo.insert_model(Arc::clone(model), 2, false).unwrap();
    }
    assert!(covered.models.iter().any(|m| Arc::ptr_eq(&m.model, &rare)));
    assert!(!fifo.models.iter().any(|m| Arc::ptr_eq(&m.model, &rare)));
    assert_counts(&covered);
    let mut single = Retained::default();
    single.insert_model(Arc::clone(&rare), 1, true).unwrap();
    assert_eq!(single.insert_model(redundant, 1, true).unwrap(), (false, 0));
    assert!(Arc::ptr_eq(&single.models[0].model, &rare));
    assert_counts(&single);
    let a = Concept::Named(ConceptName::from_raw(0));
    let limits = budget_limits();
    let hits = covered
        .query_models(
            &source,
            ModelQuery::Satisfiable(&a),
            &Budget::new(&limits, None),
        )
        .unwrap();
    assert_eq!(hits.len(), 1);
    assert!(
        hits[0]
            .witness(
                &source,
                ModelQuery::Satisfiable(&a),
                &QueryLimits::default(),
                None
            )
            .unwrap()
            .is_some()
    );
}

#[test]
fn random_admissions_removals_duplicates_and_128_owners_match_independent_recounts() {
    let source = source();
    let mut cache = Retained::default();
    let mut seed = 0x78a4u64;
    for _ in 0..80 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        cache
            .insert_model(
                model(&source, (seed % 512) as u16, seed & 512 != 0),
                8,
                true,
            )
            .unwrap();
        assert!(cache.models.len() <= 8);
        assert_counts(&cache);
    }
    let duplicate = Arc::clone(&cache.models[0].model);
    let before = cache.models.len();
    let duplicates = cache.coverage_stats.duplicates;
    cache.insert_model(duplicate, 8, true).unwrap();
    assert_eq!(cache.models.len(), before);
    assert_eq!(cache.coverage_stats.duplicates, duplicates + 1);
    let mut cache = Retained::default();
    for mask in 0..129 {
        cache
            .insert_model(model(&source, mask, false), 128, true)
            .unwrap();
    }
    assert_eq!(cache.models.len(), 128);
    assert_counts(&cache); // shared Top fact count is exactly 128, not an 8-bit wrap
}

#[test]
fn stable_ties_source_boundaries_and_query_cancellation_are_conservative() {
    let source = source();
    let old = model(&source, 0, false);
    let new = model(&source, 0, true);
    let mut cache = Retained::default();
    cache.insert_model(old, 1, true).unwrap();
    cache.insert_model(Arc::clone(&new), 1, true).unwrap();
    assert!(Arc::ptr_eq(&cache.models[0].model, &new));
    assert_counts(&cache);
    let limits = budget_limits();
    let token = CancellationToken::new();
    token.cancel();
    assert!(matches!(
        cache.query_models(
            &source,
            ModelQuery::Satisfiable(&Concept::Top),
            &Budget::new(&limits, Some(&token))
        ),
        Err(CandidateMiss::Cancelled)
    ));
    assert_eq!(
        cache
            .query_models(
                &source,
                ModelQuery::Satisfiable(&Concept::Top),
                &Budget::new(&limits, None)
            )
            .unwrap()
            .len(),
        1
    );
    assert!(
        cache
            .query_models(
                &Arc::new((*source).clone()),
                ModelQuery::Satisfiable(&Concept::Top),
                &Budget::new(&limits, None)
            )
            .unwrap()
            .is_empty()
    );
    assert!(cache.coverage_stats.source_rejections > 0);
}

#[test]
fn byte_peak_and_counter_overflow_decline_before_publishing_inconsistent_index() {
    let source = source();
    let layout = NamedLayout::new(&source).unwrap();
    let limits = budget_limits();
    let budget = Budget::new(&limits, None);
    let projection = layout.project(&model(&source, 2, false), &budget).unwrap();
    let mut index = CoverageIndex::new(layout, &budget).unwrap();
    index.counts.fill(u16::MAX);
    assert!(matches!(
        index.update(&projection, true, &budget),
        Err(CandidateMiss::Budget)
    ));
    let mut cache = Retained::default();
    cache
        .insert_model(model(&source, 2, false), 2, true)
        .unwrap();
    cache.coverage.as_mut().unwrap().counts.fill(u16::MAX);
    cache
        .insert_model(model(&source, 0, true), 2, true)
        .unwrap();
    assert!(cache.coverage.is_none());
    assert!(cache.models.iter().all(|m| m.projection.is_none()));
    assert_eq!(cache.models.len(), 2);
    assert_eq!(cache.coverage_stats.selection_misses, 1);
    // An artificially exhausted accounting envelope must take the safe FIFO
    // path without first allocating a quadratic index.
    let mut retained = Retained {
        model_bytes: MAX_RETAINED_BYTES,
        ..Retained::default()
    };
    assert!(matches!(
        retained.insert_model(model(&source, 2, false), 1, true),
        Err(CandidateMiss::Budget)
    ));
    assert!(retained.coverage.is_none());
}

#[test]
fn admission_inherits_parent_work_deadline_and_cancellation_then_retries_cleanly() {
    let source = source();
    let mut retained = Retained::default();
    let limits = CandidateLimits {
        operations: 0,
        time: Duration::from_secs(1),
        ..CandidateLimits::default()
    };
    let parent = Budget::new(&limits, None);
    assert!(matches!(
        retained.insert_model_budget(model(&source, 2, false), 2, true, Some(&parent)),
        Err(CandidateMiss::Budget)
    ));
    assert!(parent.work.get() > 0);
    assert!(retained.models.is_empty() && retained.coverage.is_none());
    let limits = CandidateLimits {
        time: Duration::ZERO,
        ..CandidateLimits::default()
    };
    assert!(matches!(
        retained.insert_model_budget(
            model(&source, 2, false),
            2,
            true,
            Some(&Budget::new(&limits, None))
        ),
        Err(CandidateMiss::Budget)
    ));
    let limits = budget_limits();
    let cancelled = CancellationToken::new();
    cancelled.cancel();
    assert!(matches!(
        retained.insert_model_budget(
            model(&source, 2, false),
            2,
            true,
            Some(&Budget::new(&limits, Some(&cancelled)))
        ),
        Err(CandidateMiss::Cancelled)
    ));
    let parent = Budget::new(&limits, None);
    retained
        .insert_model_budget(model(&source, 2, false), 2, true, Some(&parent))
        .unwrap();
    assert!(parent.work.get() > 0 && parent.bytes.get() > 0);
    assert_counts(&retained);
}

#[test]
fn full_portfolio_lookup_reserves_work_and_scratch_then_recovers_from_resource_misses() {
    let source = source();
    for coverage in [false, true] {
        let mut cache = Retained::default();
        for mask in 0..MAX_MODEL_CAPACITY {
            cache
                .insert_model(
                    model(&source, mask as u16, false),
                    MAX_MODEL_CAPACITY,
                    coverage,
                )
                .unwrap();
        }
        assert_eq!(cache.models.len(), MAX_MODEL_CAPACITY);
        let counts = cache.coverage.as_ref().map(|index| index.counts.clone());
        let scratch = MAX_MODEL_CAPACITY * size_of::<Arc<OwnedValidatedModel>>();
        let query = ModelQuery::Satisfiable(&Concept::Top);
        for limits in [
            CandidateLimits {
                operations: MAX_MODEL_CAPACITY - 1,
                ..budget_limits()
            },
            CandidateLimits {
                rust_bytes: scratch - 1,
                ..budget_limits()
            },
            CandidateLimits {
                time: Duration::ZERO,
                ..budget_limits()
            },
        ] {
            assert!(matches!(
                cache.query_models(&source, query, &Budget::new(&limits, None)),
                Err(CandidateMiss::Budget)
            ));
            assert_eq!(cache.models.len(), MAX_MODEL_CAPACITY);
            assert_eq!(
                cache.coverage.as_ref().map(|index| &index.counts),
                counts.as_ref()
            );
        }
        let limits = CandidateLimits {
            operations: MAX_MODEL_CAPACITY,
            rust_bytes: scratch,
            ..budget_limits()
        };
        let cancelled = CancellationToken::new();
        cancelled.cancel();
        assert!(matches!(
            cache.query_models(&source, query, &Budget::new(&limits, Some(&cancelled))),
            Err(CandidateMiss::Cancelled)
        ));
        let budget = Budget::new(&limits, None);
        let selected = cache.query_models(&source, query, &budget).unwrap();
        assert_eq!(budget.work.get(), MAX_MODEL_CAPACITY);
        assert_eq!(budget.bytes.get(), scratch);
        assert_eq!(selected.len(), MAX_MODEL_CAPACITY);
        for (selected, retained) in selected.iter().zip(&cache.models) {
            assert!(Arc::ptr_eq(selected, &retained.model));
            assert!(
                selected
                    .witness(&source, query, &QueryLimits::default(), None)
                    .unwrap()
                    .is_some()
            );
        }
    }
}
