use super::*;
use crate::CancellationToken;
use crate::finite_model::{
    CandidateLimits, Interpretation, QueryLimits, UncheckedModel, validate_model,
};
use sroiq_syntax::IndividualName;

#[test]
fn exhaustive_named_projection_matches_independent_object_semantics_in_both_storages() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:A");
    let private = o.interner_mut().intern_anonymous_concept();
    let b = o.interner_mut().intern_concept("urn:B");
    let c = o.interner_mut().intern_concept("urn:C");
    let i = o.interner_mut().intern_individual("urn:i");
    let j = o.interner_mut().intern_individual("urn:j");
    let source = Arc::new(o);
    let layout = NamedLayout::new(&source).unwrap();
    let concepts = [
        Concept::Named(a),
        Concept::Named(b),
        Concept::Named(c),
        Concept::Top,
        Concept::Bottom,
    ];
    for mask in 0u16..512 {
        for alias in [true, false] {
            let mut classes = vec![vec![false; 3]; 4];
            for (k, name) in [a, b, c].into_iter().enumerate() {
                for x in 0..3 {
                    classes[name.as_u32() as usize][x] = mask & (1 << (k * 3 + x)) != 0;
                }
            }
            let individuals = vec![0, usize::from(!alias)];
            let interpretation = Interpretation {
                objects: 3,
                individuals: individuals.clone(),
                classes: classes.clone(),
                roles: vec![],
                data: vec![],
            };
            let mut model = Arc::new(
                validate_model(
                    &source,
                    UncheckedModel::new(&source, interpretation),
                    &CandidateLimits::default(),
                    None,
                )
                .unwrap()
                .into_owned(Arc::clone(&source))
                .unwrap(),
            );
            for compact in [false, true] {
                if compact {
                    let limits = CandidateLimits::default();
                    let (packed, result) = model.compact_with_budget(&Budget::new(&limits, None));
                    result.unwrap();
                    model = packed;
                    assert!(model.is_compact());
                }
                let limits = CandidateLimits::default();
                let bits = layout.project(&model, &Budget::new(&limits, None)).unwrap();
                let member = |k: usize, x: usize| match concepts[k] {
                    Concept::Named(n) => classes[n.as_u32() as usize][x],
                    Concept::Top => true,
                    Concept::Bottom => false,
                    _ => unreachable!(),
                };
                let check = |query, expected| {
                    assert_eq!(
                        bits.contains(layout.fact(query).unwrap()),
                        expected,
                        "mask={mask}, alias={alias}, compact={compact}, query={query:?}"
                    );
                    assert_eq!(
                        model
                            .witness(&source, query, &QueryLimits::default(), None)
                            .unwrap()
                            .is_some(),
                        expected
                    );
                };
                for x in 0..concepts.len() {
                    check(
                        ModelQuery::Satisfiable(&concepts[x]),
                        (0..3).any(|k| member(x, k)),
                    );
                    for y in 0..concepts.len() {
                        check(
                            ModelQuery::NotSubsumed(&concepts[x], &concepts[y]),
                            (0..3).any(|k| member(x, k) && !member(y, k)),
                        );
                    }
                    for (name, object) in [i, j].into_iter().zip(&individuals) {
                        check(
                            ModelQuery::NotInstance(name, &concepts[x]),
                            !member(x, *object),
                        );
                    }
                }
                assert!(
                    layout
                        .fact(ModelQuery::Satisfiable(&Concept::Named(private)))
                        .is_none()
                );
                assert!(
                    layout
                        .fact(ModelQuery::NotInstance(
                            IndividualName::from_raw(2),
                            &Concept::Top
                        ))
                        .is_none()
                );
            }
        }
    }
}

#[test]
fn projection_source_cancellation_work_and_size_limits_decline_without_partial_results() {
    let mut source = Ontology::new();
    source.interner_mut().intern_concept("urn:A");
    let source = Arc::new(source);
    let interpretation = Interpretation {
        objects: 1,
        individuals: vec![],
        classes: vec![vec![true]],
        roles: vec![],
        data: vec![],
    };
    let model = Arc::new(
        validate_model(
            &source,
            UncheckedModel::new(&source, interpretation),
            &CandidateLimits::default(),
            None,
        )
        .unwrap()
        .into_owned(Arc::clone(&source))
        .unwrap(),
    );
    let layout = NamedLayout::new(&source).unwrap();
    let foreign = NamedLayout::new(&Arc::new((*source).clone())).unwrap();
    let limits = CandidateLimits::default();
    assert!(matches!(
        foreign.project(&model, &Budget::new(&limits, None)),
        Err(CandidateMiss::Unsupported)
    ));
    let limits = CandidateLimits {
        operations: 0,
        ..CandidateLimits::default()
    };
    assert!(matches!(
        layout.project(&model, &Budget::new(&limits, None)),
        Err(CandidateMiss::Budget)
    ));
    let token = CancellationToken::new();
    token.cancel();
    let limits = CandidateLimits::default();
    assert!(matches!(
        layout.project(&model, &Budget::new(&limits, Some(&token))),
        Err(CandidateMiss::Cancelled)
    ));
    assert!(layout.project(&model, &Budget::new(&limits, None)).is_ok());
    let no_bytes = CandidateLimits {
        rust_bytes: 0,
        ..CandidateLimits::default()
    };
    assert!(matches!(
        layout.project(&model, &Budget::new(&no_bytes, None)),
        Err(CandidateMiss::Budget)
    ));
    let mut large = Ontology::new();
    for n in 0..MAX_CLASSES {
        large.interner_mut().intern_concept(&format!("urn:C{n}"));
    }
    assert!(matches!(
        NamedLayout::new(&Arc::new(large)),
        Err(CandidateMiss::Budget)
    ));
    let mut large = Ontology::new();
    for n in 0..MAX_INDIVIDUALS + 1 {
        large.interner_mut().intern_individual(&format!("urn:i{n}"));
    }
    assert!(matches!(
        NamedLayout::new(&Arc::new(large)),
        Err(CandidateMiss::Budget)
    ));
}
