//! Constructive modal-depth oracles, independent of the candidate SAT encoding.
use super::*;
use sroiq_syntax::{Axiom, Concept, ConceptName, Ontology, Role, RoleName};
use std::sync::Arc;

struct Fixture {
    source: Arc<Ontology>,
    a: ConceptName,
    b: ConceptName,
    depths: Vec<ConceptName>,
    role: RoleName,
}

fn fixture(depth: usize) -> Fixture {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("urn:periodic:A");
    let b = source.interner_mut().intern_concept("urn:periodic:B");
    let depths: Vec<_> = (0..=depth)
        .map(|i| {
            source
                .interner_mut()
                .intern_concept(&format!("urn:periodic:D{i}"))
        })
        .collect();
    let role = source.interner_mut().intern_role("urn:periodic:r");
    let individual = source.interner_mut().intern_individual("urn:periodic:i");
    source.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::Named(depths[0]),
        Concept::and([Concept::Named(a), Concept::Named(b)]),
    ]));
    for pair in depths.windows(2) {
        source.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::Named(pair[1]),
            Concept::and([
                Concept::forall(Role::Atomic(role), Concept::Named(pair[0])),
                Concept::exists(Role::Atomic(role), Concept::Named(pair[0])),
            ]),
        ]));
    }
    source.extend_axioms([
        Axiom::ClassAssertion(Concept::Named(depths[depth]), individual),
        Axiom::ObjectPropertyAssertion(Role::Atomic(role), individual, individual),
    ]);
    Fixture {
        source: Arc::new(source),
        a,
        b,
        depths,
        role,
    }
}

fn periodic_interpretation(f: &Fixture, period: usize) -> Interpretation {
    assert!(period > 0);
    let objects = period + 1;
    let signature = f.source.interner();
    let mut model = Interpretation {
        objects,
        individuals: vec![0; signature.individual_count()],
        classes: vec![vec![false; objects]; signature.concept_count()],
        roles: vec![Default::default(); signature.role_count()],
        data: vec![Default::default(); signature.data_property_count()],
    };
    // The named self-loop component satisfies every depth. The free cycle has
    // A true at one vertex, B everywhere; Di rotates the marked vertex by i.
    model.classes[f.a.as_u32() as usize][0] = true;
    model.classes[f.a.as_u32() as usize][1] = true;
    model.classes[f.b.as_u32() as usize].fill(true);
    for (depth, name) in f.depths.iter().enumerate() {
        let row = &mut model.classes[name.as_u32() as usize];
        row[0] = true;
        for (object, truth) in row.iter_mut().enumerate().skip(1) {
            *truth = (object - 1 + depth) % period == 0;
        }
    }
    let edges = &mut model.roles[f.role.as_u32() as usize];
    edges.insert((0, 0));
    edges.extend((1..=period).map(|object| (object, object % period + 1)));
    model
}

fn checked_periodic_model(f: &Fixture, period: usize) -> Arc<OwnedValidatedModel> {
    checked_periodic_model_with_mark(f, period, false)
}

fn checked_periodic_model_with_mark(
    f: &Fixture,
    period: usize,
    mark_b: bool,
) -> Arc<OwnedValidatedModel> {
    let mut interpretation = periodic_interpretation(f, period);
    if mark_b {
        interpretation
            .classes
            .swap(f.a.as_u32() as usize, f.b.as_u32() as usize);
    }
    let checked = validate_model(
        &f.source,
        UncheckedModel::new(&f.source, interpretation),
        &CandidateLimits::default(),
        None,
    )
    .unwrap();
    Arc::new(checked.into_owned(Arc::clone(&f.source)).unwrap())
}

fn separates(f: &Fixture, model: &Arc<OwnedValidatedModel>, left: usize, right: usize) -> bool {
    model
        .witness(
            &f.source,
            ModelQuery::NotSubsumed(
                &Concept::Named(f.depths[left]),
                &Concept::Named(f.depths[right]),
            ),
            &QueryLimits::default(),
            None,
        )
        .unwrap()
        .is_some()
}

#[test]
fn small_periodic_models_witness_every_distinct_depth_pair() {
    let f = fixture(16);
    let models: Vec<_> = [2, 3, 5]
        .into_iter()
        .map(|period| checked_periodic_model(&f, period))
        .collect();
    let mut witnessed = 0;
    for left in 0..=16 {
        for right in 0..=16 {
            let found = models.iter().any(|model| separates(&f, model, left, right));
            assert_eq!(found, left != right, "D{left} / D{right}");
            witnessed += usize::from(found);
        }
    }
    assert_eq!(witnessed, 272);
    assert!(models.iter().all(|model| model.object_count() <= 6));
    let mut erased = periodic_interpretation(&f, 5);
    for row in &mut erased.classes {
        row.fill(false);
    }
    assert!(
        validate_model(
            &f.source,
            UncheckedModel::new(&f.source, erased),
            &CandidateLimits::default(),
            None,
        )
        .is_err()
    );
}

#[test]
fn fixed_topologies_can_miss_denials_that_fit_the_same_carrier_cap() {
    let f = fixture(31);
    let mut models: Vec<_> = [2, 3, 5]
        .into_iter()
        .map(|period| checked_periodic_model(&f, period))
        .collect();
    let mut missing = Vec::new();
    for left in 0..=31 {
        for right in 0..=31 {
            if left != right && !models.iter().any(|model| separates(&f, model, left, right)) {
                missing.push((left, right));
            }
        }
    }
    assert_eq!(missing, [(0, 30), (1, 31), (30, 0), (31, 1)]);
    // A period-four model fits within six objects too. Carrier size does not
    // imply that a restricted topology portfolio explores the same space.
    models.push(checked_periodic_model(&f, 4));
    for left in 0..=31 {
        for right in 0..=31 {
            assert_eq!(
                models.iter().any(|model| separates(&f, model, left, right)),
                left != right,
                "D{left} / D{right}"
            );
        }
    }
}

#[test]
fn periodic_witnesses_preserve_positive_denials_and_exact_source_ownership() {
    let f = fixture(6);
    let model = checked_periodic_model(&f, 3);
    let original_clone = Arc::new((*f.source).clone());
    for right in [f.a, f.b] {
        let left = Concept::Named(f.depths[0]);
        let right = Concept::Named(right);
        let denial = ModelQuery::NotSubsumed(&left, &right);
        assert!(
            model
                .witness(&f.source, denial, &QueryLimits::default(), None)
                .unwrap()
                .is_none()
        );
        assert!(
            model
                .witness(&original_clone, denial, &QueryLimits::default(), None)
                .is_err()
        );
    }
}

#[test]
fn tiny_models_cover_the_complete_declared_taxonomy_frontier() {
    for (depth, periods, expected) in [(16, vec![2, 3, 5], 340), (31, vec![2, 3, 4, 5], 1120)] {
        let f = fixture(depth);
        let mut models = Vec::new();
        for period in periods {
            for mark_b in [false, true] {
                models.push(checked_periodic_model_with_mark(&f, period, mark_b));
            }
        }
        let names: Vec<_> = [f.a, f.b]
            .into_iter()
            .chain(f.depths.iter().copied())
            .collect();
        let mut witnessed = 0;
        for &left in &names {
            for &right in &names {
                let left_expression = Concept::Named(left);
                let right_expression = Concept::Named(right);
                let found = models.iter().any(|model| {
                    model
                        .witness(
                            &f.source,
                            ModelQuery::NotSubsumed(&left_expression, &right_expression),
                            &QueryLimits::default(),
                            None,
                        )
                        .unwrap()
                        .is_some()
                });
                // The only nonreflexive positive named pairs come directly
                // from the original D0 = A and B axiom. Every other pair has
                // an explicit, source-validated countermodel above.
                let positive =
                    left == right || (left == f.depths[0] && [f.a, f.b].contains(&right));
                assert_eq!(found, !positive, "depth={depth}: {left:?} / {right:?}");
                witnessed += usize::from(found);
            }
            assert!(
                models[0]
                    .witness(
                        &f.source,
                        ModelQuery::Satisfiable(&Concept::Named(left)),
                        &QueryLimits::default(),
                        None,
                    )
                    .unwrap()
                    .is_some()
            );
        }
        assert_eq!(witnessed, expected);
        assert!(models.iter().all(|model| model.object_count() <= 6));
    }
}

#[test]
fn small_source_admission_is_bounded_by_structure_and_complete_grammar() {
    assert!(small_source_admissible(&fixture(16).source));
    assert!(small_source_admissible(&fixture(31).source));
    let mut unresolved = (*fixture(3).source).clone();
    unresolved.add_import("urn:periodic:unresolved");
    assert!(!small_source_admissible(&unresolved));
    let mut wide = Ontology::new();
    wide.add_axiom(Axiom::EquivalentClasses(vec![Concept::Top; 2_049]));
    assert!(!small_source_admissible(&wide));
    let mut deep = Ontology::new();
    let role = deep.interner_mut().intern_role("urn:renamed:edge");
    let mut expression = Concept::Top;
    for _ in 0..130 {
        expression = Concept::forall(Role::Atomic(role), expression);
    }
    deep.add_axiom(Axiom::SubClassOf(Concept::Top, expression));
    assert!(!small_source_admissible(&deep));
    let mut large_signature = Ontology::new();
    for i in 0..129 {
        large_signature
            .interner_mut()
            .intern_concept(&format!("urn:renamed:{i}"));
    }
    assert!(!small_source_admissible(&large_signature));
    let mut data = Ontology::new();
    data.interner_mut()
        .intern_data_property("urn:renamed:value");
    assert!(!small_source_admissible(&data));
}
