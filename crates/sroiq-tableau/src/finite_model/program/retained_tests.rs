use super::*;
use sroiq_syntax::{Axiom, ConceptName};

fn limits() -> CandidateLimits {
    CandidateLimits {
        time: std::time::Duration::from_secs(10),
        ..CandidateLimits::default()
    }
}
#[test]
fn sealed_cell_scalar_oracle_and_named_only_witnesses_survive_reduction() {
    let mut checked = 0;
    for named_mask in 0..4 {
        for free_mask in 0..4 {
            let mut o = Ontology::new();
            let a = o.interner_mut().intern_concept("urn:A");
            let b = o.interner_mut().intern_concept("urn:B");
            let i = o.interner_mut().intern_individual("urn:i");
            for (bit, c) in [a, b].into_iter().enumerate() {
                let k = Concept::Named(c);
                o.add_axiom(Axiom::ClassAssertion(
                    if named_mask & (1 << bit) != 0 {
                        k.clone()
                    } else {
                        Concept::not(k.clone())
                    },
                    i,
                ));
                o.add_axiom(Axiom::SubClassOf(
                    Concept::not(Concept::one_of(vec![i])),
                    if free_mask & (1 << bit) != 0 {
                        k.clone()
                    } else {
                        Concept::not(k)
                    },
                ));
            }
            let source = Arc::new(o);
            let lim = limits();
            let base = PreparedCandidate::prepare(Arc::clone(&source), &lim, None).unwrap();
            let model = base.find_model(&source, &lim, None).unwrap();
            let extended =
                PreparedCandidate::prepare_with_fresh_objects(Arc::clone(&source), 1, &lim, None)
                    .unwrap();
            assert_eq!(base.free_cell, None);
            assert_eq!(extended.free_cell, None);
            let specialized = extended.specialize_prefix(&model, &lim, None).unwrap();
            assert_eq!(specialized.free_cell, Some(model.object_count()));
            for program in [specialized.reduce_clauses(&lim, None).unwrap(), specialized] {
                assert_eq!(program.free_cell, Some(1));
                let concepts = [
                    Concept::Top,
                    Concept::Bottom,
                    Concept::Named(a),
                    Concept::Named(b),
                ];
                let scalar = |c: usize, mask: usize| match c {
                    0 => true,
                    1 => false,
                    _ => mask & (1 << (c - 2)) != 0,
                };
                let mut solver = sat::RetainedSolver::default();
                for n in (0..20).chain((0..20).rev()) {
                    let (left, right) = if n < 4 {
                        (n, None)
                    } else {
                        ((n - 4) / 4, Some((n - 4) % 4))
                    };
                    let query = right.map_or(ModelQuery::Satisfiable(&concepts[left]), |right| {
                        ModelQuery::NotSubsumed(&concepts[left], &concepts[right])
                    });
                    let allowed = scalar(left, free_mask)
                        && right.is_none_or(|right| !scalar(right, free_mask));
                    let result = program.retained_witness(
                        &mut solver,
                        &source,
                        query,
                        &Budget::new(&lim, None),
                    );
                    assert_eq!(
                        result.is_ok(),
                        allowed,
                        "named={named_mask} free={free_mask} query={n}"
                    );
                    if let Err(miss) = result {
                        assert_eq!(miss, CandidateMiss::BoundedUnsat);
                    }
                    let ordinary_allowed = allowed
                        || (scalar(left, named_mask)
                            && right.is_none_or(|right| !scalar(right, named_mask)));
                    assert_eq!(
                        program.find_witness(&source, query, &lim, None).is_ok(),
                        ordinary_allowed
                    );
                    checked += 1;
                }
                let foreign = Arc::new((*source).clone());
                assert_eq!(
                    program
                        .retained_witness(
                            &mut solver,
                            &foreign,
                            ModelQuery::Satisfiable(&Concept::Top),
                            &Budget::new(&lim, None)
                        )
                        .unwrap_err(),
                    CandidateMiss::Rejected
                );
                assert!(
                    program
                        .cell_assumptions(ModelQuery::Satisfiable(&Concept::Named(
                            ConceptName::from_raw(999)
                        )))
                        .is_err()
                );
                assert!(
                    program
                        .cell_assumptions(ModelQuery::Satisfiable(&Concept::not(Concept::Named(a))))
                        .is_err()
                );
                assert!(
                    program
                        .cell_assumptions(ModelQuery::NotInstance(i, &Concept::Named(a)))
                        .is_err()
                );
            }
        }
    }
    assert_eq!(checked, 1280);
}
