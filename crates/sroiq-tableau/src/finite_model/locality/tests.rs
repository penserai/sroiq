use super::*;
use crate::CancellationToken;
use crate::finite_model::CandidateLimits;
use sroiq_syntax::{Axiom, Role};

fn fixture() -> (Arc<Ontology>, Concept, Concept) {
    let mut source = Ontology::new();
    // Intentionally place an omitted symbol before the query vocabulary.
    let unrelated = source.interner_mut().intern_concept("urn:unrelated");
    let a = Concept::Named(source.interner_mut().intern_concept("urn:A"));
    let b = Concept::Named(source.interner_mut().intern_concept("urn:B"));
    let r = Role::Atomic(source.interner_mut().intern_role("urn:r"));
    source.extend_axioms([
        Axiom::SubClassOf(Concept::Named(unrelated), Concept::Bottom),
        Axiom::DisjointClasses(vec![a.clone(), b.clone()]),
        Axiom::SubClassOf(a.clone(), Concept::exists(r, b.clone())),
    ]);
    (Arc::new(source), a, b)
}

#[test]
fn module_countermodel_is_checked_and_bound_to_the_complete_source() {
    let (source, a, b) = fixture();
    let limits = CandidateLimits::default();
    let budget = Budget::new(&limits, None);
    let result = witness(&source, ModelQuery::NotSubsumed(&a, &b), &budget).unwrap();
    assert!(Arc::ptr_eq(result.model().source(), &source));
    assert_eq!(result.model().object_count(), 2);
    let unrelated = source.interner().get_concept("urn:unrelated").unwrap();
    for object in 0..2 {
        assert!(!result.model().class_member(unrelated, object));
    }
    assert_eq!(result.model().interpretation().classes.len(), 3);
    assert!(result.model().interpretation().individuals.is_empty());
}

#[test]
fn declaration_only_query_root_survives_module_reinterning() {
    let (source, a, _) = fixture();
    let mut source = (*source).clone();
    let absent = Concept::Named(source.interner_mut().intern_concept("urn:absent"));
    let source = Arc::new(source);
    let limits = CandidateLimits::default();
    let result = witness(
        &source,
        ModelQuery::NotSubsumed(&a, &absent),
        &Budget::new(&limits, None),
    )
    .unwrap();
    assert!(Arc::ptr_eq(result.model().source(), &source));
}

#[test]
fn impossible_smaller_carriers_do_not_hide_a_three_object_witness() {
    let mut source = Ontology::new();
    let a = Concept::Named(source.interner_mut().intern_concept("urn:A"));
    let b = Concept::Named(source.interner_mut().intern_concept("urn:B"));
    let c = Concept::Named(source.interner_mut().intern_concept("urn:C"));
    let unrelated = Concept::Named(source.interner_mut().intern_concept("urn:unused"));
    let r = Role::Atomic(source.interner_mut().intern_role("urn:r"));
    // The source needs three distinct objects. Its one-object clauses are
    // contradictory during reduction, before a query solver is invoked.
    source.extend_axioms([
        Axiom::SubClassOf(Concept::Top, Concept::exists(r, a.clone())),
        Axiom::SubClassOf(a.clone(), Concept::exists(r, b.clone())),
        Axiom::SubClassOf(a.clone(), Concept::exists(r, c.clone())),
        Axiom::DisjointClasses(vec![a.clone(), b.clone(), c]),
        Axiom::SubClassOf(unrelated, Concept::Bottom),
    ]);
    let source = Arc::new(source);
    let limits = CandidateLimits::default();
    let result = witness(
        &source,
        ModelQuery::NotSubsumed(&a, &b),
        &Budget::new(&limits, None),
    )
    .unwrap();
    assert_eq!(result.model().object_count(), 3);
    assert!(Arc::ptr_eq(result.model().source(), &source));
}

#[test]
fn bounded_portfolio_reaches_a_four_object_witness() {
    let mut source = Ontology::new();
    let a = Concept::Named(source.interner_mut().intern_concept("urn:A"));
    let b = Concept::Named(source.interner_mut().intern_concept("urn:B"));
    let c = Concept::Named(source.interner_mut().intern_concept("urn:C"));
    let d = Concept::Named(source.interner_mut().intern_concept("urn:D"));
    let unrelated = Concept::Named(source.interner_mut().intern_concept("urn:unused"));
    let r = Role::Atomic(source.interner_mut().intern_role("urn:r"));
    // Each named class is forced nonempty and pairwise disjoint. The first
    // satisfiable carrier therefore has four objects, exercising the bounded
    // continuation after smaller signed-equivalence carriers prove UNSAT.
    source.extend_axioms([
        Axiom::SubClassOf(Concept::Top, Concept::exists(r, a.clone())),
        Axiom::SubClassOf(a.clone(), Concept::exists(r, b.clone())),
        Axiom::SubClassOf(a.clone(), Concept::exists(r, c.clone())),
        Axiom::SubClassOf(a.clone(), Concept::exists(r, d.clone())),
        Axiom::DisjointClasses(vec![a.clone(), b.clone(), c, d]),
        Axiom::SubClassOf(unrelated, Concept::Bottom),
    ]);
    let source = Arc::new(source);
    let limits = CandidateLimits::default();
    let result = witness(
        &source,
        ModelQuery::NotSubsumed(&a, &b),
        &Budget::new(&limits, None),
    )
    .unwrap();
    assert_eq!(result.model().object_count(), 4);
    assert!(Arc::ptr_eq(result.model().source(), &source));
}

#[test]
fn wide_grammar_admission_does_not_charge_a_small_source_as_a_large_one() {
    let (source, a, b) = fixture();
    let limits = CandidateLimits {
        source_nodes: 1_000_000,
        rust_bytes: 512 * 1024,
        ..CandidateLimits::default()
    };
    let query = ModelQuery::NotSubsumed(&a, &b);
    let result = witness(&source, query, &Budget::new(&limits, None)).unwrap();
    assert!(Arc::ptr_eq(result.model().source(), &source));
    let too_small = CandidateLimits {
        source_nodes: 1,
        ..limits
    };
    assert!(matches!(
        witness(&source, query, &Budget::new(&too_small, None)),
        Err(CandidateMiss::Budget)
    ));
}

#[test]
fn entailed_query_and_exhausted_budgets_never_publish_a_model() {
    let (source, a, b) = fixture();
    let limits = CandidateLimits::default();
    assert!(matches!(
        witness(
            &source,
            ModelQuery::NotSubsumed(&a, &a),
            &Budget::new(&limits, None)
        ),
        Err(CandidateMiss::BoundedUnsat)
    ));
    let small = CandidateLimits {
        rust_bytes: 1,
        ..limits.clone()
    };
    assert!(matches!(
        witness(
            &source,
            ModelQuery::NotSubsumed(&a, &b),
            &Budget::new(&small, None)
        ),
        Err(CandidateMiss::Budget)
    ));
    let cancelled = CancellationToken::after_checks(12);
    assert!(matches!(
        witness(
            &source,
            ModelQuery::NotSubsumed(&a, &b),
            &Budget::new(&limits, Some(&cancelled))
        ),
        Err(CandidateMiss::Cancelled)
    ));
    assert!(
        witness(
            &source,
            ModelQuery::NotSubsumed(&a, &b),
            &Budget::new(&limits, None)
        )
        .is_ok()
    );
}

#[test]
fn module_scans_abort_without_returning_partial_ontologies() {
    let (source, a, b) = fixture();
    let Concept::Named(a) = a else { unreachable!() };
    let Concept::Named(b) = b else { unreachable!() };
    let seed = Signature::new().with_concept(a).with_concept(b);
    let mut checks = 0;
    assert!(
        extract_module_with_check(&source, seed.clone(), || {
            checks += 1;
            if checks == 2 { Err(()) } else { Ok(()) }
        })
        .is_err()
    );
    let module = crate::locality::extract_module(&source, seed);
    let mut checks = 0;
    assert!(
        crate::shif::reinterned_module_with_check(&source, &module, || {
            checks += 1;
            if checks == 2 { Err(()) } else { Ok(()) }
        })
        .is_err()
    );
}
