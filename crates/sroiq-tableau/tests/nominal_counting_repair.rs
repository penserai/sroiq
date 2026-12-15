//! Nominal counting is a partition problem here: m r-predecessors of d
//! each have exactly one q-successor, whose q-predecessor block has size n.
//! All and only those block members point by r to d. Thus n must divide m.
use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::{AlchReasoner, CompiledOntology, Consistency, ForallMode};
use std::sync::Arc;

#[test]
fn named_queries_retain_bounds_on_reachable_individuals() {
    use sroiq_tableau::{ReasonerSession, SatisfiabilityResult, SubsumptionResult};
    for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let c = o.interner_mut().intern_concept("C");
        let r = Role::Atomic(o.interner_mut().intern_role("r"));
        let root = o.interner_mut().intern_individual("root");
        o.extend_axioms([
            Axiom::SubClassOf(
                Concept::Named(a),
                Concept::exists(r, Concept::Nominal(root)),
            ),
            Axiom::ClassAssertion(Concept::at_most(0, r.invert(), Concept::Top), root),
        ]);
        let session = ReasonerSession::from_ontology(o)
            .unwrap()
            .with_forall_mode(mode);
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        // A is empty because root cannot have an r-predecessor. Skipping the
        // ABox in a named-class probe loses that bound and produces false SAT.
        assert_eq!(
            session.is_satisfiable(&Concept::Named(a)).unwrap(),
            SatisfiabilityResult::Unsatisfiable
        );
        assert_eq!(
            session.is_named_subsumed_by(a, c).unwrap(),
            SubsumptionResult::Subsumed
        );
        assert_eq!(
            session.is_named_subsumed_by(c, a).unwrap(),
            SubsumptionResult::NotSubsumed
        );
    }
}

#[test]
fn named_continuations_preserve_finite_nominal_capacity() {
    for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
        for witnesses in [3, 4] {
            for injective in [false, true] {
                for overlay in [false, true] {
                    let mut o = Ontology::new();
                    let a = o.interner_mut().intern_concept("A");
                    let b = o.interner_mut().intern_concept("B");
                    let r = Role::Atomic(o.interner_mut().intern_role("r"));
                    let s = Role::Atomic(o.interner_mut().intern_role("s"));
                    let root = o.interner_mut().intern_individual("root");
                    let slots: Vec<_> = ["slot1", "slot2", "slot3"]
                        .into_iter()
                        .map(|name| Concept::Nominal(o.interner_mut().intern_individual(name)))
                        .collect();
                    o.extend_axioms([
                        Axiom::SubClassOf(Concept::Named(b), Concept::exists(r, Concept::Named(a))),
                        Axiom::ClassAssertion(
                            Concept::at_least(witnesses, s, Concept::Named(b)),
                            root,
                        ),
                    ]);
                    if injective {
                        o.add_axiom(Axiom::InverseFunctionalObjectProperty(r));
                    }
                    let bound = Axiom::SubClassOf(Concept::Named(a), Concept::or(slots));
                    let compiled = if overlay {
                        CompiledOntology::compile(o)
                            .unwrap()
                            .extend_with_augmentation(bound)
                    } else {
                        o.add_axiom(bound);
                        CompiledOntology::compile(o).unwrap()
                    };
                    // Four distinct B objects cannot inject into three named
                    // A slots. Without injectivity, they can share one slot.
                    let actual = AlchReasoner::for_compiled(Arc::new(compiled))
                        .with_forall_mode(mode)
                        .check_consistency();
                    assert_eq!(
                        actual,
                        if injective && witnesses > 3 {
                            Consistency::Inconsistent
                        } else {
                            Consistency::Consistent
                        },
                        "witnesses={witnesses} injective={injective} overlay={overlay} mode={mode:?}"
                    );
                }
            }
        }
    }
}

fn grid(m: u32, n: u32, aliases: bool) -> Ontology {
    let mut source = Ontology::new();
    let d = source.interner_mut().intern_individual("urn:d");
    let p = Role::Atomic(source.interner_mut().intern_role("urn:p"));
    let q = Role::Atomic(source.interner_mut().intern_role("urn:q"));
    let r = Role::Atomic(source.interner_mut().intern_role("urn:r"));
    let (qi, ri) = if aliases {
        let qi = Role::Atomic(source.interner_mut().intern_role("urn:qi"));
        let ri = Role::Atomic(source.interner_mut().intern_role("urn:ri"));
        source.extend_axioms([
            Axiom::InverseObjectProperties(q, qi),
            Axiom::InverseObjectProperties(r, ri),
        ]);
        (qi, ri)
    } else {
        (q.invert(), r.invert())
    };
    let block = Concept::exists(p, Concept::Nominal(d));
    source.extend_axioms([
        Axiom::FunctionalObjectProperty(q),
        Axiom::EquivalentClasses(vec![
            Concept::Nominal(d),
            Concept::exactly(m, ri, Concept::Top),
        ]),
        Axiom::EquivalentClasses(vec![block.clone(), Concept::exactly(n, qi, Concept::Top)]),
        Axiom::EquivalentClasses(vec![
            Concept::exists(q, block),
            Concept::exists(r, Concept::Nominal(d)),
        ]),
    ]);
    source
}

#[test]
fn nominal_counting_partitions_match_arithmetic_in_both_role_forms() {
    for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
        for aliases in [false, true] {
            for (m, n) in [(2, 1), (2, 2), (4, 2), (6, 3), (3, 2)] {
                let mut reasoner = AlchReasoner::new(grid(m, n, aliases))
                    .unwrap()
                    .with_forall_mode(mode);
                let actual = reasoner.check_consistency();
                assert_eq!(
                    actual,
                    if m % n == 0 {
                        Consistency::Consistent
                    } else {
                        Consistency::Inconsistent
                    },
                    "m={m} n={n} aliases={aliases} mode={mode:?}"
                );
                assert!(
                    reasoner.search_profile().saturation_iterations < 5_000,
                    "counting completion must precede repeated subtree growth"
                );
            }
        }
    }
}

#[test]
fn qualified_nominal_bounds_have_separate_fresh_roots() {
    for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
        let mut o = Ontology::new();
        let c = o.interner_mut().intern_concept("C");
        let d = o.interner_mut().intern_concept("D");
        let r = Role::Atomic(o.interner_mut().intern_role("r"));
        let s = Role::Atomic(o.interner_mut().intern_role("s"));
        let root = o.interner_mut().intern_individual("root");
        let a = o.interner_mut().intern_individual("a");
        let b = o.interner_mut().intern_individual("b");
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::Named(c),
            Concept::Named(d),
        ]));
        for (class, individual) in [(c, a), (d, b)] {
            o.extend_axioms([
                Axiom::ClassAssertion(Concept::Named(class), individual),
                Axiom::ClassAssertion(Concept::at_most(1, r.invert(), Concept::Named(class)), root),
                Axiom::SubClassOf(
                    Concept::Named(class),
                    Concept::exists(s, Concept::Named(class)),
                ),
                Axiom::SubClassOf(
                    Concept::Named(class),
                    Concept::exists(r, Concept::Nominal(root)),
                ),
            ]);
        }
        // One C root and one disjoint D root suffice. Sharing the NI pool
        // by (root,role,bound) would identify them and reject this model.
        assert_eq!(
            AlchReasoner::new(o)
                .unwrap()
                .with_forall_mode(mode)
                .check_consistency(),
            Consistency::Consistent
        );
    }
}

fn transported_inequality(with_escape: bool) -> Ontology {
    let mut o = Ontology::new();
    let r = Role::Atomic(o.interner_mut().intern_role("r"));
    let [root, a, b, c, x, spare] =
        ["root", "a", "b", "c", "x", "spare"].map(|s| o.interner_mut().intern_individual(s));
    for neighbour in [a, b, c] {
        o.add_axiom(Axiom::ObjectPropertyAssertion(r, root, neighbour));
    }
    o.add_axiom(Axiom::DifferentIndividuals(vec![a, b, x]));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::at_most(2, r, Concept::Top),
        root,
    ));
    o.add_axiom(Axiom::ClassAssertion(
        if with_escape {
            Concept::or([Concept::Nominal(c), Concept::Nominal(spare)])
        } else {
            Concept::Nominal(c)
        },
        x,
    ));
    o
}

#[test]
fn counting_clashes_keep_the_identity_that_transports_inequality() {
    for enabled in [false, true] {
        let mut r = AlchReasoner::new(transported_inequality(true))
            .unwrap()
            .with_counting_search(enabled);
        assert_eq!(r.check_consistency(), Consistency::Consistent);
        assert!(r.search_profile().cdbj_retries > 0);
    }
    let o = transported_inequality(false);
    let proof = sroiq_tableau::services::explain_inconsistency(&o)
        .unwrap()
        .unwrap();
    assert_eq!(proof.used_axioms(), o.axioms().map(|(id, _)| id).collect());
    for (removed, _) in o.axioms() {
        let mut subset = Ontology::with_interner(o.interner().clone());
        for (id, axiom) in o.axioms() {
            if id != removed {
                subset.add_axiom(axiom.clone());
            }
        }
        assert_eq!(
            AlchReasoner::new(subset).unwrap().check_consistency(),
            Consistency::Consistent,
            "removed={removed:?}"
        );
    }
}
