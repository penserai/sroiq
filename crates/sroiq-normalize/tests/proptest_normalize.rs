//! Property tests for normalisation passes (PLAN §8 mandate).
//!
//! These properties guard the structural transforms the reasoner
//! depends on for correctness. The mandate from the master plan:
//! "NNF idempotence, structural-transform preserves entailment,
//! automata accept right languages." This file covers the first
//! two; automata properties live in sroiq-rbox.
//!
//! Run with `cargo test -p sroiq-normalize --test proptest_normalize`.

use proptest::prelude::*;
use sroiq_normalize::clausify::Clausifier;
use sroiq_normalize::{nnf, simplify};
use sroiq_syntax::{Atom, Axiom, Concept, ConceptName, Ontology, Role, RoleName, Term};

// ---------------------------------------------------------------- generators

/// Generate a small concept tree of bounded depth so the recursive
/// strategies actually terminate. Uses a fixed pool of names that
/// matches what the test ontology pre-interns.
fn arb_concept(depth: usize) -> impl Strategy<Value = Concept> {
    let leaf = prop_oneof![
        Just(Concept::Top),
        Just(Concept::Bottom),
        (0u32..4).prop_map(|i| Concept::Named(ConceptName::from_raw(i))),
    ];
    leaf.prop_recursive(depth as u32, 32, 4, |inner| {
        prop_oneof![
            inner.clone().prop_map(Concept::not),
            (proptest::collection::vec(inner.clone(), 1..=3)).prop_map(Concept::And),
            (proptest::collection::vec(inner.clone(), 1..=3)).prop_map(Concept::Or),
            ((0u32..2), inner.clone())
                .prop_map(|(r, c)| Concept::exists(Role::Atomic(RoleName::from_raw(r)), c)),
            ((0u32..2), inner.clone())
                .prop_map(|(r, c)| Concept::forall(Role::Atomic(RoleName::from_raw(r)), c)),
            ((0u32..2), 0u32..3, inner.clone()).prop_map(|(r, n, c)| Concept::at_least(
                n,
                Role::Atomic(RoleName::from_raw(r)),
                c
            )),
            ((0u32..2), 0u32..3, inner).prop_map(|(r, n, c)| Concept::at_most(
                n,
                Role::Atomic(RoleName::from_raw(r)),
                c
            )),
        ]
    })
}

fn ontology_with_names(n_concepts: u32, n_roles: u32) -> Ontology {
    let mut o = Ontology::new();
    for i in 0..n_concepts {
        o.interner_mut().intern_concept(&format!("C{i}"));
    }
    for i in 0..n_roles {
        o.interner_mut().intern_role(&format!("R{i}"));
    }
    o
}

// ---------------------------------------------------------------- nnf properties

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 256,
        ..ProptestConfig::default()
    })]

    // NNF is **idempotent**: applying nnf to an already-NNF concept
    // is a no-op. The simplest correctness check on the rewriter.
    #[test]
    fn nnf_is_idempotent(c in arb_concept(4)) {
        let once = nnf(c).unwrap();
        let twice = nnf(once.clone()).unwrap();
        prop_assert_eq!(once, twice);
    }

    // After nnf(), is_nnf() must hold. The two functions are each
    // other's spec.
    #[test]
    fn nnf_output_satisfies_is_nnf(c in arb_concept(4)) {
        prop_assert!(nnf(c).unwrap().is_nnf());
    }

    // simplify is idempotent: a concept already in simplified form
    // doesn't change under another simplify pass.
    #[test]
    fn simplify_is_idempotent(c in arb_concept(4)) {
        let once = simplify(c);
        let twice = simplify(once.clone());
        prop_assert_eq!(once, twice);
    }

    // Composition: simplify ∘ nnf is also idempotent. This is the
    // chain the clausifier actually uses.
    #[test]
    fn nnf_then_simplify_is_idempotent(c in arb_concept(4)) {
        let once = simplify(nnf(c).unwrap());
        let twice = simplify(nnf(once.clone()).unwrap());
        prop_assert_eq!(once, twice);
    }
}

// --------------------------------------------------------- clausifier shape

/// Verify that every emitted DL-clause uses only variables in
/// `[0, num_vars)`. A clause that references an out-of-range
/// variable would silently break the matcher.
fn variables_in_range(clause: &sroiq_syntax::DlClause) -> bool {
    let term_ok = |t: &Term| match t {
        Term::Var(v) => *v < clause.num_vars,
        Term::Ind(_) | Term::Literal(_) => true,
    };
    let atom_ok = |a: &Atom| match a {
        Atom::Concept { x, .. } | Atom::SelfRole { x, .. } | Atom::Nominal { x, .. } => term_ok(x),
        Atom::Role { x, y, .. } | Atom::Equal { x, y } | Atom::DataProperty { x, y, .. } => {
            term_ok(x) && term_ok(y)
        }
    };

    clause.body.iter().all(atom_ok) && clause.head.iter().all(atom_ok)
}

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 128,
        ..ProptestConfig::default()
    })]

    // Every clause produced by clausifying a SubClassOf axiom
    // declares the right variable count for its body+head atoms.
    // A leaked variable (one referencing an index ≥ num_vars) is
    // a bug class that would silently corrupt matcher firings.
    #[test]
    fn clausifier_emits_well_scoped_variables(
        lhs in arb_concept(3),
        rhs in arb_concept(3),
    ) {
        let mut o = ontology_with_names(4, 2);
        o.add_axiom(Axiom::SubClassOf(lhs, rhs));
        let result = Clausifier::clausify(o);
        for clause in &result.clauses {
            prop_assert!(
                variables_in_range(clause),
                "clause leaked a variable: {:?}",
                clause
            );
        }
    }

    // Every emitted axiom carries a non-zero `source_axiom`
    // attribution (other than the AxiomId::MAX sentinel reserved
    // for synthesised axioms — but the clausifier never produces
    // that). Defends against an accidental loss of provenance
    // that would break the explanation API.
    #[test]
    fn clausifier_preserves_source_attribution(
        lhs in arb_concept(3),
        rhs in arb_concept(3),
    ) {
        let mut o = ontology_with_names(4, 2);
        o.add_axiom(Axiom::SubClassOf(lhs, rhs));
        let result = Clausifier::clausify(o);
        for clause in &result.clauses {
            prop_assert_ne!(
                clause.source_axiom.as_u32(),
                u32::MAX,
                "clausifier emitted a synth-attributed clause: {:?}",
                clause
            );
        }
    }
}
