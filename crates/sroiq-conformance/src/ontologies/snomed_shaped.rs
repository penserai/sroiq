//! Synthetic SNOMED-shaped fixture generator.
//!
//! Phase 15 SNOMED-probe (PLAN §15 follow-up): SNOMED CT itself
//! ships under restrictive licensing and is too large to include in
//! the workspace. This module ships a parameterised generator that
//! produces an ontology with the SAME *shape* (TBox structure,
//! axiom-count-per-concept ratio, role-chain density) so the
//! reasoner's scaling behaviour can be probed without a real-world
//! fixture.
//!
//! # Shape
//!
//! - **Tree hierarchy.** `Concept_0` ⊑ `Concept_1` ⊑ … chains up to
//!   a fan-out branching factor (default 4). Tree depth is
//!   `log_4(n_concepts)`. Mirrors SNOMED's "every concept has 1–3
//!   parents" pattern.
//! - **Existential restrictions.** Every other concept gets an
//!   `∃hasPart.Concept_(i+1)` axiom, modelling SNOMED's "Concept ⊑
//!   Concept_With_Property" idiom.
//! - **Single role chain.** `R ∘ R ⊑ R` — the canonical
//!   transitivity axiom, identical to SNOMED's `roleGroup` chain
//!   structure.
//! - **EL-profile only.** No disjunctions, no negations, no
//!   nominals. Routes through the EL fast path under
//!   `services::classify`.
//!
//! # Use
//!
//! ```
//! use sroiq_conformance::ontologies::snomed_shaped;
//! let small = snomed_shaped::build(100);
//! assert!(small.len() >= 100);
//! ```

use sroiq_syntax::{Axiom, Concept, Ontology, Role, SubRoleExpression};

/// Build a synthetic SNOMED-shaped ontology with `n_concepts` named
/// classes plus one role and one role-chain axiom.
///
/// `n_concepts` should be ≥ 4 (the generator emits a 4-ary tree
/// hierarchy). Smaller values still produce a valid ontology, just
/// without much depth.
///
/// # Determinism
///
/// The generator uses no randomness — same `n_concepts` always
/// produces a byte-identical ontology.
#[must_use]
pub fn build(n_concepts: usize) -> Ontology {
    let ns = "http://snomed-shaped/";
    let mut o = Ontology::new();

    // Single role used for every existential restriction + the role
    // chain.
    let r = o.interner_mut().intern_role(&format!("{ns}hasPart"));

    // Pre-mint all concepts so the IDs are stable.
    let concepts: Vec<sroiq_syntax::ConceptName> = (0..n_concepts)
        .map(|i| o.interner_mut().intern_concept(&format!("{ns}C{i:08}")))
        .collect();

    // 4-ary subclass tree: parent of node i is `(i - 1) / 4`.
    // i=0 has no parent (root). i=1..4 → parent 0. i=5..8 → parent 1.
    // etc.
    for (i, &child) in concepts.iter().enumerate().skip(1) {
        let parent_idx = (i - 1) / 4;
        let parent = concepts[parent_idx];
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(child),
            Concept::named(parent),
        ));
    }

    // Existential restrictions on every other concept (i odd):
    // `C_i ⊑ ∃hasPart.C_(i-1)`. Models the "has part" idiom.
    for i in (1..n_concepts).step_by(2) {
        let target = concepts[i - 1];
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(concepts[i]),
            Concept::exists(Role::Atomic(r), Concept::named(target)),
        ));
    }

    // Role chain: hasPart ∘ hasPart ⊑ hasPart (transitivity).
    o.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Chain(vec![Role::Atomic(r), Role::Atomic(r)]),
        Role::Atomic(r),
    ));

    o
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn build_produces_at_least_n_concepts_in_interner() {
        let o = build(100);
        assert!(o.interner().concept_count() >= 100);
    }

    #[test]
    fn build_tree_hierarchy_yields_n_minus_one_subclass_axioms() {
        let n = 16;
        let o = build(n);
        let subclass_count = o
            .axioms()
            .filter(
                |(_, a)| matches!(a, Axiom::SubClassOf(_, sup) if matches!(sup, Concept::Named(_))),
            )
            .count();
        // n-1 tree edges (from i=1..n) — they're all named-named
        // SubClassOf.
        assert_eq!(subclass_count, n - 1);
    }

    #[test]
    fn build_is_deterministic() {
        let a = build(64);
        let b = build(64);
        // FxMap iterates in insertion order; both builds insert in
        // the same order, so axiom slices should match.
        assert_eq!(a.axioms_slice(), b.axioms_slice());
    }
}
