//! Property tests for the locality module (Phase 6 chunk 3).
//!
//! Locality is a syntactic, recursive predicate; getting it wrong
//! silently corrupts module extraction, which in turn breaks every
//! per-query optimisation that depends on it. The Cuenca Grau et
//! al. 2008 theorem gives us two structural properties we can
//! check on arbitrary axioms / signatures:
//!
//! 1. **Locality is anti-monotone in the signature.** As the
//!    signature grows (more "real" symbols, fewer mapped to ⊥),
//!    fewer axioms remain ⊥-local. So
//!    `is_axiom_locally_bot(α, Σ ⊆ Σ')` ⇒ `is_axiom_locally_bot(α, Σ)`
//!    is *not* the right direction; the right one is
//!    `is_axiom_locally_bot(α, Σ_big) ⇒ is_axiom_locally_bot(α, Σ_small)`
//!    when `Σ_small ⊆ Σ_big`. (Smaller signature ⇒ more aggressive
//!    substitution ⇒ more axioms become tautologies.)
//!
//! 2. **Module extraction is monotone in the seed signature.** If
//!    `Σ ⊆ Σ'`, then `extract_module(O, Σ) ⊆ extract_module(O, Σ')`.
//!    Adding more seed symbols can only pull in more axioms, never
//!    fewer.

use proptest::prelude::*;
use sroiq_syntax::{Axiom, Concept, ConceptName, Ontology, Role, RoleName};
use sroiq_tableau::locality::{Signature, extract_module, is_axiom_locally_bot};

// ---------------------------------------------------------------- helpers

fn cn_pool(o: &mut Ontology, n: usize) -> Vec<ConceptName> {
    (0..n)
        .map(|i| o.interner_mut().intern_concept(&format!("C{i}")))
        .collect()
}

fn rn_pool(o: &mut Ontology, n: usize) -> Vec<RoleName> {
    (0..n)
        .map(|i| o.interner_mut().intern_role(&format!("R{i}")))
        .collect()
}

/// Build a small, varied ontology from a seed: a list of
/// `SubClassOf` axioms over `n_concepts` concepts and `n_roles`
/// roles. The shapes cover atomic, intersection, and existential
/// constructors — enough to exercise every branch of the locality
/// predicates.
fn synthesize_ontology(n_concepts: usize, n_roles: usize, axiom_seed: u64) -> Ontology {
    let mut o = Ontology::new();
    let cs = cn_pool(&mut o, n_concepts.max(2));
    let rs = rn_pool(&mut o, n_roles.max(1));
    let mut state = axiom_seed;
    let n_axioms = (axiom_seed % 12 + 4) as usize;
    for _ in 0..n_axioms {
        // Linear-congruential mixing to produce a deterministic
        // stream of axiom shapes from the seed.
        state = state.wrapping_mul(1664525).wrapping_add(1013904223);
        let lhs_idx = (state as usize) % cs.len();
        state = state.wrapping_mul(1664525).wrapping_add(1013904223);
        let rhs_idx = (state as usize) % cs.len();
        state = state.wrapping_mul(1664525).wrapping_add(1013904223);
        let shape = state % 4;
        state = state.wrapping_mul(1664525).wrapping_add(1013904223);
        let role_idx = (state as usize) % rs.len();
        let lhs = Concept::Named(cs[lhs_idx]);
        let rhs = match shape {
            0 => Concept::Named(cs[rhs_idx]),
            1 => Concept::and([Concept::Named(cs[rhs_idx]), Concept::Named(cs[lhs_idx])]),
            2 => Concept::exists(Role::Atomic(rs[role_idx]), Concept::Named(cs[rhs_idx])),
            _ => Concept::Top,
        };
        o.add_axiom(Axiom::SubClassOf(lhs, rhs));
    }
    o
}

fn signature_from_indices(
    o: &Ontology,
    concept_indices: &[usize],
    role_indices: &[usize],
) -> Signature {
    let mut sig = Signature::new();
    for &i in concept_indices {
        if i < o.interner().concept_count() {
            sig.add_concept(ConceptName::from_raw(i as u32));
        }
    }
    for &i in role_indices {
        if i < o.interner().role_count() {
            sig.add_role(RoleName::from_raw(i as u32));
        }
    }
    sig
}

// ---------------------------------------------------------------- properties

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 256,
        ..ProptestConfig::default()
    })]

    // Locality is **anti-monotone** in the signature: shrinking
    // the signature can only *add* locality (never remove it).
    // Stated positively: if α is locally-⊥ under the bigger sig,
    // it must remain locally-⊥ under any subset.
    #[test]
    fn locality_is_anti_monotone_in_signature(
        seed in 0u64..1_000,
        n_concepts in 2usize..=8,
        n_roles in 1usize..=4,
        keep_indices in proptest::collection::vec(0usize..16, 0..16),
    ) {
        let o = synthesize_ontology(n_concepts, n_roles, seed);
        // Σ_big = full signature.
        let mut sig_big = Signature::new();
        for i in 0..o.interner().concept_count() {
            sig_big.add_concept(ConceptName::from_raw(i as u32));
        }
        for i in 0..o.interner().role_count() {
            sig_big.add_role(RoleName::from_raw(i as u32));
        }
        // Σ_small = a subset chosen by `keep_indices`.
        let sig_small = signature_from_indices(&o, &keep_indices, &keep_indices);
        for (_, axiom) in o.axioms() {
            // Anti-monotonicity goes from big to small in the
            // sense "if local under big, then local under small".
            // Wait — actually that's backwards. Smaller Σ means
            // MORE substitution-to-⊥ ⇒ MORE chance of becoming a
            // tautology. So `local(big) ⇒ local(small)`.
            if is_axiom_locally_bot(axiom, &sig_big) {
                prop_assert!(
                    is_axiom_locally_bot(axiom, &sig_small),
                    "axiom local under Σ_big but not under Σ_small ⊆ Σ_big: {:?}",
                    axiom
                );
            }
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 256,
        ..ProptestConfig::default()
    })]

    // Module extraction is **monotone** in the seed: extending
    // the seed signature can only *grow* the extracted module.
    #[test]
    fn module_extraction_is_monotone_in_seed(
        seed in 0u64..1_000,
        n_concepts in 2usize..=8,
        n_roles in 1usize..=4,
        seed_indices in proptest::collection::vec(0usize..16, 1..16),
        extra_indices in proptest::collection::vec(0usize..16, 0..16),
    ) {
        let o = synthesize_ontology(n_concepts, n_roles, seed);
        let sig_small = signature_from_indices(&o, &seed_indices, &seed_indices);
        // Σ_big = Σ_small ∪ extra.
        let mut sig_big = sig_small.clone();
        for &i in &extra_indices {
            if i < o.interner().concept_count() {
                sig_big.add_concept(ConceptName::from_raw(i as u32));
            }
            if i < o.interner().role_count() {
                sig_big.add_role(RoleName::from_raw(i as u32));
            }
        }
        let m_small = extract_module(&o, sig_small);
        let m_big = extract_module(&o, sig_big);
        prop_assert!(
            m_small.axioms.is_subset(&m_big.axioms),
            "extending seed shrunk the module: small={} big={}",
            m_small.axioms.len(),
            m_big.axioms.len()
        );
    }
}
