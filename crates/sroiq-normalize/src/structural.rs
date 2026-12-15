//! Structural (Plaisted/Greenbaum-style) transformation.
//!
//! After [`crate::nnf`] pushes negations inward, the structural transformer
//! introduces fresh internal concept names for non-atomic subconcepts so that:
//!
//! - Every concept appearing inside a role restriction is a *literal* —
//!   either an atomic concept name `A`, a negation `¬A`, a nominal `{a}`, a
//!   negative nominal `¬{a}`, a self atom `∃R.Self`, or its negation.
//! - Top-level disjunctive heads (the RHS of clauses in `⊤ ⊑ ...` form)
//!   become disjunctions of literals.
//!
//! Each fresh name `X` carries a [`Definition`] describing the concept it
//! abbreviates. The clausifier consumes both the shallow-axiom output and
//! the definition table to produce DL-clauses.
//!
//! # Plaisted/Greenbaum vs. full equivalence
//!
//! For v1 we conservatively introduce **full equivalence** axioms `X ≡ φ` —
//! this generates more clauses than the polarity-aware Plaisted/Greenbaum
//! form but is much easier to get right. The optimisation is deferred to
//! Phase 6 (PLAN §3).

use rustc_hash::FxHasher;
use sroiq_syntax::datatype::DataRange;
use sroiq_syntax::{
    AxiomId, Concept, ConceptName, DataPropertyName, FxMap, Interner, LiteralId, Role,
};
use std::hash::{Hash, Hasher};

/// What a fresh internal concept name `X` abbreviates.
///
/// Every variant's nested concept(s) are themselves *literals* — atomic
/// concepts, primitive negations, or fresh names. This keeps the
/// definition table flat: any deeper nesting would have generated yet
/// another fresh name.
#[derive(Clone, Eq, PartialEq, Hash, Debug)]
pub enum Definition {
    /// `X ≡ ∃R.A`
    Exists(Role, Concept),
    /// `X ≡ ∀R.A`
    Forall(Role, Concept),
    /// `X ≡ ≥n R.A`
    AtLeast(u32, Role, Concept),
    /// `X ≡ ≤n R.A`
    AtMost(u32, Role, Concept),
    /// `X ≡ ∃R.Self`
    HasSelf(Role),
    /// `X ≡ ¬∃R.Self`
    NotHasSelf(Role),
    /// `X ≡ A₁ ⊓ ... ⊓ Aₙ`
    And(Vec<Concept>),
    /// `X ≡ A₁ ⊔ ... ⊔ Aₙ`
    Or(Vec<Concept>),
    /// `X ≡ {a}` — only used for nominals introduced as fresh names; native
    /// nominals on the RHS stay as `Concept::Nominal` literals.
    Nominal(sroiq_syntax::IndividualName),
    /// `X ≡ ¬{a}`
    NotNominal(sroiq_syntax::IndividualName),
    /// `X ≡ A` for an atomic concept name. Trivial — appears when the same
    /// concept name is requested as a fresh wrapper.
    Atomic(ConceptName),
    /// `X ≡ ¬A` for an atomic concept name.
    NotAtomic(ConceptName),

    // --- Datatypes (Phase 10 integration) ---------------------------------
    /// `X ≡ ∃P.D`
    DataExists(DataPropertyName, DataRange),
    /// `X ≡ ∀P.D`
    DataForall(DataPropertyName, DataRange),
    /// `X ≡ P hasValue v`
    DataHasValue(DataPropertyName, LiteralId),
    /// `X ≡ ≥n P.D`
    DataAtLeast(u32, DataPropertyName, DataRange),
    /// `X ≡ ≤n P.D`
    DataAtMost(u32, DataPropertyName, DataRange),
}

/// Deterministic diagnostic digest of a [`Concept`].
///
/// The same structural value produces the same preferred wrapper label. This
/// digest does not establish identity: [`Interner::intern_structural_concept`]
/// checks the complete expression key and allocates a private symbol. A digest
/// collision or an occupied public IRI never aliases different expressions.
#[inline]
fn concept_content_hash(c: &Concept) -> u64 {
    let mut hasher = FxHasher::default();
    c.hash(&mut hasher);
    hasher.finish()
}

/// In-progress structural transformation state.
///
/// The cache deduplicates fresh-name introductions: minting a new name for
/// `∃R.A` once means subsequent references to the same concept reuse that
/// name. Determinism follows because the cache is an `FxMap` (insertion-
/// ordered) and traversal is left-to-right.
///
/// `sources` records the [`AxiomId`] that first triggered each fresh-name
/// introduction. Definitional DL-clauses inherit that attribution so proof
/// trees can trace fresh-name reasoning back to the root.
///
/// # Determinism and identity
///
/// The same starting interner and traversal order produce the same dense IDs.
/// Cloned interners retain the complete structural-key registry, so equal keys
/// reuse their private IDs across resumed transformations. Independent interners
/// with different insertion orders need not assign equal numeric IDs. Preferred
/// labels are diagnostic and may receive a suffix when already occupied.
///
/// # Cloning
///
/// `Clone` is implemented to support Phase 12's incremental clausification
/// (`Clausifier::resume` / `add_axiom` / `finish`). Cloning is `O(|cache| +
/// |definitions| + |sources|)`; cheap when called once per session
/// extension, expensive in tight loops. Phase 12 callers clone exactly
/// once per augmentation request.
#[derive(Clone, Default, Debug)]
pub struct StructuralTransformer {
    cache: FxMap<Concept, ConceptName>,
    definitions: FxMap<ConceptName, Definition>,
    sources: FxMap<ConceptName, AxiomId>,
}

impl StructuralTransformer {
    pub fn new() -> Self {
        Self::default()
    }

    /// Construct a transformer pre-loaded with an existing cache,
    /// definitions, and sources — the path Phase 12's incremental
    /// clausification uses to resume against a prior snapshot. The new
    /// transformer's fresh-name allocator is implicitly threaded
    /// through the [`Interner`] passed to subsequent
    /// [`flatten_head`](Self::flatten_head) calls; the cache is what
    /// keeps already-minted fresh names from being re-allocated for
    /// equivalent subconcepts.
    pub fn from_parts(
        cache: FxMap<Concept, ConceptName>,
        definitions: FxMap<ConceptName, Definition>,
        sources: FxMap<ConceptName, AxiomId>,
    ) -> Self {
        Self {
            cache,
            definitions,
            sources,
        }
    }

    /// Borrow the cache. Phase 12 incremental clausification snapshots
    /// the cache so subsequent extensions don't re-mint a fresh name
    /// for an already-seen subconcept.
    pub fn cache(&self) -> &FxMap<Concept, ConceptName> {
        &self.cache
    }

    /// Take an NNF concept `c` and rewrite it into a shape suitable for use
    /// as a clause head (`⊤ ⊑ <result>`).
    ///
    /// The result is one of:
    /// - a literal (atomic concept, primitive negation, nominal, self, ...);
    /// - `Concept::Or(...)` whose parts are all literals;
    /// - `Concept::And(...)` whose parts are themselves shallow heads (the
    ///   clausifier splits each conjunct into its own clause).
    ///
    /// `axiom_id` records which source axiom triggered this transformation;
    /// fresh names introduced here inherit that attribution.
    ///
    /// # Preconditions
    ///
    /// `c` must be in NNF.
    pub fn flatten_head(
        &mut self,
        c: Concept,
        axiom_id: AxiomId,
        interner: &mut Interner,
    ) -> Concept {
        match c {
            // Literals and nullary atoms are already shallow.
            Concept::Top
            | Concept::Bottom
            | Concept::Named(_)
            | Concept::Nominal(_)
            | Concept::HasSelf(_) => c,
            Concept::Not(_) if c.is_negative_literal() => c,

            // Conjunction stays — clausifier splits at this level.
            Concept::And(parts) => Concept::And(
                parts
                    .into_iter()
                    .map(|p| self.flatten_head(p, axiom_id, interner))
                    .collect(),
            ),

            // Disjunction parts must each be literals.
            Concept::Or(parts) => Concept::Or(
                parts
                    .into_iter()
                    .map(|p| self.literalize(p, axiom_id, interner))
                    .collect(),
            ),

            // Anything else at the head: bare role restriction, etc. — wrap
            // as a singleton fresh name.
            other => Concept::Named(self.intern_fresh_for(other, axiom_id, interner)),
        }
    }

    /// Take an NNF concept `c` and rewrite it into a shape suitable for use
    /// as a clause body (`L ⊑ ...`).
    ///
    /// The result is one of:
    /// - a literal (atomic concept, primitive negation, nominal, self, ...);
    /// - `Concept::And(...)` whose parts are all literals;
    /// - `Concept::Or(...)` whose parts are themselves shallow bodies (the
    ///   clausifier splits each disjunct into its own clause head).
    pub fn flatten_body(
        &mut self,
        c: Concept,
        axiom_id: AxiomId,
        interner: &mut Interner,
    ) -> Concept {
        match c {
            // Literals and nullary atoms are already shallow.
            Concept::Top
            | Concept::Bottom
            | Concept::Named(_)
            | Concept::Nominal(_)
            | Concept::HasSelf(_) => c,
            Concept::Not(_) if c.is_negative_literal() => c,

            // Disjunction stays — clausifier splits at this level.
            Concept::Or(parts) => Concept::Or(
                parts
                    .into_iter()
                    .map(|p| self.flatten_body(p, axiom_id, interner))
                    .collect(),
            ),

            // Conjunction parts must each be literals.
            Concept::And(parts) => Concept::And(
                parts
                    .into_iter()
                    .map(|p| self.literalize(p, axiom_id, interner))
                    .collect(),
            ),

            // Anything else in the body: wrap as a singleton fresh name.
            other => Concept::Named(self.intern_fresh_for(other, axiom_id, interner)),
        }
    }

    /// Force `c` into a literal form by introducing a fresh name if needed.
    fn literalize(&mut self, c: Concept, axiom_id: AxiomId, interner: &mut Interner) -> Concept {
        if c.is_literal() {
            return c;
        }
        Concept::Named(self.intern_fresh_for(c, axiom_id, interner))
    }

    /// Get-or-mint a private structural wrapper. A digest selects its preferred
    /// display label; full expression equality in the interner controls reuse.
    /// Source IRIs occupy a disjoint identity space, including when a caller
    /// introduces the same display label after normalization has already run.
    fn intern_fresh_for(
        &mut self,
        c: Concept,
        axiom_id: AxiomId,
        interner: &mut Interner,
    ) -> ConceptName {
        if let Some(&existing) = self.cache.get(&c) {
            return existing;
        }
        // Deterministic diagnostic spelling. Equality is checked independently
        // of the digest, and an occupied source label is disambiguated.
        let hash = concept_content_hash(&c);
        let name = format!("__sroiq:concept:{hash:016x}");
        let fresh = interner.intern_structural_concept(&c, &name);
        // Cache before recursing so that any cyclic recursion (defensively;
        // NNF concepts are tree-shaped, but be safe) terminates.
        self.cache.insert(c.clone(), fresh);
        self.sources.insert(fresh, axiom_id);
        let def = self.definition_for(c, axiom_id, interner);
        self.definitions.insert(fresh, def);
        fresh
    }

    /// Build a [`Definition`] for `c`, recursively flattening sub-parts.
    fn definition_for(
        &mut self,
        c: Concept,
        axiom_id: AxiomId,
        interner: &mut Interner,
    ) -> Definition {
        match c {
            Concept::Named(n) => Definition::Atomic(n),
            Concept::Not(inner) => match *inner {
                Concept::Named(n) => Definition::NotAtomic(n),
                Concept::Nominal(o) => Definition::NotNominal(o),
                Concept::HasSelf(r) => Definition::NotHasSelf(r),
                other => unreachable!(
                    "non-NNF input reached structural transform: Not({:?})",
                    other
                ),
            },
            Concept::Nominal(o) => Definition::Nominal(o),
            Concept::HasSelf(r) => Definition::HasSelf(r),

            Concept::And(parts) => Definition::And(
                parts
                    .into_iter()
                    .map(|p| self.literalize(p, axiom_id, interner))
                    .collect(),
            ),
            Concept::Or(parts) => Definition::Or(
                parts
                    .into_iter()
                    .map(|p| self.literalize(p, axiom_id, interner))
                    .collect(),
            ),

            Concept::Exists(r, inner) => {
                Definition::Exists(r, self.literalize(*inner, axiom_id, interner))
            }
            Concept::Forall(r, inner) => {
                Definition::Forall(r, self.literalize(*inner, axiom_id, interner))
            }
            Concept::AtLeast(n, r, inner) => {
                Definition::AtLeast(n, r, self.literalize(*inner, axiom_id, interner))
            }
            Concept::AtMost(n, r, inner) => {
                Definition::AtMost(n, r, self.literalize(*inner, axiom_id, interner))
            }

            // Data restrictions: they don't contain sub-concepts, so they
            // don't trigger further recursion. The DataRange is already
            // simplified by the NNF/simplify pass.
            Concept::DataSomeValuesFrom(p, dr) => Definition::DataExists(p, dr),
            Concept::DataAllValuesFrom(p, dr) => Definition::DataForall(p, dr),
            Concept::DataHasValue(p, v) => {
                Definition::DataHasValue(p, interner.intern_data_value(&v))
            }
            Concept::DataMinCardinality(n, p, dr) => Definition::DataAtLeast(n, p, dr),
            Concept::DataMaxCardinality(n, p, dr) => Definition::DataAtMost(n, p, dr),

            // Top/Bottom should never need a fresh name — caller guards this.
            Concept::Top | Concept::Bottom => {
                unreachable!("Top/Bottom should not be wrapped in a fresh name")
            }
        }
    }

    pub fn definitions(&self) -> &FxMap<ConceptName, Definition> {
        &self.definitions
    }

    pub fn sources(&self) -> &FxMap<ConceptName, AxiomId> {
        &self.sources
    }

    pub fn into_parts(self) -> (FxMap<ConceptName, Definition>, FxMap<ConceptName, AxiomId>) {
        (self.definitions, self.sources)
    }
}

/// Convenience wrapper: run a fresh transformer over a single NNF concept,
/// returning the shallow form along with the definitions introduced.
///
/// `axiom_id` is recorded as the introducer of every fresh name minted by
/// this call.
pub fn structural_transform(
    c: Concept,
    axiom_id: AxiomId,
    interner: &mut Interner,
) -> (Concept, FxMap<ConceptName, Definition>) {
    let mut t = StructuralTransformer::new();
    let flat = t.flatten_head(c, axiom_id, interner);
    let (defs, _sources) = t.into_parts();
    (flat, defs)
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::{IndividualName, RoleName};

    fn aid() -> AxiomId {
        // Fixed AxiomId for tests; the value isn't observed by the assertions.
        AxiomId::from_raw(0)
    }

    fn cn(interner: &mut Interner, name: &str) -> ConceptName {
        interner.intern_concept(name)
    }
    fn r(interner: &mut Interner, name: &str) -> Role {
        Role::Atomic(interner.intern_role(name))
    }

    #[test]
    fn literal_passes_through_unchanged() {
        let mut interner = Interner::new();
        let a = cn(&mut interner, "A");
        let mut t = StructuralTransformer::new();
        assert_eq!(
            t.flatten_head(Concept::named(a), aid(), &mut interner),
            Concept::named(a)
        );
        assert_eq!(t.definitions().len(), 0);
    }

    #[test]
    fn or_of_literals_passes_through() {
        let mut interner = Interner::new();
        let a = cn(&mut interner, "A");
        let b = cn(&mut interner, "B");
        let mut t = StructuralTransformer::new();
        let input = Concept::or([Concept::named(a), Concept::named(b)]);
        assert_eq!(t.flatten_head(input.clone(), aid(), &mut interner), input);
        assert_eq!(t.definitions().len(), 0);
    }

    #[test]
    fn or_of_complex_introduces_fresh_names() {
        let mut interner = Interner::new();
        let a = cn(&mut interner, "A");
        let b = cn(&mut interner, "B");
        let r0 = r(&mut interner, "R");
        let mut t = StructuralTransformer::new();

        let input = Concept::or([Concept::named(a), Concept::exists(r0, Concept::named(b))]);
        let result = t.flatten_head(input, aid(), &mut interner);

        match result {
            Concept::Or(parts) => {
                assert_eq!(parts.len(), 2);
                assert_eq!(parts[0], Concept::named(a));
                let fresh = match &parts[1] {
                    Concept::Named(n) => *n,
                    other => panic!("expected fresh Named, got {other:?}"),
                };
                let def = t
                    .definitions()
                    .get(&fresh)
                    .expect("fresh name has definition");
                match def {
                    Definition::Exists(role, inner) => {
                        assert_eq!(*role, r0);
                        assert_eq!(*inner, Concept::named(b));
                    }
                    other => panic!("expected Exists definition, got {other:?}"),
                }
            }
            other => panic!("expected Or, got {other:?}"),
        }
    }

    #[test]
    fn nested_complex_recursively_flattens() {
        let mut interner = Interner::new();
        let a = cn(&mut interner, "A");
        let b = cn(&mut interner, "B");
        let r0 = r(&mut interner, "R");
        let mut t = StructuralTransformer::new();

        let input = Concept::exists(r0, Concept::and([Concept::named(a), Concept::named(b)]));
        let result = t.flatten_head(input, aid(), &mut interner);

        let outer = match result {
            Concept::Named(n) => n,
            other => panic!("expected outer fresh name, got {other:?}"),
        };
        let outer_def = t.definitions().get(&outer).unwrap().clone();
        let inner_name = match outer_def {
            Definition::Exists(role, inner_concept) => {
                assert_eq!(role, r0);
                match inner_concept {
                    Concept::Named(n) => n,
                    other => panic!("inner of Exists should be a fresh literal: {other:?}"),
                }
            }
            other => panic!("expected outer to be Exists, got {other:?}"),
        };
        let inner_def = t.definitions().get(&inner_name).unwrap().clone();
        match inner_def {
            Definition::And(parts) => {
                assert_eq!(parts, vec![Concept::named(a), Concept::named(b)]);
            }
            other => panic!("expected inner to be And, got {other:?}"),
        }
    }

    #[test]
    fn cache_dedupes_repeated_subconcepts() {
        let mut interner = Interner::new();
        let a = cn(&mut interner, "A");
        let b = cn(&mut interner, "B");
        let r0 = r(&mut interner, "R");
        let mut t = StructuralTransformer::new();

        let dup = Concept::exists(r0, Concept::named(a));
        let other = Concept::exists(r0, Concept::named(b));
        let input = Concept::or([dup.clone(), dup, other]);
        let result = t.flatten_head(input, aid(), &mut interner);

        match result {
            Concept::Or(parts) => {
                assert_eq!(parts.len(), 3);
                assert_eq!(parts[0], parts[1], "duplicates should reuse fresh name");
                assert_ne!(parts[0], parts[2], "different concepts get distinct names");
            }
            other => panic!("expected Or, got {other:?}"),
        }
        assert_eq!(t.definitions().len(), 2);
    }

    #[test]
    fn primitive_negative_literals_pass_through() {
        let mut interner = Interner::new();
        let a = cn(&mut interner, "A");
        let o = IndividualName::from_raw(0);
        let r0_name = RoleName::from_raw(0);
        let mut t = StructuralTransformer::new();

        for input in [
            Concept::not(Concept::named(a)),
            Concept::not(Concept::nominal(o)),
            Concept::not(Concept::has_self(Role::Atomic(r0_name))),
        ] {
            assert_eq!(t.flatten_head(input.clone(), aid(), &mut interner), input);
        }
        assert_eq!(t.definitions().len(), 0);
    }

    #[test]
    fn at_most_with_complex_inner_introduces_fresh_for_inner() {
        let mut interner = Interner::new();
        let a = cn(&mut interner, "A");
        let b = cn(&mut interner, "B");
        let r0 = r(&mut interner, "R");
        let mut t = StructuralTransformer::new();

        let input = Concept::at_most(2, r0, Concept::or([Concept::named(a), Concept::named(b)]));
        let result = t.flatten_head(input, aid(), &mut interner);

        let outer = match result {
            Concept::Named(n) => n,
            other => panic!("expected outer fresh name, got {other:?}"),
        };
        match t.definitions().get(&outer).unwrap() {
            Definition::AtMost(2, role, inner_concept) => {
                assert_eq!(*role, r0);
                let inner = match inner_concept {
                    Concept::Named(n) => *n,
                    _ => panic!("inner should be fresh name"),
                };
                match t.definitions().get(&inner).unwrap() {
                    Definition::Or(parts) => {
                        assert_eq!(parts.len(), 2);
                    }
                    other => panic!("expected inner Or, got {other:?}"),
                }
            }
            other => panic!("expected outer AtMost, got {other:?}"),
        }
    }

    #[test]
    fn fresh_concept_naming_is_content_addressed() {
        // Two independent (Interner, StructuralTransformer) pairs that
        // intern the same IRIs in the same order and see the same
        // complex concept must mint *byte-identical* fresh-name
        // strings — the cross-session determinism guarantee Phase 11
        // perf #5 establishes.
        //
        // We construct `∃R.(B ⊓ C)` in two sessions and check that
        // `intern.resolve_concept(fresh_name)` returns the same
        // string in both. We also vary the *order in which the
        // transformer is invoked* (session 2 first flattens an
        // unrelated complex concept) to demonstrate that prior fresh
        // mints do not perturb the content-addressed naming.

        // Session 1: just the target concept.
        let mut interner1 = Interner::new();
        let a1 = cn(&mut interner1, "A");
        let b1 = cn(&mut interner1, "B");
        let c1 = cn(&mut interner1, "C");
        let r1 = r(&mut interner1, "R");
        let mut t1 = StructuralTransformer::new();
        let target1 = Concept::exists(r1, Concept::and([Concept::named(b1), Concept::named(c1)]));
        let _ = t1.flatten_head(target1.clone(), aid(), &mut interner1);
        // The outer fresh name maps to ∃R.(B ⊓ C).
        let outer1 = *t1.cache().get(&target1).expect("outer cached");
        let outer1_str = interner1.resolve_concept(outer1).unwrap().to_string();
        // Touch `a` so it's a "real" concept name in the interner —
        // matters for the dedupe-across-mints invariant below.
        let _ = a1;

        // Session 2: same IRIs interned in the same order, but the
        // transformer first sees an unrelated complex concept. The
        // unrelated mint advances the local cache but should NOT
        // change the content-addressed name minted for the target.
        let mut interner2 = Interner::new();
        let _a2 = cn(&mut interner2, "A");
        let b2 = cn(&mut interner2, "B");
        let c2 = cn(&mut interner2, "C");
        let r2 = r(&mut interner2, "R");
        let mut t2 = StructuralTransformer::new();
        // Decoy: ∃R.A (mint a fresh wrapper for it first).
        let decoy = Concept::exists(r2, Concept::named(_a2));
        let _ = t2.flatten_head(decoy, aid(), &mut interner2);
        let target2 = Concept::exists(r2, Concept::and([Concept::named(b2), Concept::named(c2)]));
        let _ = t2.flatten_head(target2.clone(), aid(), &mut interner2);
        let outer2 = *t2.cache().get(&target2).expect("outer cached");
        let outer2_str = interner2.resolve_concept(outer2).unwrap().to_string();

        // Cross-session: same Concept value → same fresh-name string.
        assert_eq!(
            outer1_str, outer2_str,
            "fresh-name strings diverged across sessions: {outer1_str} vs {outer2_str}"
        );
        // Sanity: the prefix is preserved (Phase 11 perf #5
        // explicitly requires this — existing call sites that filter
        // synthetic concepts by `starts_with(\"__sroiq:concept:\")`
        // keep working).
        assert!(
            outer1_str.starts_with("__sroiq:concept:"),
            "fresh-name string {outer1_str} dropped the synthetic prefix"
        );
        // The id (raw u32) is also identical because both interners
        // saw the same insertion sequence: A, B, C, R, then the
        // structural transformer's content-addressed mints in the
        // same order. (Session 2's decoy mints two extra slots
        // BEFORE the target, but those mints are content-addressed
        // and absent in session 1 — so the *string* is what matches,
        // not necessarily the raw u32. Check via the resolved
        // string, which is what callers care about for cross-session
        // cache keys.)
    }

    #[test]
    fn fresh_concept_naming_dedupes_across_calls() {
        // Run the structural transformer twice on the SAME ontology
        // (same Interner, two separate transformer invocations).
        // The second call must observe the cache built by the first
        // and reuse the exact same fresh ConceptName — no new
        // interner slot, no new cache entry beyond the singleton
        // already present.
        //
        // This is the within-session counterpart of
        // [`fresh_concept_naming_is_content_addressed`]. It guards
        // against a regression in which the transformer's local
        // cache misses while the interner's content-addressed name
        // still dedupes (the cache miss would produce a redundant
        // entry but compatible id).
        let mut interner = Interner::new();
        let a = cn(&mut interner, "A");
        let b = cn(&mut interner, "B");
        let c = cn(&mut interner, "C");
        let r0 = r(&mut interner, "R");

        let target = Concept::exists(r0, Concept::and([Concept::named(b), Concept::named(c)]));
        let _ = a; // "A" is interned to keep the id assignment stable.

        let mut t = StructuralTransformer::new();
        let result1 = t.flatten_head(target.clone(), aid(), &mut interner);
        let interner_count_after_first = interner.concept_count();
        let definitions_after_first = t.definitions().len();
        let cache_after_first = t.cache().len();

        // Second invocation on the SAME concept.
        let result2 = t.flatten_head(target.clone(), aid(), &mut interner);

        assert_eq!(
            result1, result2,
            "second flatten_head returned a different ConceptName: {result1:?} vs {result2:?}"
        );
        assert_eq!(
            interner.concept_count(),
            interner_count_after_first,
            "second flatten_head allocated a new interner slot"
        );
        assert_eq!(
            t.definitions().len(),
            definitions_after_first,
            "second flatten_head added a redundant definition"
        );
        assert_eq!(
            t.cache().len(),
            cache_after_first,
            "second flatten_head added a redundant cache entry"
        );

        // Across-session sanity: a *third* invocation in a fresh
        // transformer/interner pair (interning the same IRIs in the
        // same order) yields the same resolved string. Combined
        // with the same-call dedup, this gives the full content-
        // stable property.
        let mut interner_b = Interner::new();
        let _ = cn(&mut interner_b, "A");
        let b_b = cn(&mut interner_b, "B");
        let c_b = cn(&mut interner_b, "C");
        let r_b = r(&mut interner_b, "R");
        let mut t_b = StructuralTransformer::new();
        let target_b = Concept::exists(
            r_b,
            Concept::and([Concept::named(b_b), Concept::named(c_b)]),
        );
        let result_b = t_b.flatten_head(target_b, aid(), &mut interner_b);

        let name_a = match result1 {
            Concept::Named(n) => n,
            other => panic!("expected fresh Named, got {other:?}"),
        };
        let name_b = match result_b {
            Concept::Named(n) => n,
            other => panic!("expected fresh Named, got {other:?}"),
        };
        let s_a = interner.resolve_concept(name_a).unwrap();
        let s_b = interner_b.resolve_concept(name_b).unwrap();
        assert_eq!(
            s_a, s_b,
            "fresh-name string diverged across independent sessions: {s_a} vs {s_b}"
        );
    }

    #[test]
    fn sources_record_introducing_axiom() {
        let mut interner = Interner::new();
        let a = cn(&mut interner, "A");
        let r0 = r(&mut interner, "R");
        let mut t = StructuralTransformer::new();

        let axiom_a = AxiomId::from_raw(7);
        let axiom_b = AxiomId::from_raw(8);

        // First introduction during axiom_a:
        let _ = t.flatten_head(
            Concept::exists(r0, Concept::named(a)),
            axiom_a,
            &mut interner,
        );

        let fresh = *t.definitions().keys().next().unwrap();
        assert_eq!(t.sources().get(&fresh), Some(&axiom_a));

        // Re-trigger same concept during axiom_b — source must NOT change.
        let _ = t.flatten_head(
            Concept::exists(r0, Concept::named(a)),
            axiom_b,
            &mut interner,
        );
        assert_eq!(t.sources().get(&fresh), Some(&axiom_a));
    }
}

#[cfg(test)]
mod fresh_identity_regressions {
    use super::*;

    #[test]
    fn original_generated_looking_iri_cannot_be_a_structural_wrapper() {
        let mut interner = Interner::new();
        let a = interner.intern_concept("A");
        let b = interner.intern_concept("B");
        let role = Role::Atomic(interner.intern_role("r"));
        let filler = Concept::And(vec![Concept::Named(a), Concept::Named(b)]);
        let spelling = format!("__sroiq:concept:{:016x}", concept_content_hash(&filler));
        let original = interner.intern_concept(&spelling);
        let mut transformer = StructuralTransformer::new();
        transformer.flatten_head(
            Concept::Exists(role, Box::new(filler.clone())),
            AxiomId::from_raw(0),
            &mut interner,
        );
        let wrapper = transformer.cache()[&filler];
        assert_ne!(
            wrapper, original,
            "source vocabulary and private definitions must be disjoint"
        );
        assert_eq!(interner.get_concept(&spelling), Some(original));
    }
}
