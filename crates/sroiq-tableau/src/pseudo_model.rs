//! Root pseudo-models + the sound merge test for the subsumption fast-path.
//!
//! See `docs/design/sroiq-reasoner/PSEUDO_MODEL_MERGING.md`. A [`PseudoModel`]
//! is the compact root summary of a satisfiability completion of a named
//! concept `C` (extracted once in step 1). To decide `A ⊑ B` we ask whether
//! `A ⊓ ¬B` is satisfiable; [`PseudoModel::merge`] of `pm(A)` and `pm(¬B)` is a
//! **sound sufficient condition for satisfiability**:
//!
//! - [`MergeVerdict::Mergable`] ⟹ `A ⊓ ¬B` is GUARANTEED satisfiable ⟹ `A ⋢ B`
//!   (the caller may skip the full tableau probe).
//! - [`MergeVerdict::Inconclusive`] ⟹ the caller MUST run the full tableau.
//!
//! The asymmetry is the entire safety contract: a false `Mergable` silently
//! breaks the reasoner (a missed subsumption); a false `Inconclusive` only
//! costs a probe we'd have run anyway. **Bias is fail-closed: when in any
//! doubt, return `Inconclusive`.** The fast-path can therefore only ever prove
//! a NON-subsumption, so every real subsumption still flows through the tableau
//! (and its proof DAG) — explainability is preserved.

use std::collections::BTreeSet;
use std::mem::size_of;

use sroiq_syntax::{ConceptName, Role};

/// Compile-time interaction table consulted by [`PseudoModel::merge`]'s
/// spanning gates (4 and 1c). Computed once per `CompiledOntology`.
///
/// Gate 4 closes the audit's gate-1b hole IN GENERAL: a clause whose
/// multi-concept body is jointly covered by the two roots but by
/// neither alone fires on the merged root — something neither side's
/// completion ever processed. `DisjointClasses` in any spelling
/// (including `SubClassOf(And(C₁,C₂), ⊥)`) is the empty-head special
/// case. Gate 1c refuses when either root carries an
/// `≤`-definitional concept: the 4-set pseudo-model cannot represent
/// cardinality, so a merged root under a live `≤` cannot be argued
/// clash-free locally.
#[derive(Clone, Debug, Default)]
pub struct MergeInteractions {
    /// Clauses with ≥2 distinct positive concept body atoms on one
    /// variable (the spanning candidates).
    pub spanning: Vec<SpanningClause>,
    /// Definitional concepts of `≤k R.C` shape (object cardinality).
    pub atmost_defs: BTreeSet<ConceptName>,
}

/// One spanning-candidate clause, pre-digested for the merge test.
#[derive(Clone, Debug)]
pub struct SpanningClause {
    /// The positive concept body atoms (deduplicated, sorted).
    pub body: Vec<ConceptName>,
    /// Whether the clause body also carries role / data / equality
    /// atoms — firing then depends on successor structure the roots
    /// cannot see, so a spanning match refuses outright.
    pub complex_body: bool,
    /// Positive concept head atoms on the same variable: if any is
    /// already present on the merged root, the firing is a no-op.
    pub head_pos: Vec<ConceptName>,
}

/// Compact root summary of a satisfiability completion of a named concept.
///
/// Determinism: all sets are `BTreeSet` (sorted, hasher-free) so a cached
/// pseudo-model and every merge verdict are byte-identical across runs.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PseudoModel {
    /// `M⁺`: named concepts asserted positively at the root.
    pub pos: BTreeSet<ConceptName>,
    /// `M⁻`: named concepts asserted negatively at the root.
    pub neg: BTreeSet<ConceptName>,
    /// `M∃`: roles with at least one outgoing successor edge at the root.
    pub exists: BTreeSet<Role>,
    /// `M∀`: roles with an active `∀`-restriction at the root.
    pub forall: BTreeSet<Role>,
    /// Set when the completion contains a feature that root-only merging cannot
    /// reason about soundly — nominals, self-restrictions, or datatype
    /// constraints. Computed conservatively at extraction time: when unsure
    /// whether a feature is present, set it.
    pub unmergeable: bool,
    /// Set when the completion finished with an empty branch stack.
    /// Positive root labels then justify subsumption. Missing labels do
    /// not justify non-subsumption: absorbed definitions can leave
    /// consequences implicit, even in a branch-free completion.
    pub branch_free: bool,
}

/// Result of [`PseudoModel::merge`]. See the module docs for the safety
/// contract — `Mergable` is a *guarantee* of satisfiability.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MergeVerdict {
    /// The merged interpretation is provably clash-free ⟹ `A ⊓ ¬B` satisfiable.
    Mergable,
    /// Could not prove satisfiability locally ⟹ caller must run the tableau.
    Inconclusive,
}

impl PseudoModel {
    /// Conservative retained-memory charge for this root summary.
    ///
    /// `BTreeSet` does not expose allocation capacity. Charging 128 bytes per
    /// retained item covers the scalar value plus node headers, child links,
    /// allocator rounding and sparsely occupied boundary nodes without
    /// depending on the standard library's private B-tree fanout.
    #[must_use]
    pub fn estimated_bytes(&self) -> usize {
        let items = self
            .pos
            .len()
            .saturating_add(self.neg.len())
            .saturating_add(self.exists.len())
            .saturating_add(self.forall.len());
        size_of::<Self>().saturating_add(items.saturating_mul(128))
    }

    /// Sound merge test for ALEHIF+ (see module docs / design doc).
    ///
    /// `self` is `pm(A)`, `other` is `pm(¬B)`. `sub_role(r, s)` must return
    /// `true` iff `r ⊑* s` in the role hierarchy (reflexive-transitive closure)
    /// — used to detect `∃R` / `∀S` interactions across the role hierarchy. A
    /// conservative `sub_role` that returns `true` more often only makes the
    /// test refuse more (still sound); one that returns `false` when `r ⊑* s`
    /// actually holds would be UNSOUND, so the caller must supply the true
    /// closure.
    ///
    /// `shares_functional_super(r1, r2)` must return `true` iff there exists
    /// some functional role `f` such that `r1 ⊑* f` and `r2 ⊑* f`. If so, and
    /// both models contain `∃r1` and `∃r2`, we must return `Inconclusive`
    /// because the successors would merge.
    #[must_use]
    pub fn merge(
        &self,
        other: &Self,
        interactions: &MergeInteractions,
        sub_role: impl Fn(Role, Role) -> bool,
        shares_functional_super: impl Fn(Role, Role) -> bool,
        disjoint: impl Fn(ConceptName, ConceptName) -> bool,
    ) -> MergeVerdict {
        // Gate 0: locality-breaking features on either side → refuse.
        if self.unmergeable || other.unmergeable {
            return MergeVerdict::Inconclusive;
        }

        // Gate 1a: atomic polarity clash. `C ∈ M⁺(m1) ∩ M⁻(m2)` (or the mirror)
        // would put `C` and `¬C` on the merged root.
        if intersects(&self.pos, &other.neg) || intersects(&self.neg, &other.pos) {
            return MergeVerdict::Inconclusive;
        }

        // Gate 1b: disjointness clash. Saturating `A` alone does NOT assert
        // `¬C₂` from a disjointness `C₁ ⊓ C₂ ⊑ ⊥` (it absorbs to a clash clause,
        // not a propagation), so `M⁻` misses it. If a positive concept of one
        // root is told-disjoint from a positive concept of the other, the merged
        // root carries both ⟹ clash. MUST check this or the merge is unsound.
        if disjoint_clash(&self.pos, &other.pos, &disjoint) {
            return MergeVerdict::Inconclusive;
        }

        // Gate 2: `∃R` (one side) interacting with `∀S` (other side) where
        // `R ⊑* S` — the `∀` would force its target onto the successor the `∃`
        // introduced, a clash we cannot rule out from the roots alone.
        if exists_forall_interaction(&self.exists, &other.forall, &sub_role)
            || exists_forall_interaction(&other.exists, &self.forall, &sub_role)
        {
            return MergeVerdict::Inconclusive;
        }

        // Gate 3: functional overlap. If both models have outgoing edges that
        // share a functional super-role, the merged root MUST merge those
        // successors. Since we don't know their labels here, we must fall back.
        if functional_overlap(&self.exists, &other.exists, &shares_functional_super) {
            return MergeVerdict::Inconclusive;
        }

        // Gate 1c: a live `≤`-definitional concept on either root —
        // the 4-set summary cannot represent cardinality, so a merged
        // root under a `≤` cannot be argued clash-free locally.
        if !interactions.atmost_defs.is_empty()
            && (self
                .pos
                .iter()
                .any(|c| interactions.atmost_defs.contains(c))
                || other
                    .pos
                    .iter()
                    .any(|c| interactions.atmost_defs.contains(c)))
        {
            return MergeVerdict::Inconclusive;
        }

        // Gate 4: spanning clause bodies. A clause body covered by the
        // UNION of the roots' positives but by NEITHER alone fires on
        // the merged root — neither completion processed it. Safe only
        // when the firing is a provable no-op (a positive head concept
        // already present); everything else (empty heads = disjointness
        // in any spelling, unprovided heads, bodies that also need
        // successor structure) refuses.
        for clause in &interactions.spanning {
            let covered = clause
                .body
                .iter()
                .all(|c| self.pos.contains(c) || other.pos.contains(c));
            if !covered {
                continue;
            }
            let one_sided = clause.body.iter().all(|c| self.pos.contains(c))
                || clause.body.iter().all(|c| other.pos.contains(c));
            if one_sided {
                continue;
            }
            if clause.complex_body {
                return MergeVerdict::Inconclusive;
            }
            let head_satisfied = clause
                .head_pos
                .iter()
                .any(|c| self.pos.contains(c) || other.pos.contains(c));
            if !head_satisfied {
                return MergeVerdict::Inconclusive;
            }
        }

        // Gates passed: the disjoint union of the two rooted structures (both
        // label sets on one root, successor subtrees kept separate) is a model
        // of `A ⊓ ¬B`. Sound.
        MergeVerdict::Mergable
    }
}

/// Is there `r1 ∈ exists_a`, `r2 ∈ exists_b` that share a functional super-role?
fn functional_overlap(
    exists_a: &BTreeSet<Role>,
    exists_b: &BTreeSet<Role>,
    shares_functional_super: &impl Fn(Role, Role) -> bool,
) -> bool {
    if exists_a.is_empty() || exists_b.is_empty() {
        return false;
    }
    exists_a
        .iter()
        .any(|&r1| exists_b.iter().any(|&r2| shares_functional_super(r1, r2)))
}

/// Is there `r ∈ exists`, `s ∈ forall` with `r ⊑* s`?
fn exists_forall_interaction(
    exists: &BTreeSet<Role>,
    forall: &BTreeSet<Role>,
    sub_role: &impl Fn(Role, Role) -> bool,
) -> bool {
    if exists.is_empty() || forall.is_empty() {
        return false;
    }
    exists
        .iter()
        .any(|&r| forall.iter().any(|&s| sub_role(r, s)))
}

/// Is there `c1 ∈ pos_a`, `c2 ∈ pos_b` that are told-disjoint?
fn disjoint_clash(
    pos_a: &BTreeSet<ConceptName>,
    pos_b: &BTreeSet<ConceptName>,
    disjoint: &impl Fn(ConceptName, ConceptName) -> bool,
) -> bool {
    pos_a
        .iter()
        .any(|&c1| pos_b.iter().any(|&c2| disjoint(c1, c2)))
}

/// `true` iff the two sorted sets share any element. O(min) on `BTreeSet`s.
fn intersects(a: &BTreeSet<ConceptName>, b: &BTreeSet<ConceptName>) -> bool {
    // Walk the smaller against the larger.
    let (small, large) = if a.len() <= b.len() { (a, b) } else { (b, a) };
    small.iter().any(|x| large.contains(x))
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::RoleName;

    fn cn(i: u32) -> ConceptName {
        ConceptName::from_raw(i)
    }
    fn r(i: u32) -> Role {
        Role::Atomic(RoleName::from_raw(i))
    }
    /// No role hierarchy: `r ⊑* s` iff `r == s`.
    fn flat(r: Role, s: Role) -> bool {
        r == s
    }
    /// No functional roles.
    fn no_func(_r1: Role, _r2: Role) -> bool {
        false
    }
    /// No disjointness axioms.
    fn no_disjoint(_a: ConceptName, _b: ConceptName) -> bool {
        false
    }

    fn pm(pos: &[u32], neg: &[u32], exists: &[u32], forall: &[u32]) -> PseudoModel {
        PseudoModel {
            pos: pos.iter().map(|&i| cn(i)).collect(),
            neg: neg.iter().map(|&i| cn(i)).collect(),
            exists: exists.iter().map(|&i| r(i)).collect(),
            forall: forall.iter().map(|&i| r(i)).collect(),
            unmergeable: false,
            branch_free: false,
        }
    }

    #[test]
    fn retained_byte_estimate_charges_every_tree_item() {
        let empty = PseudoModel::default();
        let populated = pm(&[1], &[2], &[3], &[4]);
        assert_eq!(empty.estimated_bytes(), std::mem::size_of::<PseudoModel>());
        assert_eq!(
            populated.estimated_bytes(),
            empty.estimated_bytes() + 4 * 128
        );
    }

    #[test]
    fn disjoint_atoms_no_roles_are_mergable() {
        // A's root: {A1}; ¬B's root: {A2}. Unrelated ⟹ A ⋢ B.
        let a = pm(&[1], &[], &[], &[]);
        let nb = pm(&[2], &[], &[], &[]);
        assert_eq!(
            a.merge(
                &nb,
                &MergeInteractions::default(),
                flat,
                no_func,
                no_disjoint
            ),
            MergeVerdict::Mergable
        );
    }

    #[test]
    fn atomic_polarity_clash_is_inconclusive() {
        // A's root asserts C+ ; ¬B's root asserts C- ⟹ merged root has C, ¬C.
        let a = pm(&[7], &[], &[], &[]);
        let nb = pm(&[], &[7], &[], &[]);
        assert_eq!(
            a.merge(
                &nb,
                &MergeInteractions::default(),
                flat,
                no_func,
                no_disjoint
            ),
            MergeVerdict::Inconclusive
        );
        // Mirror direction.
        let a2 = pm(&[], &[9], &[], &[]);
        let nb2 = pm(&[9], &[], &[], &[]);
        assert_eq!(
            a2.merge(
                &nb2,
                &MergeInteractions::default(),
                flat,
                no_func,
                no_disjoint
            ),
            MergeVerdict::Inconclusive
        );
    }

    #[test]
    fn same_polarity_overlap_is_fine() {
        // Both assert C+ at the root — no clash, mergable.
        let a = pm(&[3, 4], &[], &[], &[]);
        let nb = pm(&[3, 5], &[], &[], &[]);
        assert_eq!(
            a.merge(
                &nb,
                &MergeInteractions::default(),
                flat,
                no_func,
                no_disjoint
            ),
            MergeVerdict::Mergable
        );
    }

    #[test]
    fn exists_forall_same_role_interaction_is_inconclusive() {
        // A has ∃R ; ¬B has ∀R ⟹ ∀ forces its target onto A's R-successor.
        let a = pm(&[], &[], &[1], &[]);
        let nb = pm(&[], &[], &[], &[1]);
        assert_eq!(
            a.merge(
                &nb,
                &MergeInteractions::default(),
                flat,
                no_func,
                no_disjoint
            ),
            MergeVerdict::Inconclusive
        );
        assert_eq!(
            nb.merge(
                &a,
                &MergeInteractions::default(),
                flat,
                no_func,
                no_disjoint
            ),
            MergeVerdict::Inconclusive
        );
    }

    #[test]
    fn exists_forall_different_roles_are_mergable() {
        // ∃R1 vs ∀R2 with no R1 ⊑ R2 — successors are independent.
        let a = pm(&[], &[], &[1], &[]);
        let nb = pm(&[], &[], &[], &[2]);
        assert_eq!(
            a.merge(
                &nb,
                &MergeInteractions::default(),
                flat,
                no_func,
                no_disjoint
            ),
            MergeVerdict::Mergable
        );
    }

    #[test]
    fn exists_forall_interaction_via_role_hierarchy() {
        // ∃R (=1) on A, ∀S (=2) on ¬B, with R ⊑ S ⟹ the R-edge is an S-edge,
        // so ∀S fires on it. The closure MUST catch this (soundness).
        let a = pm(&[], &[], &[1], &[]);
        let nb = pm(&[], &[], &[], &[2]);
        let sub = |r: Role, s: Role| r == s || (r == self::r(1) && s == self::r(2));
        assert_eq!(
            a.merge(
                &nb,
                &MergeInteractions::default(),
                sub,
                no_func,
                no_disjoint
            ),
            MergeVerdict::Inconclusive
        );
        // Without the hierarchy edge it would (wrongly, for THIS ontology) be
        // mergable — which is why the caller must pass the true closure.
        assert_eq!(
            a.merge(
                &nb,
                &MergeInteractions::default(),
                flat,
                no_func,
                no_disjoint
            ),
            MergeVerdict::Mergable
        );
    }

    #[test]
    fn told_disjoint_positives_are_inconclusive() {
        // A's root has C1+, ¬B's root has C2+, and Disjoint(C1, C2). Neither
        // root asserts the other's negation (disjointness absorbs to a clash
        // clause, not a propagation), so gate 1a misses it — gate 1b must catch
        // it or the merge is UNSOUND.
        let a = pm(&[1], &[], &[], &[]);
        let nb = pm(&[2], &[], &[], &[]);
        let disjoint = |x: ConceptName, y: ConceptName| {
            (x == cn(1) && y == cn(2)) || (x == cn(2) && y == cn(1))
        };
        assert_eq!(
            a.merge(&nb, &MergeInteractions::default(), flat, no_func, disjoint),
            MergeVerdict::Inconclusive
        );
        // No disjointness ⟹ mergable (control).
        assert_eq!(
            a.merge(
                &nb,
                &MergeInteractions::default(),
                flat,
                no_func,
                no_disjoint
            ),
            MergeVerdict::Mergable
        );
    }

    #[test]
    fn unmergeable_flag_forces_fallback() {
        // Nominal/datatype present ⟹ never merge.
        let mut a = pm(&[1], &[], &[], &[]);
        a.unmergeable = true;
        let nb = pm(&[2], &[], &[], &[]);
        assert_eq!(
            a.merge(
                &nb,
                &MergeInteractions::default(),
                flat,
                no_func,
                no_disjoint
            ),
            MergeVerdict::Inconclusive
        );
        assert_eq!(
            nb.merge(
                &a,
                &MergeInteractions::default(),
                flat,
                no_func,
                no_disjoint
            ),
            MergeVerdict::Inconclusive
        );
    }

    #[test]
    fn functional_overlap_is_inconclusive() {
        // Both sides have ∃R, and R is functional ⟹ successors must merge.
        let a = pm(&[], &[], &[1], &[]);
        let nb = pm(&[], &[], &[1], &[]);
        let shares_func = |r1: Role, r2: Role| r1 == r2 && r1 == self::r(1);
        assert_eq!(
            a.merge(
                &nb,
                &MergeInteractions::default(),
                flat,
                shares_func,
                no_disjoint
            ),
            MergeVerdict::Inconclusive
        );
        // Not functional ⟹ mergable.
        assert_eq!(
            a.merge(
                &nb,
                &MergeInteractions::default(),
                flat,
                no_func,
                no_disjoint
            ),
            MergeVerdict::Mergable
        );
    }

    #[test]
    fn single_side_functional_is_mergable() {
        // Only one side has ∃R, and R is functional ⟹ no successor merge needed.
        let a = pm(&[], &[], &[1], &[]);
        let nb = pm(&[], &[], &[], &[]);
        let shares_func = |r1: Role, r2: Role| r1 == r2 && r1 == self::r(1);
        assert_eq!(
            a.merge(
                &nb,
                &MergeInteractions::default(),
                flat,
                shares_func,
                no_disjoint
            ),
            MergeVerdict::Mergable
        );
    }

    #[test]
    fn merge_is_symmetric_on_the_safe_gates() {
        // A ⊓ ¬B and ¬B ⊓ A are the same satisfiability question.
        let a = pm(&[1, 2], &[3], &[1], &[4]);
        let nb = pm(&[5], &[6], &[7], &[8]);
        assert_eq!(
            a.merge(
                &nb,
                &MergeInteractions::default(),
                flat,
                no_func,
                no_disjoint
            ),
            nb.merge(
                &a,
                &MergeInteractions::default(),
                flat,
                no_func,
                no_disjoint
            )
        );
    }
}
