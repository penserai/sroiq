import SroiqProofs.Semantics
import SroiqProofs.PopulationCancellation

/-!
# Theorem 8: Qualified Cardinality Pigeonhole Soundness, Dense Rational Facet
# Refutation, `O(1)` Nonempty Fast-Index Filtering, and SHIF Coupling Latching

Extends the Lean 4 `v4.36.0` (core `Init`-only, zero Mathlib, zero custom
assumptions) verification suite to cover all Track 6 engine and certificate
frontiers:

1. **Theorem 8a (`atmost_k_pigeonhole_unsat`):**
   For any domain `Dom`, role `R`, filler `C`, cardinality bound `k : Nat`,
   and `(k + 1)` pairwise distinct `R`-fillers `w : Fin (k + 1) → Dom` in `C`,
   asserting `AtMost k R C` (`∀ f : Fin (k + 1) → Dom, (∀ i, R x (f i) ∧ C (f i)) → ∃ i j, i ≠ j ∧ f i = f j`)
   is unsatisfiable (`False`), justifying the generalized `AtMost(k)` / `AtLeast(k)`
   kernel certificate replay in `kernel_cert.rs`.

2. **Theorem 8b (`dense_rat_bound_refutation_sound`):**
   Soundness of native dense `Rat` (`mkRat`) interval refutation for `xsd:decimal`
   certificates: if a lower bound `a` and upper bound `b` satisfy `b < a`, or
   `a = b` with at least one strict inequality, no rational `x : Rat` can satisfy
   both bounds simultaneously; conversely, `rat_open_interval_nonempty_witness`
   exhibits a witness inside `(1.5, 1.6)`, ruling out unsound discrete `+1`
   tightening on dense decimal intervals.

3. **Theorem 8c (`nonempty_fast_index_sound`):**
   For any ontology precheck predicate `P` and sound `O(1)` fast-index filter
   `guard` satisfying `P q = true → guard q = true` (as implemented by
   `NonemptyFastIndex` in `services/nonempty.rs` for `binary_named_def_count`,
   `has_forall_subclass`, `has_singleton_nominal_carrier`, and
   `has_finite_nominal_def`), short-circuiting on `guard q = false` yields the
   exact same boolean result as running the full `O(|O|)` scan `P q`.

4. **Theorem 8d (`shif_coupling_decline_latch_sound`):**
   On an immutable ontology snapshot `O`, latching the outcome `none` of a
   deterministic SHIF coupling precheck (`shif_coupling_declined : OnceLock<()>`)
   so warm calls skip redundant locality extraction and proceed directly to the
   complete fallback classifier `fallback O` produces the exact same taxonomy as
   re-running the coupling check on every call.
-/

namespace SroiqProofs

/-! ## Part 1: Generalized Qualified Cardinality Pigeonhole Refutation (`AtMost(k)`) -/

/-- Semantic encoding of `≤ k R.C` at `x`: among any `k + 1` qualified
    `R`-successors of `x` in `C`, at least two must coincide. -/
def AtMostK {Dom : Type} (R : Dom → Dom → Prop) (C : Dom → Prop) (k : Nat) (x : Dom) : Prop :=
  ∀ f : Fin (k + 1) → Dom,
    (∀ i, R x (f i) ∧ C (f i)) →
    ∃ i j : Fin (k + 1), i ≠ j ∧ f i = f j

/-- Semantic encoding of `≥ (k + 1) R.C` at `x`: there exist `k + 1` pairwise
    distinct qualified `R`-successors of `x` in `C`. -/
def AtLeastSuccK {Dom : Type} (R : Dom → Dom → Prop) (C : Dom → Prop) (k : Nat) (x : Dom) : Prop :=
  ∃ w : Fin (k + 1) → Dom,
    (∀ i, R x (w i) ∧ C (w i)) ∧
    (∀ i j : Fin (k + 1), i ≠ j → w i ≠ w j)

/-- **Theorem 8a (Generalized Qualified Cardinality Pigeonhole Unsatisfiability):**
    For every `k : Nat`, asserting both `≥ (k + 1) R.C` and `≤ k R.C` at any
    individual `x` yields `False`. -/
theorem atmost_k_pigeonhole_unsat {Dom : Type}
    (R : Dom → Dom → Prop) (C : Dom → Prop) (k : Nat) (x : Dom)
    (hGe : AtLeastSuccK R C k x)
    (hLe : AtMostK R C k x) : False := by
  rcases hGe with ⟨w, hFill, hInj⟩
  rcases hLe w hFill with ⟨i, j, hNe, hEq⟩
  exact hInj i j hNe hEq

/-! ## Part 2: Native Dense `Rat` Bound Refutation Soundness (`xsd:decimal`) -/

/-- Exact dense lower/upper bound predicate over Lean 4 Core `Rat`. -/
def SatisfiesLower (lo : Rat) (strict : Bool) (x : Rat) : Prop :=
  if strict then lo < x else lo ≤ x

def SatisfiesUpper (hi : Rat) (strict : Bool) (x : Rat) : Prop :=
  if strict then x < hi else x ≤ hi

/-- **Theorem 8b (Dense `Rat` Bound Refutation Soundness):**
    If `hi < lo`, or `lo = hi` with at least one strict endpoint (`loStrict ∨ hiStrict`),
    then no rational `x : Rat` satisfies both `SatisfiesLower lo loStrict x` and
    `SatisfiesUpper hi hiStrict x`. -/
theorem dense_rat_bound_refutation_sound
    (lo hi x : Rat) (loStrict hiStrict : Bool)
    (hLo : SatisfiesLower lo loStrict x)
    (hHi : SatisfiesUpper hi hiStrict x)
    (hConflict : hi < lo ∨ (lo = hi ∧ (loStrict = true ∨ hiStrict = true))) : False := by
  have hLoLe : lo ≤ x := by
    unfold SatisfiesLower at hLo
    cases loStrict <;> simp at hLo
    · exact hLo
    · exact Rat.le_of_lt hLo
  have hHiLe : x ≤ hi := by
    unfold SatisfiesUpper at hHi
    cases hiStrict <;> simp at hHi
    · exact hHi
    · exact Rat.le_of_lt hHi
  rcases hConflict with hGt | ⟨hEq, hStrict⟩
  · have hLe : lo ≤ hi := Rat.le_trans hLoLe hHiLe
    exact Rat.not_le.mpr hGt hLe
  · subst hEq
    rcases hStrict with hL | hH
    · subst hL
      unfold SatisfiesLower at hLo
      simp at hLo
      exact Rat.not_le.mpr hLo hHiLe
    · subst hH
      unfold SatisfiesUpper at hHi
      simp at hHi
      exact Rat.not_le.mpr hHi hLoLe

/-- Witness that dense `Rat` intervals such as `(1.5, 1.6)` are non-empty (`1.55`),
    justifying why `kernel_cert.rs` maps `xsd:decimal` to native `Rat` instead of
    discrete `Int` tightening. -/
theorem rat_open_interval_nonempty_witness :
    ∃ x : Rat, mkRat 3 2 < x ∧ x < mkRat 8 5 :=
  ⟨mkRat 31 20, by decide, by decide⟩

/-! ## Part 3: `O(1)` Nonempty Fast-Index Early-Exit Soundness -/

/-- Guarded fast-index evaluation: skips the expensive `O(|O|)` scan `scan q`
    whenever the precomputed `O(1)` index filter `guard q` is `false`. -/
def guardedScan {Q : Type} (guard scan : Q → Bool) (q : Q) : Bool :=
  if guard q then scan q else false

/-- **Theorem 8c (`O(1)` Nonempty Fast-Index Soundness):**
    Whenever `guard` is a sound necessary condition for `scan`
    (`∀ q, scan q = true → guard q = true`), `guardedScan guard scan q` agrees
    identically with `scan q` on every query `q`. -/
theorem nonempty_fast_index_sound {Q : Type}
    (guard scan : Q → Bool)
    (hSound : ∀ q, scan q = true → guard q = true)
    (q : Q) :
    guardedScan guard scan q = scan q := by
  unfold guardedScan
  cases hG : guard q with
  | true => rfl
  | false =>
      cases hS : scan q with
      | false => rfl
      | true =>
          have hTrue := hSound q hS
          rw [hG] at hTrue
          cases hTrue

/-! ## Part 4: Immutable-Snapshot SHIF Coupling Decline Latching Soundness -/

/-- Unlatched classification pipeline: tries deterministic coupling `couple O`,
    falling back to `fallback O` when coupling returns `none`. -/
def classifyUnlatched {Ont Tax : Type}
    (couple : Ont → Option Tax) (fallback : Ont → Tax) (O : Ont) : Tax :=
  match couple O with
  | some h => h
  | none => fallback O

/-- Latched warm classification pipeline: once `declined = true` witnesses
    `couple O = none` on immutable snapshot `O`, subsequent calls bypass `couple O`
    and invoke `fallback O` directly. -/
def classifyLatched {Ont Tax : Type}
    (couple : Ont → Option Tax) (fallback : Ont → Tax) (declined : Bool) (O : Ont) : Tax :=
  if declined then fallback O else classifyUnlatched couple fallback O

/-- **Theorem 8d (SHIF Coupling Decline Latching Exactness):**
    If the latch invariant `declined = true → couple O = none` holds on the
    current immutable ontology snapshot `O`, then `classifyLatched` returns the
    exact same taxonomy as `classifyUnlatched`. -/
theorem shif_coupling_decline_latch_sound {Ont Tax : Type}
    (couple : Ont → Option Tax) (fallback : Ont → Tax) (declined : Bool) (O : Ont)
    (hInv : declined = true → couple O = none) :
    classifyLatched couple fallback declined O = classifyUnlatched couple fallback O := by
  unfold classifyLatched classifyUnlatched
  cases declined with
  | false => rfl
  | true =>
      have hNone := hInv rfl
      rw [hNone]
      simp

end SroiqProofs
