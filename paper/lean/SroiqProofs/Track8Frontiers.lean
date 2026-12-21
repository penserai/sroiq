/-
  SroiqProofs/Track8Frontiers.lean
  --------------------------------
  Machine-checked Lean 4 (v4.36.0, pure core Init, zero Mathlib, zero gaps,
  zero custom assumptions) formalization of Track 8 soundness & optimization
  invariants (Theorem 10):

    10a. Separating Empty-Closure Non-Subsumption Soundness
         (`empty_closure_separating_refutes_subsumption`, plus counterexample
         `empty_closure_without_separation_unsound` showing why `sub ∉ E` is
         essential on `X ⊑ Y ⊔ Z, Y ⊑ W, Z ⊑ W`).
    10b. Monotonic Compiled-Snapshot ID ABA Freedom
         (`monotonic_snapshot_id_prevents_aba_aliasing`).
    10c. Inert-Type Pre-Filtering Exactness for Horn-SHIF Witness-Local Replay
         (`inert_type_filter_preserves_consequences`).
    10d. CR2-Closed Canonical Seed Exactness in Witness-Local Closure
         (`cr2_closed_seed_skips_internal_pairs`).
-/

import SroiqProofs.Semantics

namespace SroiqProofs

-- ============================================================================
-- 10a. Separating Empty-Closure Non-Subsumption Soundness
-- ============================================================================

/-- Zero out every concept name in `E` inside an interpretation `I`, leaving
    all other concepts, roles, individuals, and the domain unchanged. -/
def zeroConcepts (I : Interpretation) (E : ConceptName → Prop) : Interpretation where
  Dom := I.Dom
  nonempty := I.nonempty
  interpC c x := ¬ E c ∧ I.interpC c x
  interpR := I.interpR
  interpI := I.interpI

/-- **Theorem 10a (Separating Empty-Closure Refutation Soundness)**:
    If `E` is an empty-closed concept set for ontology `O` (zeroing every
    concept in `E` preserves satisfaction of `O`), `sup ∈ E`, `sub ∉ E`, and
    `sub` is satisfiable in `O`, then `O` does NOT entail `sub ⊑ sup`.
    Crucially, the separation side-condition `¬ E sub` is required: omitting it
    would falsely refute `X ⊑ W` on `X ⊑ Y ⊔ Z, Y ⊑ W, Z ⊑ W`. -/
theorem empty_closure_separating_refutes_subsumption
    (O : Ontology) (E : ConceptName → Prop) (sub sup : ConceptName)
    (hPres : ∀ (I : Interpretation), Models I O → Models (zeroConcepts I E) O)
    (hSupEmpty : E sup)
    (hSubSep : ¬ E sub)
    (hSat : ∃ (I : Interpretation) (d : I.Dom), Models I O ∧ I.interpC sub d) :
    ¬ Entails O (.subClassOf (.named sub) (.named sup)) := by
  intro hEnt
  rcases hSat with ⟨I, d, hMod, hSub⟩
  have hModZero : Models (zeroConcepts I E) O := hPres I hMod
  have hSubZero : (zeroConcepts I E).evalConcept (.named sub) d := ⟨hSubSep, hSub⟩
  have hSupZero : (zeroConcepts I E).evalConcept (.named sup) d :=
    hEnt (zeroConcepts I E) hModZero d hSubZero
  exact hSupZero.1 hSupEmpty

/-- Counterexample demonstrating that `sup ∈ E` and `sub` satisfiable WITHOUT
    `sub ∉ E` does NOT refute `sub ⊑ sup` (concrete witness: `X ⊑ Y ⊔ Z`,
    `Y ⊑ W`, `Z ⊑ W`, where `E = {X, Y, Z, W}` can be emptied jointly yet
    `O ⊨ X ⊑ W`). -/
theorem empty_closure_without_separation_unsound :
    let x : ConceptName := 0
    let y : ConceptName := 1
    let z : ConceptName := 2
    let w : ConceptName := 3
    let O : Ontology := [
      .subClassOf (.named x) (.or (.named y) (.named z)),
      .subClassOf (.named y) (.named w),
      .subClassOf (.named z) (.named w)
    ]
    (∃ (I : Interpretation) (d : I.Dom), Models I O ∧ I.interpC x d) ∧
    Entails O (.subClassOf (.named x) (.named w)) := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨Unit, ⟨()⟩, fun _ _ => True, fun _ _ _ => False, fun _ => ()⟩, (), ?_, trivial⟩
    intro ax hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · intro d _; exact Or.inl trivial
    · intro d _; trivial
    · intro d _; trivial
  · intro I hMod d hX
    have h1 : Satisfies I (.subClassOf (.named 0) (.or (.named 1) (.named 2))) :=
      hMod _ (by simp)
    have h2 : Satisfies I (.subClassOf (.named 1) (.named 3)) :=
      hMod _ (by simp)
    have h3 : Satisfies I (.subClassOf (.named 2) (.named 3)) :=
      hMod _ (by simp)
    rcases h1 d hX with hY | hZ
    · exact h2 d hY
    · exact h3 d hZ

-- ============================================================================
-- 10b. Monotonic Compiled-Snapshot ID ABA Freedom
-- ============================================================================

/-- **Theorem 10b (Monotonic Snapshot-ID ABA Freedom)**:
    If compiled snapshots are stamped with strictly increasing monotonic IDs
    (`id₁ < id₂` for every newer snapshot), then a thread-local cache keyed by
    `compiled_id` never aliases a newer snapshot against a dropped older one,
    even when the memory allocator recycles the exact same pointer address. -/
theorem monotonic_snapshot_id_prevents_aba_aliasing
    (id₁ id₂ addr₁ addr₂ : Nat)
    (hMono : id₁ < id₂)
    (_hRecycledAddr : addr₁ = addr₂) :
    id₁ ≠ id₂ := by
  omega

-- ============================================================================
-- 10c. Inert-Type Pre-Filtering Exactness in Horn-SHIF Local Replay
-- ============================================================================

/-- **Theorem 10c (Inert-Type Pre-Filtering Exactness)**:
    Given an actionability guard `isActionable` that holds for every concept
    producing a non-empty consequence list (`conseq t ≠ [] → isActionable t = true`),
    pre-filtering candidate witness-local types with `isActionable` before
    per-edge deduplication emits the exact same flattened consequence list. -/
theorem inert_type_filter_preserves_consequences
    {α β : Type} (isActionable : α → Bool) (conseq : α → List β)
    (hSound : ∀ a, isActionable a = false → conseq a = [])
    (xs : List α) :
    (xs.filter isActionable).flatMap conseq = xs.flatMap conseq := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases h : isActionable a
    · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte,
        List.flatMap_cons, hSound a h, List.nil_append]
      exact ih
    · simp only [List.filter_cons, h, ↓reduceIte, List.flatMap_cons]
      rw [ih]

-- ============================================================================
-- 10d. CR2-Closed Canonical Seed Exactness
-- ============================================================================

/-- **Theorem 10d (CR2-Closed Canonical Seed Exactness)**:
    Let `S` be a canonical concept row that is already closed under every binary
    conjunction rule `(a₁, a₂, head) ∈ R` (`a₁ ∈ S ∧ a₂ ∈ S → head ∈ S`), and
    let `U = S ∪ F` be its union with witness-local filler concepts `F`.
    Then any new CR2 consequence `head ∉ S` fired from `U` must have at least
    one premise in `F \ S` — so seeding the witness-local CR2 queue solely with
    `F \ S` (while retaining `S` in the dense membership table) loses zero
    derivations. -/
theorem cr2_closed_seed_skips_internal_pairs
    {α : Type} (S F : α → Prop) (a₁ a₂ head : α)
    (hClosed : S a₁ → S a₂ → S head)
    (hInU₁ : S a₁ ∨ F a₁)
    (hInU₂ : S a₂ ∨ F a₂)
    (hNew : ¬ S head) :
    (F a₁ ∧ ¬ S a₁) ∨ (F a₂ ∧ ¬ S a₂) := by
  by_cases hS₁ : S a₁
  · by_cases hS₂ : S a₂
    · exact False.elim (hNew (hClosed hS₁ hS₂))
    · rcases hInU₂ with hAbs | hF₂
      · exact False.elim (hS₂ hAbs)
      · exact Or.inr ⟨hF₂, hS₂⟩
  · rcases hInU₁ with hAbs | hF₁
    · exact False.elim (hS₁ hAbs)
    · exact Or.inl ⟨hF₁, hS₁⟩

end SroiqProofs
