/-
  SroiqProofs/Track10Frontiers.lean
  ---------------------------------
  Machine-checked Lean 4 (v4.36.0, pure core Init, zero Mathlib, zero gaps,
  zero custom assumptions) formalization of Track 10 soundness & completeness
  invariants (Theorem 12):

    12a. Compact `DifferentIndividuals` Clique Group Equivalence
         (`different_individuals_clique_group_equiv`).
    12b. Inconsistent Ontology Taxonomy Short-Circuit Exactness
         (`inconsistent_ontology_all_concepts_unsatisfiable`).
    12c. Finite `DataRange::OneOf` Range Intersection Conservative Extension
         (`nonempty_data_oneof_range_conservative`).
    12d. Capacity-Inert `ObjectHasValue` + Upper-Cardinality Non-Merge Soundness
         (`capacity_inert_has_value_upper_bound_no_merge`).
    12e. Zero-Allocation Subset + Cardinality Label Equality Exactness
         (`nodup_subset_length_eq_iff`).
    12f. Session-Shared Saturated Base Model Simultaneous Witness Soundness
         (`shared_saturated_abox_harvest_sound`).
    12g. Isolated Fresh TBox Probe Equisatisfiability
         (`isolated_fresh_probe_equisatisfiable`).
-/

import SroiqProofs.Semantics
import SroiqProofs.DisjointUnionIsolation

namespace SroiqProofs

-- ============================================================================
-- 12a. Compact `DifferentIndividuals` Clique Group Equivalence
-- ============================================================================

/-- Pairwise explicit inequality constraint induced by a `DifferentIndividuals`
    list `L` under a canonical-representative map `canon : α → β`: equating `x`
    and `y` violates the explicit clique iff there exist two distinct positions
    `i ≠ j` in `L` whose canonical representatives match `(x, y)` or `(y, x)`. -/
def PairwiseCliqueViolation {α β : Type} (canon : α → β) (L : List α) (x y : β) : Prop :=
  ∃ (i j : Fin L.length), i ≠ j ∧
    ((canon L[i] = x ∧ canon L[j] = y) ∨ (canon L[i] = y ∧ canon L[j] = x))

/-- Compact `DistinctGroup` membership lookup with `introduced_from = 0`:
    - when `x = y`, some group appears at two distinct indices mapping to `x`;
    - when `x ≠ y`, `x` and `y` both belong to the canonical image of `L`. -/
def CompactGroupViolation {α β : Type} (canon : α → β) (L : List α) (x y : β) : Prop :=
  (x = y ∧ ∃ (i j : Fin L.length), i ≠ j ∧ canon L[i] = x ∧ canon L[j] = x) ∨
  (x ≠ y ∧ (∃ i : Fin L.length, canon L[i] = x) ∧ (∃ j : Fin L.length, canon L[j] = y))

/-- **Theorem 12a (Compact `DifferentIndividuals` Clique Group Equivalence)**:
    Replacing the `k*(k-1)/2` explicit pairwise inequality records of a
    `DifferentIndividuals` clique `L` with a single `DistinctGroup`
    (`introduced_from = 0`) detects the exact same violations across arbitrary
    merges and canonical-representative rewritings `canon`. -/
theorem different_individuals_clique_group_equiv
    {α β : Type} (canon : α → β) (L : List α) (x y : β) :
    CompactGroupViolation canon L x y ↔ PairwiseCliqueViolation canon L x y := by
  constructor
  · rintro (⟨rfl, i, j, hij, hi, hj⟩ | ⟨hne, ⟨i, hi⟩, ⟨j, hj⟩⟩)
    · exact ⟨i, j, hij, Or.inl ⟨hi, hj⟩⟩
    · refine ⟨i, j, ?_, Or.inl ⟨hi, hj⟩⟩
      intro heq
      subst heq
      exact hne (hi.symm.trans hj)
  · rintro ⟨i, j, hij, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩
    · by_cases hxy : x = y
      · subst hxy
        exact Or.inl ⟨rfl, i, j, hij, hi, hj⟩
      · exact Or.inr ⟨hxy, ⟨i, hi⟩, ⟨j, hj⟩⟩
    · by_cases hxy : x = y
      · subst hxy
        exact Or.inl ⟨rfl, i, j, hij, hi, hj⟩
      · exact Or.inr ⟨hxy, ⟨j, hj⟩, ⟨i, hi⟩⟩

-- ============================================================================
-- 12b. Inconsistent Ontology Taxonomy Short-Circuit Exactness
-- ============================================================================

/-- **Theorem 12b (Inconsistent Ontology Taxonomy Short-Circuit Exactness)**:
    When `O` is inconsistent (`¬ Consistent O`), every named concept `C` is
    unsatisfiable (`O ⊨ C ⊑ ⊥`), so classification may immediately return the
    all-unsatisfiable hierarchy without probing individual concepts. -/
theorem inconsistent_ontology_all_concepts_unsatisfiable
    (O : Ontology) (hIncons : ¬ Consistent O) (C : ConceptName) :
    Entails O (.subClassOf (.named C) .bot) := by
  intro I hMod
  exact False.elim (hIncons ⟨I, hMod⟩)

-- ============================================================================
-- 12c. Finite `DataRange::OneOf` Range Intersection Conservative Extension
-- ============================================================================

/-- **Theorem 12c (Finite `DataRange::OneOf` Conservative Model Extension)**:
    Let `D` be a domain of concrete data values, `L : List D` a finite
    enumerated range (`DataOneOf`), and `Valid : D → Prop` the conjunction of
    own-datatype validity and all inherited ranges on data property `p`.
    Suppose:
    1. `W : List D` is a duplicate-free list of at least `req` witnesses drawn
       from `L` that each satisfy `Valid`, and
    2. every asserted/has-value pair `(x, v)` in `Asserted` satisfies `v ∈ L`
       and `Valid v`.
    Define the extended data-property interpretation `pExt x v` as
    `Asserted x v ∨ v ∈ W`. Then:
    - every tuple `(x, v)` in `pExt` lies inside `L` and satisfies `Valid v`
      (hence satisfies `DataPropertyRange(p, OneOf(L))` and all inherited
      ranges),
    - every asserted/has-value tuple in `Asserted` is preserved, and
    - every individual `x` has at least `req` pairwise distinct `pExt`-values
      (satisfying any universal `≥ req p.rdfs:Literal` constraint) without
      modifying any object concept interpretation. -/
theorem nonempty_data_oneof_range_conservative
    {Obj D : Type}
    (L W : List D) (Valid : D → Prop)
    (Asserted : Obj → D → Prop) (req : Nat)
    (hNodup : W.Nodup)
    (hLen : req ≤ W.length)
    (hWInL : ∀ v ∈ W, v ∈ L ∧ Valid v)
    (hAssInL : ∀ x v, Asserted x v → v ∈ L ∧ Valid v) :
    let pExt : Obj → D → Prop := fun x v => Asserted x v ∨ v ∈ W
    (∀ x v, pExt x v → v ∈ L ∧ Valid v) ∧
    (∀ x v, Asserted x v → pExt x v) ∧
    (∀ x : Obj, ∃ S : List D, S.Nodup ∧ req ≤ S.length ∧ ∀ v ∈ S, pExt x v) := by
  intro pExt
  refine ⟨?_, ?_, ?_⟩
  · intro x v h
    rcases h with hA | hW
    · exact hAssInL x v hA
    · exact hWInL v hW
  · intro x v hA
    exact Or.inl hA
  · intro _
    exact ⟨W, hNodup, hLen, fun _ hv => Or.inr hv⟩

-- ============================================================================
-- 12d. Capacity-Inert `ObjectHasValue` + Upper-Cardinality Non-Merge Soundness
-- ============================================================================

/-- **Theorem 12d (Capacity-Inert `ObjectHasValue` Non-Merge Soundness)**:
    Suppose an upper-cardinality constraint `≤ m r.⊤` (`m ≥ 1`) applies to a
    class `C` whose inherited `r`-generators comprise:
    - `hv` distinct nominal `ObjectHasValue(q, o)` targets (with `q ⊑* r`),
    - `nt` non-`⊤` existential/min-cardinality witness demands, and
    - `topMin` universal `≥ k r.⊤` lower-bound demand.
    If `hv + nt ≤ m`, `topMin ≤ m`, and `hv > 0 → nt = 0`, then choosing
    `total = max (hv + nt) topMin` outgoing `r`-edges satisfies:
    1. `total ≤ m` (the upper bound `≤ m` is never exceeded, so zero equality
       merges are forced),
    2. `hv ≤ total` and `topMin ≤ total` (every nominal `HasValue` edge and
       every `≥ topMin r.⊤` constraint is satisfied), and
    3. whenever `hv > 0`, `nt = 0` (no non-`⊤` existential filler shares an
       edge with a nominal target, so zero concepts propagate onto nominals). -/
theorem capacity_inert_has_value_upper_bound_no_merge
    (m hv nt topMin : Nat)
    (hCap : hv + nt ≤ m)
    (hTop : topMin ≤ m)
    (hNoMix : hv > 0 → nt = 0) :
    let total := Nat.max (hv + nt) topMin
    total ≤ m ∧ hv ≤ total ∧ nt ≤ total ∧ topMin ≤ total ∧ (hv > 0 → nt = 0) := by
  intro total
  refine ⟨?_, ?_, ?_, ?_, hNoMix⟩
  · exact Nat.max_le.mpr ⟨hCap, hTop⟩
  · exact Nat.le_trans (Nat.le_add_right hv nt) (Nat.le_max_left (hv + nt) topMin)
  · exact Nat.le_trans (Nat.le_add_left nt hv) (Nat.le_max_left (hv + nt) topMin)
  · exact Nat.le_max_right (hv + nt) topMin

-- ============================================================================
-- 12e. Zero-Allocation Subset + Cardinality Label Equality Exactness
-- ============================================================================

private theorem mem_erase_of_ne {α : Type} [DecidableEq α]
    {x a : α} {l : List α} (hx : x ∈ l) (hne : x ≠ a) :
    x ∈ l.erase a := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.erase_cons]
    by_cases hya : y == a
    · have hy : y = a := eq_of_beq hya
      subst hy
      simp only [hya, ↓reduceIte]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact False.elim (hne rfl)
      · exact hmem
    · simp only [hya, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (ih hmem)

private theorem length_erase_of_mem {α : Type} [DecidableEq α]
    {a : α} {l : List α} (h : a ∈ l) :
    (l.erase a).length + 1 = l.length := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.erase_cons]
    by_cases hya : y == a
    · simp [hya]
    · simp only [hya, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact False.elim (hya (beq_self_eq_true _))
      · have := ih hmem
        omega

private theorem nodup_erase {α : Type} [DecidableEq α]
    {a : α} {l : List α} (h : l.Nodup) :
    (l.erase a).Nodup := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    have hcons := List.nodup_cons.mp h
    simp only [List.erase_cons]
    by_cases hya : y == a
    · simp [hya, hcons.2]
    · simp only [hya, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih hcons.2⟩
      intro hmem
      exact hcons.1 (List.mem_of_mem_erase hmem)

private theorem nodup_subset_length_le {α : Type} [DecidableEq α] :
    ∀ (A B : List α), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, B, hNodup, hSub => by
    have hcons := List.nodup_cons.mp hNodup
    have haB : a ∈ B := hSub a (List.mem_cons_self ..)
    have hSub' : ∀ x ∈ as, x ∈ B.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hcons.1 (h ▸ hx)
      exact mem_erase_of_ne (hSub x (List.mem_cons_of_mem a hx)) hne
    have hle := nodup_subset_length_le as (B.erase a) hcons.2 hSub'
    have hlen := length_erase_of_mem haB
    simp only [List.length_cons]
    omega

/-- **Theorem 12e (Zero-Allocation Subset + Cardinality Label Equality Exactness)**:
    For duplicate-free finite label lists `A` and `B`, if `A ⊆ B` and
    `|A| = |B|`, then `A` and `B` contain the exact same elements
    (`∀ x, x ∈ A ↔ x ∈ B`). Conversely, if `∀ x, x ∈ A ↔ x ∈ B`, then
    `A ⊆ B` and `|A| = |B|`. This justifies replacing `BTreeSet` allocation in
    nominal-sensitive pairwise blocking with a zero-allocation positive-label
    count check once `L⁺(n) ⊆ L⁺(m)` has been verified. -/
theorem nodup_subset_length_eq_iff {α : Type} [DecidableEq α]
    {A B : List α} (hA : A.Nodup) (hB : B.Nodup) :
    ((∀ x ∈ A, x ∈ B) ∧ A.length = B.length) ↔ (∀ x, x ∈ A ↔ x ∈ B) := by
  constructor
  · rintro ⟨hSub, hLen⟩ x
    constructor
    · exact hSub x
    · intro hxB
      by_cases hxA : x ∈ A
      · exact hxA
      · have hSub' : ∀ y ∈ A, y ∈ B.erase x := by
          intro y hy
          have hne : y ≠ x := fun h => hxA (h ▸ hy)
          exact mem_erase_of_ne (hSub y hy) hne
        have hle := nodup_subset_length_le A (B.erase x) hA hSub'
        have hErase := length_erase_of_mem hxB
        omega
  · intro hIff
    refine ⟨fun x hx => (hIff x).mp hx, ?_⟩
    have h1 := nodup_subset_length_le A B hA (fun x hx => (hIff x).mp hx)
    have h2 := nodup_subset_length_le B A hB (fun x hx => (hIff x).mpr hx)
    omega

-- ============================================================================
-- 12f. Session-Shared Saturated Base Model Simultaneous Witness Soundness
-- ============================================================================

/-- **Theorem 12f (Session-Shared Saturated Base Model Simultaneous Soundness)**:
    A single session-cached model `I ⊨ O` simultaneously certifies:
    1. ontology consistency (`Consistent O`),
    2. non-subsumption and satisfiability for every domain element `u` with
       `u ∈ A^I ∧ u ∉ B^I`, and
    3. realization denial `¬ Entails O (C(a))` for every named individual `a`
       with `a^I ∉ C^I`.
    Thus sharing one full-ABox saturated completion across consistency,
    classification, lower-bound extraction, and realization is sound. -/
theorem shared_saturated_abox_harvest_sound
    (O : Ontology) (I : Interpretation) (hMod : Models I O) :
    Consistent O ∧
    (∀ (A B : ConceptName) (u : I.Dom),
      I.interpC A u → ¬ I.interpC B u →
      ¬ Entails O (.subClassOf (.named A) (.named B)) ∧
      ¬ Entails O (.subClassOf (.named A) .bot)) ∧
    (∀ (C : ConceptName) (a : IndName),
      ¬ I.interpC C (I.interpI a) →
      ¬ Entails O (.classAssertion (.named C) a)) := by
  refine ⟨⟨I, hMod⟩, ?_, ?_⟩
  · intro A B u hA hNotB
    refine ⟨?_, ?_⟩
    · intro hEnt; exact hNotB (hEnt I hMod u hA)
    · intro hUnsat; exact hUnsat I hMod u hA
  · intro C a hNotC hEnt
    exact hNotC (hEnt I hMod)

-- ============================================================================
-- 12g. Isolated Fresh TBox Probe Equisatisfiability
-- ============================================================================

/-- **Theorem 12g (Isolated Fresh TBox Probe Equisatisfiability)**:
    Let `T` be a nominal-free, universal-role-free TBox/RBox and `A` an
    isolated ABox whose individuals all differ from a fresh probe individual
    `fresh`, such that `T ++ A` is already proved consistent. Then for any
    isolated query concept `C`, checking `T ++ [ClassAssertion C fresh]`
    without re-seeding `A` is equisatisfiable with checking
    `T ++ A ++ [ClassAssertion C fresh]`. -/
theorem isolated_fresh_probe_equisatisfiable
    {T A : Ontology} {C : Concept} {fresh : IndName}
    (hT_iso : ∀ ax ∈ T, ax.isIsolated ∧ ax.isTBoxRBox)
    (hA_iso : ∀ ax ∈ A, ax.isIsolated ∧ ax.aboxIndsSatisfy (fun a => a ≠ fresh))
    (hC_iso : C.isIsolated)
    (hConsTA : Consistent (T ++ A)) :
    Consistent (T ++ A ++ [.classAssertion C fresh]) ↔
    Consistent (T ++ [.classAssertion C fresh]) := by
  constructor
  · rintro ⟨I, hMod⟩
    have h1 := models_append.mp hMod
    have h2 := models_append.mp h1.1
    exact ⟨I, models_append.mpr ⟨h2.1, h1.2⟩⟩
  · rintro ⟨I₁, hModProbe⟩
    rcases hConsTA with ⟨I₂, hModTA⟩
    let inLeft : IndName → Bool := fun a => decide (a = fresh)
    have hLeftProbe : ∀ ax ∈ ([.classAssertion C fresh] : Ontology),
        ax.isIsolated ∧ ax.aboxIndsSatisfy (fun a => inLeft a = true) := by
      intro ax hMem
      simp only [List.mem_singleton] at hMem
      subst hMem
      exact ⟨hC_iso, by simp [inLeft, Axiom.aboxIndsSatisfy]⟩
    have hRightA : ∀ ax ∈ A,
        ax.isIsolated ∧ ax.aboxIndsSatisfy (fun a => inLeft a = false) := by
      intro ax hMem
      rcases hA_iso ax hMem with ⟨hIso, hNe⟩
      refine ⟨hIso, ?_⟩
      cases ax with
      | classAssertion _ a =>
        simp [inLeft, hNe]
      | roleAssertion _ a b =>
        exact ⟨by simp [inLeft, hNe.1], by simp [inLeft, hNe.2]⟩
      | negRoleAssertion _ a b =>
        exact ⟨by simp [inLeft, hNe.1], by simp [inLeft, hNe.2]⟩
      | sameIndividual a b =>
        exact ⟨by simp [inLeft, hNe.1], by simp [inLeft, hNe.2]⟩
      | differentIndividuals a b =>
        exact ⟨by simp [inLeft, hNe.1], by simp [inLeft, hNe.2]⟩
      | _ => exact False.elim hNe
    have hUnion : Models (disjointUnion I₁ I₂ inLeft) (T ++ ([.classAssertion C fresh] ++ A)) :=
      models_disjointUnion hT_iso hLeftProbe hRightA hModProbe hModTA
    refine ⟨disjointUnion I₁ I₂ inLeft, ?_⟩
    have hParts := models_append.mp hUnion
    have hRest := models_append.mp hParts.2
    exact models_append.mpr ⟨models_append.mpr ⟨hParts.1, hRest.2⟩, hRest.1⟩

end SroiqProofs
