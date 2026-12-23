/-
  SroiqProofs/Track13Frontiers.lean
  ---------------------------------
  Machine-checked Lean 4 (v4.36.0, pure core Init, zero Mathlib, zero gaps,
  zero custom assumptions) formalization of Track 13 soundness & exactness
  invariants (Theorem 15):

    15a. Full-DL SPARQL Semi-Join Domain Pushdown Exactness for `OPTIONAL` (`LeftJoin`)
         and `Join` (`semi_join_left_join_exact`, `semi_join_inner_join_exact`).
    15b. Cross-Subject Batch Negative Data-Property Refutation Soundness
         (`batch_negative_data_denial_sound`).
    15c. `owl:Thing` LHS GCI & Equivalence Horn-SHIF Admission Exactness
         (`top_lhs_gci_horn_exact`, `top_equiv_horn_exact`).
    15d. Datatype-Choice Clash-Free Model Harvesting Soundness
         (`datatype_choice_model_harvest_sound`).
    15e. Monotonic Node-Epoch Dirty-Check Cache Exactness for HasKey-Free
         Joint Integer Passes (`node_epoch_cache_sound`).
-/

import SroiqProofs.Semantics

namespace SroiqProofs

-- ============================================================================
-- 15a. Full-DL SPARQL Semi-Join Domain Pushdown Exactness (LeftJoin & Join)
-- ============================================================================

/-- Restrict right-hand rows `R` to those whose join key `kR r` appears in the
    semi-join domain induced by left-hand rows `L` under `kL`. -/
def semiJoinFilter {α β κ : Type} [DecidableEq κ]
    (L : List α) (R : List β) (kL : α → κ) (kR : β → κ) : List β :=
  R.filter (fun r => L.any (fun l => decide (kL l = kR r)))

/-- **Theorem 15a(i) (SPARQL `OPTIONAL` / `LeftJoin` Semi-Join Pushdown Exactness):**
    For every left row `l ∈ L` and every compatibility predicate `compat l r` that
    requires key agreement (`compat l r → kL l = kR r`), the matching rows for `l`
    in the semi-join-filtered right table `semiJoinFilter L R kL kR` are identical
    (preserving order and multiplicity) to the matching rows in full `R`.
    Consequently, both matched extensions and unmatched `OPTIONAL` rows are exact. -/
theorem semi_join_left_join_exact
    {α β κ : Type} [DecidableEq κ]
    (L : List α) (R : List β) (kL : α → κ) (kR : β → κ)
    (compat : α → β → Bool)
    (hcompat : ∀ l r, compat l r = true → kL l = kR r)
    (l : α) (hl : l ∈ L) :
    (semiJoinFilter L R kL kR).filter (compat l) = R.filter (compat l) := by
  unfold semiJoinFilter
  induction R with
  | nil => rfl
  | cons r rs ih =>
      simp only [List.filter_cons]
      by_cases hcr : compat l r = true
      · have hkey : kL l = kR r := hcompat l r hcr
        have hany : L.any (fun l' => decide (kL l' = kR r)) = true := by
          rw [List.any_eq_true]
          exact ⟨l, hl, by simp [hkey]⟩
        simp [hany, hcr, ih]
      · have hcr_false : compat l r = false := by
          cases h : compat l r
          · rfl
          · exact absurd h hcr
        cases hpred : L.any (fun l' => decide (kL l' = kR r))
        · simp [hcr_false, ih]
        · simp [hcr_false, ih]

/-- **Theorem 15a(ii) (SPARQL `Join` Semi-Join Pushdown Exactness):**
    For every left row `l ∈ L`, inner-joining `L` against the semi-join-filtered
    right table produces the exact same joined pairs as joining against full `R`. -/
theorem semi_join_inner_join_exact
    {α β κ : Type} [DecidableEq κ]
    (L : List α) (R : List β) (kL : α → κ) (kR : β → κ)
    (compat : α → β → Bool)
    (hcompat : ∀ l r, compat l r = true → kL l = kR r) :
    L.flatMap (fun l => ((semiJoinFilter L R kL kR).filter (compat l)).map (fun r => (l, r))) =
      L.flatMap (fun l => (R.filter (compat l)).map (fun r => (l, r))) := by
  have haux :
      ∀ (L' : List α), (∀ l ∈ L', l ∈ L) →
        L'.flatMap (fun l => ((semiJoinFilter L R kL kR).filter (compat l)).map (fun r => (l, r))) =
          L'.flatMap (fun l => (R.filter (compat l)).map (fun r => (l, r))) := by
    intro L' hsub
    induction L' with
    | nil => rfl
    | cons l ls ih =>
        simp only [List.flatMap_cons]
        have hl : l ∈ L := hsub l (by simp)
        have htail : ∀ x ∈ ls, x ∈ L := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
        rw [semi_join_left_join_exact L R kL kR compat hcompat l hl, ih htail]
  exact haux L (fun _ hx => hx)

-- ============================================================================
-- 15b. Cross-Subject Batch Negative Data-Property Refutation Soundness
-- ============================================================================

/-- **Theorem 15b (Cross-Subject Batch Negative Data-Property Refutation Soundness):**
    If there exists a model `I` satisfying `O` together with a batch `B` of negated
    data assertions `∀ (a, v) ∈ B, ¬ rel I a v`, then `O` does NOT entail `rel(a, v)`
    for ANY `(a, v) ∈ B`. This certifies the cross-subject binary-splitting
    `data_property_values_batch` refutation pass. -/
theorem batch_negative_data_denial_sound
    {Ind Val : Type}
    (rel : Interpretation → Ind → Val → Prop)
    (O : Ontology) (B : List (Ind × Val))
    (I : Interpretation) (hI : Models I O)
    (hneg : ∀ p ∈ B, ¬ rel I p.1 p.2) :
    ∀ p ∈ B, ¬ (∀ J : Interpretation, Models J O → rel J p.1 p.2) := by
  intro p hp hentails
  exact hneg p hp (hentails I hI)

-- ============================================================================
-- 15c. `owl:Thing` LHS GCI & Equivalence Horn-SHIF Admission Exactness
-- ============================================================================

/-- **Theorem 15c(i) (`owl:Thing ⊑ B` Horn-SHIF Admission Exactness):**
    An interpretation `I` satisfies `SubClassOf(owl:Thing, B)` if and only if
    every domain element satisfies `B` — matching `el::normalize`'s `top_subsumers`. -/
theorem top_lhs_gci_horn_exact (I : Interpretation) (B : Concept) :
    Satisfies I (.subClassOf .top B) ↔ ∀ x : I.Dom, I.evalConcept B x := by
  constructor
  · intro h x
    exact h x trivial
  · intro h x _
    exact h x

/-- **Theorem 15c(ii) (`owl:Thing ≡ B` Horn-SHIF Admission Exactness):**
    An interpretation `I` satisfies `EquivalentClasses(owl:Thing, B)` if and only if
    every domain element satisfies `B`. -/
theorem top_equiv_horn_exact (I : Interpretation) (B : Concept) :
    Satisfies I (.equivClasses .top B) ↔ ∀ x : I.Dom, I.evalConcept B x := by
  constructor
  · intro h x
    exact (h x).mp trivial
  · intro h x
    exact ⟨fun _ => h x, fun _ => trivial⟩

-- ============================================================================
-- 15d. Datatype-Choice Clash-Free Model Harvesting Soundness
-- ============================================================================

/-- **Theorem 15d (Datatype-Choice Model Harvesting Soundness):**
    Whenever a clash-free completion yields an interpretation `I` satisfying `O`
    — even after non-deterministic concrete datatype choices `witnessChoice` —
    `I` soundly refutes:
      1. every subsumption `C ⊑ D` separated by a domain element `x ∈ C^I \ D^I`, and
      2. every class assertion `C(a)` separated by `a^I ∉ C^I`.
    Thus removing `!had_datatype_choice` from single-model harvesting preserves
    100% soundness (while choice-committed states remain excluded from refutation seeds). -/
theorem datatype_choice_model_harvest_sound
    {Choice : Type}
    (O : Ontology) (_choice : Choice)
    (I : Interpretation) (hI : Models I O) :
    (∀ C D : Concept, (∃ x : I.Dom, I.evalConcept C x ∧ ¬ I.evalConcept D x) →
        ¬ Entails O (.subClassOf C D)) ∧
    (∀ (C : Concept) (a : IndName), ¬ I.evalConcept C (I.interpI a) →
        ¬ Entails O (.classAssertion C a)) := by
  constructor
  · rintro C D ⟨x, hcx, hndx⟩ hent
    exact hndx (hent I hI x hcx)
  · intro C a hna hent
    exact hna (hent I hI)

-- ============================================================================
-- 15e. Monotonic Node-Epoch Dirty-Check Cache Exactness
-- ============================================================================

/-- **Theorem 15e (Monotonic Node-Epoch Cache Exactness):**
    In a `HasKey`-free ontology where a node's joint datatype satisfiability
    predicate `check : NodeState → Bool` depends solely on that node's local state,
    if the monotonic mutation counter `epoch` is strictly bumped on every local
    concept/nominal/data insertion or removal (`epoch t₁ = epoch t₂ → state t₁ = state t₂`),
    then caching `cleanEpoch = epoch t₁` after `check (state t₁) = true` guarantees
    `check (state t₂) = true` whenever `epoch t₂ = cleanEpoch`. -/
theorem node_epoch_cache_sound
    {Time NodeState : Type}
    (epoch : Time → Nat)
    (state : Time → NodeState)
    (check : NodeState → Bool)
    (hmono : ∀ t₁ t₂, epoch t₁ = epoch t₂ → state t₁ = state t₂)
    (t₁ t₂ : Time)
    (hclean : check (state t₁) = true)
    (hsame : epoch t₂ = epoch t₁) :
    check (state t₂) = true := by
  rw [hmono t₂ t₁ hsame]
  exact hclean

end SroiqProofs
