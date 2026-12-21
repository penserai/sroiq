import SroiqProofs.Semantics

/-!
# Theorem 9: Realization Non-Subsumption Pruning, Incident-Only Component
# Automorphism Soundness, Arbitrary-`k` `List.Nodup` Cardinality, Discrete
# IEEE-754 Order-Rank Refutation, and Product-DFA Regex Disjointness

Extends the Lean 4 `v4.36.0` (core `Init`-only, zero Mathlib, zero custom
assumptions) verification suite to cover all Track 7 engine and certificate
frontiers:

1. **Theorem 9a (`individual_witness_refutes_subsumption`):**
   Soundness of Track 7A's individual-model non-subsumption filter in Pass 2 of
   realization (`services.rs`): on a consistent ontology `O`, if there exists a
   named individual `a` with `O ⊨ C(a)` and `O ⊭ D(a)`, then `O ⊭ C ⊑ D`
   immediately with zero tableau queries.

2. **Theorem 9b (`component_local_automorphism_sound`):**
   Soundness of Track 7A's incident-only component automorphism check
   (`verifies_private_component_automorphism`): if a bijection `f` fixes every
   non-incident formula outside the union `L ∪ R` of two components' incident
   formulas, then preserving the multiset of `L ∪ R` is equivalent to preserving
   the multiset of the entire ontology `O`.

3. **Theorem 9c (`list_nodup_atmost_atleast_unsat`):**
   Arbitrary-`k` (`∀ k m : Nat, k < m`) qualified cardinality unsatisfiability
   under `List.Nodup` semantics, supporting one-hop role/filler subsumption
   lifting (`R ⊑ S`, `C ⊑ D`) and removing the `k ≤ 6` export ceiling in
   `kernel_cert.rs`.

4. **Theorem 9d (`ieee_rank_order_iso_unsat`):**
   Soundness of discrete gap-free IEEE-754 `Int` order-rank refutation: for any
   strictly order-preserving embedding `rank : Val → Int`, an empty discrete
   open interval `rank a < rank x ∧ rank x < rank a + 1` (e.g. `1.0 < x < nextUp(1.0)`)
   is unsatisfiable over `Val`.

5. **Theorem 9e (`dfa_product_invariant_disjoint`):**
   Soundness of computable product-DFA invariant refutation for disjoint
   `Facet::Pattern` regular expressions (`L(D₁) ∩ L(D₂) = ∅`), justifying
   Track 7B's inline `prod_inv` / `prod_run` / `prod_disjoint` certificates in
   `kernel_cert.rs`.
-/

namespace SroiqProofs

/-! ## Part 1: Individual-Model Non-Subsumption Pruning Soundness (Track 7A) -/

/-- **Theorem 9a (Individual-Model Non-Subsumption Pruning):**
    If an ontology `O` entails `C(a)` for some individual `a` (`O ⊨ C(a)`) and
    does NOT entail `D(a)` (`¬ (O ⊨ D(a))`), then `O` cannot entail `C ⊑ D`. -/
theorem individual_witness_refutes_subsumption
    (O : Ontology) (a : IndName) (C D : Concept)
    (hCa : Entails O (.classAssertion C a))
    (hNotDa : ¬ Entails O (.classAssertion D a)) :
    ¬ Entails O (.subClassOf C D) := by
  intro hSub
  apply hNotDa
  intro I hMod
  exact hSub I hMod _ (hCa I hMod)

/-! ## Part 2: Incident-Only Private-Component Automorphism Soundness (Track 7A) -/

/-- Count occurrences of `x` in a list (exact multiset multiplicity). -/
def listCount {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => (if y = x then 1 else 0) + listCount x ys

private theorem listCount_append {α : Type} [DecidableEq α] (x : α) (xs ys : List α) :
    listCount x (xs ++ ys) = listCount x xs + listCount x ys := by
  induction xs with
  | nil => simp [listCount]
  | cons y ys' ih =>
      simp only [List.cons_append, listCount, ih]
      omega

private theorem listCount_map_id {α : Type} [DecidableEq α] (f : α → α) (xs : List α)
    (hFix : ∀ y ∈ xs, f y = y) (x : α) :
    listCount x (xs.map f) = listCount x xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      have hy : f y = y := hFix y (List.mem_cons_self)
      have hys : ∀ z ∈ ys, f z = z := fun z hz => hFix z (List.mem_cons_of_mem y hz)
      simp only [List.map_cons, listCount, hy, ih hys]

/-- **Theorem 9b (Incident-Only Component Automorphism Soundness):**
    When an ontology partitions into `incident ++ untouched` where every axiom
    in `untouched` is fixed by the component swap `f`, `f` preserves the full
    ontology multiset `incident ++ untouched` if and only if `f` preserves the
    incident-only multiset `incident`. -/
theorem component_local_automorphism_sound {α : Type} [DecidableEq α]
    (f : α → α) (incident untouched : List α)
    (hFixed : ∀ ax ∈ untouched, f ax = ax) :
    (∀ ax, listCount ax ((incident ++ untouched).map f) = listCount ax (incident ++ untouched)) ↔
    (∀ ax, listCount ax (incident.map f) = listCount ax incident) := by
  constructor
  · intro hAll ax
    have h := hAll ax
    rw [List.map_append, listCount_append, listCount_append,
        listCount_map_id f untouched hFixed ax] at h
    omega
  · intro hLoc ax
    rw [List.map_append, listCount_append, listCount_append,
        listCount_map_id f untouched hFixed ax, hLoc ax]

/-! ## Part 3: Arbitrary-`k` `List.Nodup` Qualified Cardinality Soundness (Track 7B) -/

/-- **Theorem 9c (Arbitrary-`k` `List.Nodup` Cardinality Unsatisfiability with Lifting):**
    For arbitrary `k m : Nat` with `k < m`, asserting `≥ m R₁.C₁` and `≤ k R₂.C₂`
    at `x` under `R₁ ⊑ R₂` and `C₁ ⊑ C₂` is unsatisfiable (`False`). -/
theorem list_nodup_atmost_atleast_unsat {Dom : Type}
    (R₁ R₂ : Dom → Dom → Prop) (C₁ C₂ : Dom → Prop) (k m : Nat) (x : Dom)
    (hLt : k < m)
    (hSubR : ∀ u v, R₁ u v → R₂ u v)
    (hSubC : ∀ u, C₁ u → C₂ u)
    (hGe : ∃ ws : List Dom, ws.length = m ∧ ws.Nodup ∧ (∀ y ∈ ws, R₁ x y ∧ C₁ y))
    (hLe : ∀ ws : List Dom, ws.Nodup → (∀ y ∈ ws, R₂ x y ∧ C₂ y) → ws.length ≤ k) :
    False := by
  rcases hGe with ⟨ws, hLen, hNd, hMem⟩
  have hMem₂ : ∀ y ∈ ws, R₂ x y ∧ C₂ y := fun y hy =>
    ⟨hSubR x y (hMem y hy).1, hSubC y (hMem y hy).2⟩
  have hBound : ws.length ≤ k := hLe ws hNd hMem₂
  omega

/-! ## Part 4: Discrete IEEE-754 Order-Preserving `Int` Rank Soundness (Track 7B) -/

/-- **Theorem 9d (Discrete IEEE-754 Order-Rank Refutation Soundness):**
    Given any strictly order-preserving embedding `rank : Val → Int` of a
    totally ordered discrete value space (`xsd:float` / `xsd:double`), no value
    `x : Val` can lie strictly between two adjacent ranks `r` and `r + 1`. -/
theorem ieee_rank_order_iso_unsat {Val : Type}
    (ltVal : Val → Val → Prop)
    (rank : Val → Int)
    (hIso : ∀ u v, ltVal u v → rank u < rank v)
    (lo hi x : Val)
    (hAdj : rank hi ≤ rank lo + 1)
    (hLo : ltVal lo x)
    (hHi : ltVal x hi) : False := by
  have h1 : rank lo < rank x := hIso lo x hLo
  have h2 : rank x < rank hi := hIso x hi hHi
  omega

/-! ## Part 5: Computable Product-DFA Regex Disjointness Soundness (Track 7B) -/

/-- Generic deterministic finite automaton run over a character list. -/
def dfaRun {S : Type} (step : S → Char → S) : S → List Char → S
  | q, [] => q
  | q, c :: cs => dfaRun step (step q c) cs

private theorem dfa_product_invariant_preserved {S₁ S₂ : Type}
    (step₁ : S₁ → Char → S₁) (step₂ : S₂ → Char → S₂)
    (inv : S₁ → S₂ → Bool)
    (hStep : ∀ q₁ q₂ c, inv q₁ q₂ = true → inv (step₁ q₁ c) (step₂ q₂ c) = true) :
    ∀ (cs : List Char) (q₁ : S₁) (q₂ : S₂),
      inv q₁ q₂ = true → inv (dfaRun step₁ q₁ cs) (dfaRun step₂ q₂ cs) = true
  | [], _, _, h => h
  | c :: cs, q₁, q₂, h =>
      dfa_product_invariant_preserved step₁ step₂ inv hStep cs _ _ (hStep q₁ q₂ c h)

/-- **Theorem 9e (Product-DFA Regex Disjointness Soundness):**
    If a boolean product invariant `inv : S₁ → S₂ → Bool` holds at the start
    pair `(s₁, s₂)`, is preserved by every character step `(step₁, step₂)`, and
    never holds on any jointly accepting pair `(acc₁ q₁ = true ∧ acc₂ q₂ = true)`,
    then no string `s : String` can be accepted by both DFAs simultaneously. -/
theorem dfa_product_invariant_disjoint {S₁ S₂ : Type}
    (step₁ : S₁ → Char → S₁) (acc₁ : S₁ → Bool) (s₁ : S₁)
    (step₂ : S₂ → Char → S₂) (acc₂ : S₂ → Bool) (s₂ : S₂)
    (inv : S₁ → S₂ → Bool)
    (hInit : inv s₁ s₂ = true)
    (hStep : ∀ q₁ q₂ c, inv q₁ q₂ = true → inv (step₁ q₁ c) (step₂ q₂ c) = true)
    (hDisj : ∀ q₁ q₂, inv q₁ q₂ = true → acc₁ q₁ = true → acc₂ q₂ = true → False)
    (s : String)
    (hM₁ : acc₁ (dfaRun step₁ s₁ s.toList) = true)
    (hM₂ : acc₂ (dfaRun step₂ s₂ s.toList) = true) : False := by
  have hReach := dfa_product_invariant_preserved step₁ step₂ inv hStep s.toList s₁ s₂ hInit
  exact hDisj _ _ hReach hM₁ hM₂

end SroiqProofs
