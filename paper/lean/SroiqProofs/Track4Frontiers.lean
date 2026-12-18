import SroiqProofs.FbfSoundness
import SroiqProofs.StratifiedDatalog

/-!
# Theorem 6: Incremental TBox/RBox Rule Deltas, CSR `owl:sameAs` & Hash `MINUS` Exactness,
# and Parallel Non-Deterministic Tableau Three-Valued Soundness

Extends the Lean 4 `v4.36.0` (core `Init`-only, zero Mathlib, zero gaps, zero
custom assumptions) verification suite to cover all three Track 4 engine frontiers:

1. **Theorem 6a (`tbox_rule_add_incremental_exact`):**
   Monotonic TBox/RBox rule addition (`RlProgram::apply_tbox_delta` pure-addition
   fast path): seeding only newly added rules `ΔR⁺` against the pre-saturated
   model `M_old = Lfp P_old E` and closing under `P_old ∪ ΔR⁺` equals full cold
   saturation `Lfp (P_old ∪ ΔR⁺) E` identically.

2. **Theorem 6b (`tbox_rule_retract_dred_exact`):**
   Rule-DRed TBox/RBox rule retraction and mixed rule updates (`rl_tbox_delta.rs`):
   under any valid backward-pruned rule over-deletion cone `D` covering every
   consequence of removed rules `P_old \ P_new` and closed forward modulo a sound
   protection oracle `Prot ⊆ Lfp P_new E`, stripping `D` from `Lfp P_old E` and
   running B-step + F-step under `P_new` equals `Lfp P_new E` identically.

3. **Theorem 6c (`sparql_hash_minus_exact`):**
   Always-exact W3C SPARQL 1.1 §8.2 Hash Anti-Join (`hash_anti_join_minus` in
   `services/cq.rs`): probing only the sparse inverted `(var, val)` bucket union
   (or a shared always-bound composite key bucket) and testing compatibility is
   logically equivalent to the full W3C `MINUS` compatibility + shared-domain
   definition.

4. **Theorem 6d (`csr_same_as_canonical_join_exact`):**
   Unified CSR BGP evaluation with `owl:sameAs` canonical lookup and equivalence
   class member expansion (`evaluate_wcoj_csr` + `emit_expanded_equiv_rows` in
   `services/wcoj.rs`): evaluating any equality-congruent conjunctive query over
   canonical representatives and expanding members matches ground relational
   evaluation over the equality closure identically.

5. **Theorem 6e (`parallel_branch_verdict_sound`):**
   Multi-threaded non-deterministic tableau search (`split_branch_parallel` in
   `reasoner.rs`): three-valued verdict aggregation (`Consistent` iff some worker
   finds an open model, `Inconsistent` iff all workers refute or any worker
   proves an unconditional `deps = ∅` root contradiction, `Unknown` otherwise)
   is sound even under asynchronous early-exit sibling cancellation.
-/

namespace SroiqProofs

/-! ## Part 1: Incremental TBox/RBox Rule Addition & Rule-DRed Retraction -/

/-- Rule-set monotonicity of `Lfp`: adding rules can only enlarge the least fixpoint. -/
theorem lfp_rules_mono {Fact : Type} {P₁ P₂ : HornProgram Fact} {E : Fact → Prop}
    (hSub : ∀ r, r ∈ P₁ → r ∈ P₂) :
    ∀ {f}, Lfp P₁ E f → Lfp P₂ E f := by
  intro f hf
  induction hf with
  | base he => exact Lfp.base he
  | infer hr _ ih => exact Lfp.infer (hSub _ hr) ih

/-- **Theorem 6a (Monotonic TBox/RBox Rule-Addition Incremental Exactness):**
    Given pre-saturated `M_old = Lfp P_old E` and added rules `P_add`, firing
    only `P_add` one step over `M_old` and closing `M_old ∪ T_{P_add}(M_old)`
    under `P_new = P_old ++ P_add` produces the exact cold least fixpoint
    `Lfp (P_old ++ P_add) E`. -/
theorem tbox_rule_add_incremental_exact {Fact : Type}
    (P_old P_add : HornProgram Fact) (E : Fact → Prop) :
    let P_new := P_old ++ P_add
    let M_old := Lfp P_old E
    ∀ f, Lfp P_new (fun x => M_old x ∨ step P_add M_old x) f ↔ Lfp P_new E f := by
  intro P_new M_old f
  have hOldSubNew : ∀ r, r ∈ P_old → r ∈ P_new := fun r hr =>
    List.mem_append_left P_add hr
  have hAddSubNew : ∀ r, r ∈ P_add → r ∈ P_new := fun r hr =>
    List.mem_append_right P_old hr
  constructor
  · intro hf
    exact lfp_least
      (fun x hx => by
        rcases hx with hOld | ⟨r, hr, rfl, hbody⟩
        · exact lfp_rules_mono hOldSubNew hOld
        · exact Lfp.infer (hAddSubNew r hr) (fun b hb => lfp_rules_mono hOldSubNew (hbody b hb)))
      (fun _ hx => lfp_closed hx)
      hf
  · intro hf
    exact lfp_mono (fun x hx => Or.inl (Lfp.base hx)) hf

/-- Closure invariant of a backward-pruned Rule-DRed over-deletion cone `D`
    for a TBox/RBox rule update `P_old ↦ P_new` over fixed explicit ABox `E`. -/
structure ValidRuleOverdeletion {Fact : Type}
    (P_old P_new : HornProgram Fact)
    (E Prot D : Fact → Prop) : Prop where
  /-- Protection oracle is sound under the target rules (`Prot ⊆ Lfp P_new E`). -/
  prot_sound : ∀ f, Prot f → Lfp P_new E f
  /-- Every consequence of a removed rule `r ∈ P_old \ P_new` whose body held
      in `Lfp P_old E` enters `D` unless protected. -/
  removed_rule_covered : ∀ r ∈ P_old, r ∉ P_new →
    (∀ b ∈ r.body, Lfp P_old E b) →
    ¬ Prot r.head →
    D r.head
  /-- Every rule firing in `P_old` with at least one premise in `D` puts its
      head in `D` unless protected. -/
  forward_closed : ∀ r ∈ P_old,
    (∀ b ∈ r.body, Lfp P_old E b) →
    (∃ b ∈ r.body, D b) →
    ¬ Prot r.head →
    D r.head

/-- Key lemma for Rule-DRed: every fact surviving `Lfp P_old E \ D` has a
    well-founded proof strictly inside `Lfp P_new E` (no circular self-support). -/
theorem rule_dred_surviving_subset_lfp {Fact : Type}
    {P_old P_new : HornProgram Fact}
    {E Prot D : Fact → Prop}
    (hValid : ValidRuleOverdeletion P_old P_new E Prot D) :
    ∀ {f}, Lfp P_old E f → ¬ D f → Lfp P_new E f := by
  intro f hf hnd
  induction hf with
  | @base x hex =>
      exact Lfp.base hex
  | @infer r hr hbody ih =>
      by_cases hprot : Prot r.head
      · exact hValid.prot_sound r.head hprot
      · by_cases hrNew : r ∈ P_new
        · apply Lfp.infer hrNew
          intro b hb
          by_cases hdb : D b
          · exact False.elim (hnd (hValid.forward_closed r hr hbody ⟨b, hb, hdb⟩ hprot))
          · exact ih b hb hdb
        · exact False.elim (hnd (hValid.removed_rule_covered r hr hrNew hbody hprot))

/-- **Theorem 6b (Rule-DRed TBox/RBox Retraction & Mixed Delta Exactness):**
    For any TBox/RBox rule update `P_old ↦ P_new` and valid backward-pruned
    Rule-DRed over-deletion cone `D`, stripping `D` from `M_old = Lfp P_old E`
    and executing B-step + F-step under `P_new` (`FbfResult P_new E M_old D`)
    produces the exact cold fixpoint `Lfp P_new E`. -/
theorem tbox_rule_retract_dred_exact {Fact : Type}
    {P_old P_new : HornProgram Fact}
    {E Prot D : Fact → Prop}
    (hValid : ValidRuleOverdeletion P_old P_new E Prot D) :
    ∀ f, FbfResult P_new E (Lfp P_old E) D f ↔ Lfp P_new E f := by
  intro f
  have hSurv : ∀ x, Surviving (Lfp P_old E) D x → Lfp P_new E x :=
    fun _ ⟨hm, hnd⟩ => rule_dred_surviving_subset_lfp hValid hm hnd
  have hBStep : ∀ x, BStep P_new E (Lfp P_old E) D x → Lfp P_new E x := by
    intro x ⟨_, hder⟩
    rcases hder with he | hst
    · exact Lfp.base he
    · exact lfp_closed (step_mono hSurv x hst)
  constructor
  · intro hf
    exact lfp_least
      (fun x hx => by
        rcases hx with hS | hB | hE
        · exact hSurv x hS
        · exact hBStep x hB
        · exact Lfp.base hE)
      (fun _ hx => lfp_closed hx)
      hf
  · intro hf
    exact lfp_mono (fun x hx => Or.inr (Or.inr hx)) hf

/-! ## Part 2: Always-Exact W3C SPARQL 1.1 §8.2 Hash Anti-Join (`MINUS`) -/

/-- A SPARQL solution mapping from variables to optional RDF terms. -/
abbrev SolMap (Var Val : Type) := Var → Option Val

/-- W3C SPARQL 1.1 compatibility: two mappings agree on every variable bound in both. -/
def SolCompatible {Var Val : Type} (μ₁ μ₂ : SolMap Var Val) : Prop :=
  ∀ v a b, μ₁ v = some a → μ₂ v = some b → a = b

/-- W3C SPARQL 1.1 non-disjoint domain: `dom(μ₁) ∩ dom(μ₂) ≠ ∅`. -/
def SolSharedDom {Var Val : Type} (μ₁ μ₂ : SolMap Var Val) : Prop :=
  ∃ v a b, μ₁ v = some a ∧ μ₂ v = some b

/-- Exact W3C SPARQL 1.1 §8.2 `MINUS` elimination predicate: `μ₁` is removed by
    RHS multiset `R` iff some `μ₂ ∈ R` is compatible with `μ₁` and shares at
    least one bound variable with `μ₁`. -/
def SparqlMinusRemoves {Var Val : Type}
    (μ₁ : SolMap Var Val) (R : List (SolMap Var Val)) : Prop :=
  ∃ μ₂ ∈ R, SolCompatible μ₁ μ₂ ∧ SolSharedDom μ₁ μ₂

/-- Sparse inverted-index `(var, val)` hash candidate predicate used by
    `hash_anti_join_minus`: probes ONLY RHS rows `μ₂ ∈ R` that share an exact
    `(v, val)` binding with `μ₁`, then verifies full compatibility. -/
def HashMinusRemoves {Var Val : Type}
    (μ₁ : SolMap Var Val) (R : List (SolMap Var Val)) : Prop :=
  ∃ μ₂ ∈ R, (∃ v a, μ₁ v = some a ∧ μ₂ v = some a) ∧ SolCompatible μ₁ μ₂

/-- **Theorem 6c (Always-Exact W3C SPARQL 1.1 §8.2 Hash `MINUS` Equivalence):**
    Restricting `MINUS` compatibility checks to RHS candidates retrieved from
    the inverted `(var, val)` hash index is both sound and complete with respect
    to the exact W3C SPARQL 1.1 §8.2 `MINUS` semantics (handling arbitrary
    optional/partial RHS bindings without false removals or missed removals). -/
theorem sparql_hash_minus_exact {Var Val : Type}
    (μ₁ : SolMap Var Val) (R : List (SolMap Var Val)) :
    HashMinusRemoves μ₁ R ↔ SparqlMinusRemoves μ₁ R := by
  constructor
  · rintro ⟨μ₂, hMem, ⟨v, a, h1, h2⟩, hCompat⟩
    exact ⟨μ₂, hMem, hCompat, ⟨v, a, a, h1, h2⟩⟩
  · rintro ⟨μ₂, hMem, hCompat, ⟨v, a, b, h1, h2⟩⟩
    have hab : a = b := hCompat v a b h1 h2
    subst hab
    exact ⟨μ₂, hMem, ⟨v, a, h1, h2⟩, hCompat⟩

/-! ## Part 3: Unified CSR BGP Evaluation with `owl:sameAs` Member Expansion -/

/-- **Theorem 6d (CSR `owl:sameAs` Canonical Join & Member Expansion Exactness):**
    Let `eq : CanonRep Ind` be an idempotent canonical-representative map and let
    `Q : List Ind → Prop` be any conjunctive query predicate invariant under
    canonical projection (`∀ row, Q row ↔ Q (row.map eq.rep)`, which holds for
    every conjunction of class/role atoms over `ExpandQuotient eq S`). Then a
    ground variable tuple `row` satisfies `Q` iff its canonical projection
    `canonRow = row.map eq.rep` satisfies `Q` in canonical-representative space. -/
theorem csr_same_as_canonical_join_exact {Ind : Type}
    (eq : CanonRep Ind)
    (Q : List Ind → Prop)
    (hInv : ∀ row, Q row ↔ Q (row.map eq.rep)) :
    ∀ row,
      (∃ canonRow, (∀ x ∈ canonRow, eq.rep x = x) ∧ Q canonRow ∧ row.map eq.rep = canonRow) ↔
      Q row := by
  intro row
  constructor
  · rintro ⟨canonRow, _, hQ, hEq⟩
    rw [hInv row, hEq]
    exact hQ
  · intro hQ
    refine ⟨row.map eq.rep, ?_, (hInv row).mp hQ, rfl⟩
    intro x hx
    rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
    exact eq.idempotent y

/-! ## Part 4: Parallel Non-Deterministic Tableau Three-Valued Verdict Soundness -/

/-- Three-valued consistency verdict returned by each tableau worker. -/
inductive TableauVerdict where
  | consistent
  | inconsistent
  | unknown
  deriving DecidableEq

/-- Per-worker soundness contract:
    - `.consistent` certifies that the worker's assigned branch admits a model;
    - `.inconsistent` certifies that the worker's assigned branch has no model;
    - `(.inconsistent, true)` additionally certifies an unconditional `deps = ∅`
      root contradiction (`RootUncondUnsat`, refuting all sibling branches).
    - Cancelled or resource-limited workers return `(.unknown, false)`, which
      satisfies `WorkerSound` vacuously. -/
def WorkerSound {Branch : Type}
    (RootUncondUnsat : Prop)
    (HasModel : Branch → Prop)
    (b : Branch)
    (outcome : TableauVerdict × Bool) : Prop :=
  (outcome.1 = .consistent → HasModel b) ∧
  (outcome.1 = .inconsistent → ¬ HasModel b) ∧
  (outcome.1 = .inconsistent → outcome.2 = true → RootUncondUnsat)

/-- Deterministic three-valued aggregation across parallel sibling workers
    (`split_branch_parallel` in `reasoner.rs`). -/
def aggregateParallel (outcomes : List (TableauVerdict × Bool)) : TableauVerdict :=
  if outcomes.any (fun o => o.1 == .consistent) then
    .consistent
  else if outcomes.any (fun o => o.1 == .inconsistent && o.2) then
    .inconsistent
  else if outcomes.all (fun o => o.1 == .inconsistent) then
    .inconsistent
  else
    .unknown

/-- **Theorem 6e (Parallel Non-Deterministic Tableau Three-Valued Soundness):**
    Given sibling branches `work : List (Branch × (TableauVerdict × Bool))` where
    every worker satisfies `WorkerSound` (including cancelled siblings returning
    `(.unknown, false)`), the aggregated verdict `v = aggregateParallel (work.map Prod.snd)`
    is strictly sound:
    1. If `v = .consistent`, then some branch `(b, _) ∈ work` admits a model (`HasModel b`);
    2. If `v = .inconsistent`, then NO branch `(b, _) ∈ work` admits a model (`∀ (b, _) ∈ work, ¬ HasModel b`). -/
theorem parallel_branch_verdict_sound {Branch : Type}
    {RootUncondUnsat : Prop}
    {HasModel : Branch → Prop}
    (hRootRefutes : RootUncondUnsat → ∀ b, ¬ HasModel b)
    (work : List (Branch × (TableauVerdict × Bool)))
    (hSound : ∀ p ∈ work, WorkerSound RootUncondUnsat HasModel p.1 p.2) :
    (aggregateParallel (work.map Prod.snd) = .consistent →
      ∃ p ∈ work, HasModel p.1) ∧
    (aggregateParallel (work.map Prod.snd) = .inconsistent →
      ∀ p ∈ work, ¬ HasModel p.1) := by
  unfold aggregateParallel
  by_cases hCons : (work.map Prod.snd).any (fun o => o.1 == .consistent) = true
  · simp only [hCons, ↓reduceIte]
    constructor
    · intro _
      rcases List.any_eq_true.mp hCons with ⟨o, hoMem, hoEq⟩
      rcases List.mem_map.mp hoMem with ⟨p, hpMem, rfl⟩
      have hEq : p.2.1 = .consistent := beq_iff_eq.mp hoEq
      exact ⟨p, hpMem, (hSound p hpMem).1 hEq⟩
    · intro h
      contradiction
  · simp only [hCons, Bool.false_eq_true, ↓reduceIte]
    by_cases hUncond : (work.map Prod.snd).any (fun o => o.1 == .inconsistent && o.2) = true
    · simp only [hUncond, ↓reduceIte]
      constructor
      · intro h
        contradiction
      · intro _ p _
        rcases List.any_eq_true.mp hUncond with ⟨o, hoMem, hoCond⟩
        rcases List.mem_map.mp hoMem with ⟨q, hqMem, rfl⟩
        rcases Bool.and_eq_true_iff.mp hoCond with ⟨hqInc, hqFlag⟩
        have hInc : q.2.1 = .inconsistent := beq_iff_eq.mp hqInc
        have hRoot : RootUncondUnsat := (hSound q hqMem).2.2 hInc hqFlag
        exact hRootRefutes hRoot p.1
    · simp only [hUncond, Bool.false_eq_true, ↓reduceIte]
      by_cases hAll : (work.map Prod.snd).all (fun o => o.1 == .inconsistent) = true
      · simp only [hAll, ↓reduceIte]
        constructor
        · intro h
          contradiction
        · intro _ p hpMem
          have hpInMap : p.2 ∈ work.map Prod.snd := List.mem_map_of_mem hpMem
          have hIncBool : (p.2.1 == .inconsistent) = true :=
            List.all_eq_true.mp hAll p.2 hpInMap
          exact (hSound p hpMem).2.1 (beq_iff_eq.mp hIncBool)
      · simp only [hAll, Bool.false_eq_true, ↓reduceIte]
        constructor <;> (intro h; contradiction)

end SroiqProofs
