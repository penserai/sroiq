import SroiqProofs.Semantics
import SroiqProofs.FbfSoundness
import SroiqProofs.StratifiedDatalog

/-!
# Theorem 7: Lazy RBox DFA Equivalence, Branch-Free Pre-Disjunction Seed Reuse,
# Equality-Rule-Aware Component-Local `owl:sameAs` Splits, and SPARQL 1.1 Update Exactness

Extends the Lean 4 `v4.36.0` (core `Init`-only, zero Mathlib, zero custom
assumptions) verification suite to cover all Track 5 engine frontiers:

1. **Theorem 7a (`lazy_rbox_dfa_equiv`):**
   Demand-driven lock-free `OnceLock` per-role Brzozowski DFA compilation
   (`sroiq-rbox/src/dfa.rs`): querying any role `r` and word `w` through an
   arbitrary partially populated demand cache backed by a pure DFA builder
   `buildDfa` yields the exact same acceptance result as eager full-RBox
   determinization, independent of access order or concurrency schedule.

2. **Theorem 7b (`det_seed_prefix_sound`):**
   Session-shared branch-free deterministic pre-disjunction ABox seed prefix
   reuse (`AlchReasoner::drain_deterministic_prefix` in `reasoner.rs`): if a
   prefix axiom set `Σ₀` is semantically entailed by `O` (every rule fired at
   depth 0 with `deps = ∅` is sound in all models of `O`), then for any probe
   query `Q`, `O ∪ Q` is satisfiable iff `(O ∪ Σ₀) ∪ Q` is satisfiable.

3. **Theorem 7c (`rule_aware_local_eq_split_exact`):**
   Equality-rule-aware component-local `owl:sameAs` split (`RlProgram` Fast
   Path C2 in `rl.rs`): for any equality-generating Horn program (`Functional`,
   `InverseFunctional`, `≤1 R.C`, `HasKey`) formalized as a monotone rule
   closure over facts and equality atoms, stripping any coupled local
   over-deletion cone `D` (containing all facts/equalities anchored on
   affected equivalence classes and all equality-rule premises broken by `Δ`)
   and running local B-step + F-step with equality rules enabled reproduces
   the exact global post-delta least fixpoint `Lfp P E'`.

4. **Theorem 7d (`sparql_update_delta_exact`):**
   Live SPARQL 1.1 Update (`ReasonerSession::apply_sparql_update` in
   `services/sparql.rs`): translating a `DELETE { T_del } INSERT { T_ins }
   WHERE { P }` operation evaluated against the live closure `Lfp P_ont E`
   into the net ABox delta `E' = (E \ Del) ∪ Ins` and applying incremental FBF
   matches cold re-materialization `Lfp P_ont E'` identically.
-/

namespace SroiqProofs

/-! ## Part 1: Demand-Driven Lock-Free `OnceLock` Per-Role RBox DFA Equivalence -/

/-- Abstract finite-automaton acceptance function for a compiled role DFA. -/
abbrev RoleDfa (Sym : Type) := List Sym → Bool

/-- Eager RBox DFA table: maps every role in the RBox directly to its DFA. -/
def eagerDfaTable {Role Sym : Type} (buildDfa : Role → RoleDfa Sym) :
    Role → RoleDfa Sym :=
  buildDfa

/-- A partially materialized lock-free `OnceLock` cache is *valid* with respect
    to `buildDfa` when every populated slot stores the exact deterministic DFA
    `buildDfa r`. -/
def ValidLazyCache {Role Sym : Type}
    (buildDfa : Role → RoleDfa Sym)
    (cache : Role → Option (RoleDfa Sym)) : Prop :=
  ∀ r dfa, cache r = some dfa → dfa = buildDfa r

/-- Demand-driven `OnceLock::get_or_init` lookup: returns the cached DFA if
    present, or initializes it via `buildDfa r` on first demand. -/
def lazyDfaLookup {Role Sym : Type}
    (buildDfa : Role → RoleDfa Sym)
    (cache : Role → Option (RoleDfa Sym))
    (r : Role) : RoleDfa Sym :=
  match cache r with
  | some dfa => dfa
  | none => buildDfa r

/-- **Theorem 7a (Demand-Driven Lazy RBox DFA Equivalence & Schedule Independence):**
    For any pure per-role DFA constructor `buildDfa` and any valid partially
    populated `OnceLock` cache state `cache`, demand-driven lookup evaluates
    every word `w` identically to eager full-RBox compilation, regardless of
    which roles were previously demanded or in what thread order. -/
theorem lazy_rbox_dfa_equiv {Role Sym : Type}
    (buildDfa : Role → RoleDfa Sym)
    (cache : Role → Option (RoleDfa Sym))
    (hValid : ValidLazyCache buildDfa cache)
    (r : Role) (w : List Sym) :
    lazyDfaLookup buildDfa cache r w = eagerDfaTable buildDfa r w := by
  unfold lazyDfaLookup eagerDfaTable
  cases h : cache r with
  | none => rfl
  | some dfa =>
      have hEq := hValid r dfa h
      rw [hEq]

/-! ## Part 2: Branch-Free Deterministic Pre-Disjunction Seed Prefix Soundness -/

/-- **Theorem 7b (Branch-Free Deterministic Pre-Disjunction Seed Prefix Reuse):**
    Suppose every axiom in a branch-free deterministic prefix `prefixO`
    (`deps = ∅`) is semantically entailed by the base ontology `O`. Then
    augmenting any subsumption/satisfiability probe `Q` with `prefixO`
    preserves exact consistency (and equivalently refutation/inconsistency):
    `Consistent (O ++ Q) ↔ Consistent ((O ++ prefixO) ++ Q)`. -/
theorem det_seed_prefix_sound
    (O prefixO Q : Ontology)
    (hDetSound : ∀ ax ∈ prefixO, Entails O ax) :
    Consistent (O ++ Q) ↔ Consistent ((O ++ prefixO) ++ Q) := by
  constructor
  · rintro ⟨I, hMod⟩
    have ⟨hO, hQ⟩ := models_append.mp hMod
    refine ⟨I, models_append.mpr ⟨models_append.mpr ⟨hO, ?_⟩, hQ⟩⟩
    intro ax hMem
    exact hDetSound ax hMem I hO
  · rintro ⟨I, hMod⟩
    have ⟨hOP, hQ⟩ := models_append.mp hMod
    have ⟨hO, _⟩ := models_append.mp hOP
    exact ⟨I, models_append.mpr ⟨hO, hQ⟩⟩

/-! ## Part 3: Equality-Rule-Aware Component-Local `owl:sameAs` Split Exactness -/

/-- Closure invariant for an equality-rule-aware coupled local D-step +
    affected-rep fixpoint over a combined fact-and-equality Horn program `P`
    (encoding OWL 2 RL class/role rules plus congruence, `Functional`,
    `InverseFunctional`, `≤1 R.C`, and `HasKey` equality-generating rules).
    `D` contains all retracted explicit facts/equalities, all facts/equalities
    anchored on affected equivalence classes, and every consequence of `P`
    whose derivation uses any premise in `D` unless certified by a sound
    post-delta protection oracle `Prot ⊆ Lfp P E'`. -/
structure ValidCoupledEqOverdeletion {Atom : Type}
    (P : HornProgram Atom)
    (E E' Prot D : Atom → Prop) : Prop where
  prot_sound : ∀ f, Prot f → Lfp P E' f
  removed_covered : ∀ f, E f → ¬ E' f → ¬ Prot f → D f
  forward_closed : ∀ r ∈ P,
    (∀ b ∈ r.body, Lfp P E b) →
    (∃ b ∈ r.body, D b) →
    ¬ Prot r.head →
    D r.head

/-- Every fact or equality atom surviving `Lfp P E \ D` after a coupled
    equality-rule-aware local D-step has a well-founded proof strictly inside
    `Lfp P E'`. -/
theorem coupled_eq_surviving_subset_lfp {Atom : Type}
    {P : HornProgram Atom} {E E' Prot D : Atom → Prop}
    (hValid : ValidCoupledEqOverdeletion P E E' Prot D) :
    ∀ {f}, Lfp P E f → ¬ D f → Lfp P E' f := by
  intro f hf hnd
  induction hf with
  | @base x he =>
      by_cases he' : E' x
      · exact Lfp.base he'
      · by_cases hprot : Prot x
        · exact hValid.prot_sound x hprot
        · exact absurd (hValid.removed_covered x he he' hprot) hnd
  | @infer r hr hbody ih =>
      by_cases hprot : Prot r.head
      · exact hValid.prot_sound r.head hprot
      · apply Lfp.infer hr
        intro b hb
        by_cases hdb : D b
        · exact absurd (hValid.forward_closed r hr hbody ⟨b, hb, hdb⟩ hprot) hnd
        · exact ih b hb hdb

/-- **Theorem 7c (Equality-Rule-Aware Component-Local `owl:sameAs` Split Exactness):**
    Given a coupled equality-rule-aware local over-deletion cone `D` covering
    all affected equivalence classes and broken equality-rule premises (including
    `Functional`, `InverseFunctional`, `≤1 R.C`, and `HasKey` dependencies),
    stripping `D` from `Lfp P E`, restoring 1-step B-step consequences `B` of
    surviving facts `S = Lfp P E \ D`, re-seeding surviving explicit facts of
    affected members plus additions `E'`, and running F-step with equality rules
    enabled produces the exact global least fixpoint `Lfp P E'`. -/
theorem rule_aware_local_eq_split_exact {Atom : Type}
    (P : HornProgram Atom)
    (E E' Prot D : Atom → Prop)
    (hValid : ValidCoupledEqOverdeletion P E E' Prot D) :
    let S := fun f => Lfp P E f ∧ ¬ D f
    let B := fun f => D f ∧ step P S f
    let Seed := fun f => S f ∨ B f ∨ E' f
    ∀ f, Lfp P Seed f ↔ Lfp P E' f := by
  intro S B Seed f
  have hS : ∀ x, S x → Lfp P E' x := fun x ⟨hx, hnd⟩ =>
    coupled_eq_surviving_subset_lfp hValid hx hnd
  have hB : ∀ x, B x → Lfp P E' x := by
    rintro x ⟨_, r, hr, rfl, hbody⟩
    exact Lfp.infer hr (fun b hb => hS b (hbody b hb))
  constructor
  · intro hf
    exact lfp_least
      (fun x hx => by
        rcases hx with hs | hb | he'
        · exact hS x hs
        · exact hB x hb
        · exact Lfp.base he')
      (fun _ hx => lfp_closed hx)
      hf
  · intro hf
    exact lfp_mono (fun x hx => Or.inr (Or.inr hx)) hf

/-! ## Part 4: Live SPARQL 1.1 Update Incremental Delta Exactness -/

/-- Net explicit ABox resulting from applying a SPARQL 1.1 `DELETE { Del }
    INSERT { Ins } WHERE { ... }` operation to explicit ABox `E`
    (W3C SPARQL 1.1 Update §3.1.3: deletions precede insertions). -/
def sparqlUpdateExplicit {Fact : Type}
    (E Del Ins : Fact → Prop) : Fact → Prop :=
  fun f => (E f ∧ ¬ Del f) ∨ Ins f

/-- **Theorem 7d (SPARQL 1.1 Update Incremental Delta Exactness):**
    Applying a SPARQL 1.1 `DELETE/INSERT WHERE` update (yielding instantiated
    retraction set `Del` and insertion set `Ins` over the live entailed graph
    `Lfp P E`) via backward-pruned FBF/DRed on the net ABox delta
    `E' = (E \ Del) ∪ Ins` produces the exact same post-update entailment
    closure as cold re-materialization `Lfp P E'`. -/
theorem sparql_update_delta_exact {Fact : Type}
    (P : HornProgram Fact)
    (E Del Ins Prot D : Fact → Prop)
    (hValid : ValidCoupledEqOverdeletion P E (sparqlUpdateExplicit E Del Ins) Prot D) :
    let E' := sparqlUpdateExplicit E Del Ins
    let S := fun f => Lfp P E f ∧ ¬ D f
    let B := fun f => D f ∧ step P S f
    let Seed := fun f => S f ∨ B f ∨ E' f
    ∀ f, Lfp P Seed f ↔ Lfp P E' f :=
  rule_aware_local_eq_split_exact P E (sparqlUpdateExplicit E Del Ins) Prot D hValid

end SroiqProofs
