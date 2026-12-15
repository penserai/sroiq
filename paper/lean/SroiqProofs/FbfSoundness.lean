/-!
# Theorem 3: Backward-Pruned FBF/DRed Exactness, Rollback Atomicity, & Clash Delta Soundness

Formalizes Tier 0 incremental ABox maintenance (`crates/sroiq-tableau/src/rl.rs`,
`RlProgram::apply_delta_with_cancel`), proving three core theorems in pure core
`Init` Lean 4 (zero Mathlib, zero gaps, zero custom assumptions):

1. **Theorem 3a (Backward-Pruned FBF/DRed Exactness):**
   For any positive Horn/Datalog rule program `P`, pre-delta explicit facts `E`
   with materialized least fixpoint `M = Lfp P E`, and post-delta explicit facts
   `E'`, any backward-pruning oracle `Prot ⊆ E' ∪ T_P(E')` (including bounded
   `MAX_PROBE`-capped explicit-leaf checks) satisfies `Prot ⊆ Lfp P E'`.
   Any backward-pruned over-deletion cone `D` closed forward modulo `Prot`
   guarantees `M \ D ⊆ Lfp P E'` (eliminating all circular self-support on
   symmetric, inverse, and transitive rules while preventing hub-fact
   over-deletion cascades), and the resulting B-step + F-step fixpoint equals
   `Lfp P E'` identically (`fbf_exact`).

2. **Theorem 3b (`O(|touched|)` Cancellation Rollback Atomicity):**
   Stripping `D ⊆ M`, applying arbitrary novel F-step insertions `I` disjoint
   from `M \ D`, and replaying the reverse journal `(M₂ \ I) ∪ D` recovers
   the exact pre-delta store `M` (`fbf_rollback_exact`). Likewise, restoring
   saved `(key, old)` pairs recovers the exact pre-delta explicit-multiplicity
   table (`rollbackCounts_exact`).

3. **Theorem 3c (`O(|net_added|)` Incremental Clash Soundness):**
   When the pre-delta store `M` is clash-free (`¬ HasClash C M`), the post-delta
   store `M'` violates a positive clash constraint in `C` if and only if some
   constraint in `C` holds in `M'` and involves at least one newly added fact
   in `M' \ M` (`fbf_clash_delta_exact`).
-/

namespace SroiqProofs

/-! ## Positive Ground Horn Programs & Least Fixpoints -/

/-- A positive ground Horn / Datalog rule `b₁ ∧ … ∧ bₖ → head`. -/
structure HornRule (Fact : Type) where
  body : List Fact
  head : Fact

/-- A finite positive ground Horn program (grounding of OWL 2 RL rules). -/
abbrev HornProgram (Fact : Type) := List (HornRule Fact)

/-- Single-step immediate consequence operator `T_P(S)`. -/
def step {Fact : Type} (P : HornProgram Fact) (S : Fact → Prop) (f : Fact) : Prop :=
  ∃ r ∈ P, r.head = f ∧ ∀ b ∈ r.body, S b

theorem step_mono {Fact : Type} {P : HornProgram Fact} {S₁ S₂ : Fact → Prop}
    (hSub : ∀ x, S₁ x → S₂ x) :
    ∀ x, step P S₁ x → step P S₂ x := by
  intro x ⟨r, hr, hhead, hbody⟩
  exact ⟨r, hr, hhead, fun b hb => hSub b (hbody b hb)⟩

/-- Least fixpoint `Lfp P E`: smallest set containing `E` and closed under `T_P`. -/
inductive Lfp {Fact : Type} (P : HornProgram Fact) (E : Fact → Prop) : Fact → Prop
  | base {f : Fact} : E f → Lfp P E f
  | infer {r : HornRule Fact} : r ∈ P → (∀ b ∈ r.body, Lfp P E b) → Lfp P E r.head

theorem lfp_closed {Fact : Type} {P : HornProgram Fact} {E : Fact → Prop} {f : Fact}
    (h : step P (Lfp P E) f) : Lfp P E f := by
  rcases h with ⟨r, hr, rfl, hbody⟩
  exact Lfp.infer hr hbody

theorem lfp_mono {Fact : Type} {P : HornProgram Fact} {E₁ E₂ : Fact → Prop}
    (hSub : ∀ x, E₁ x → E₂ x) :
    ∀ {f}, Lfp P E₁ f → Lfp P E₂ f := by
  intro f hf
  induction hf with
  | base he => exact Lfp.base (hSub _ he)
  | infer hr _ ih => exact Lfp.infer hr ih

theorem lfp_least {Fact : Type} {P : HornProgram Fact} {E S : Fact → Prop}
    (hBase : ∀ x, E x → S x)
    (hStep : ∀ x, step P S x → S x) :
    ∀ {f}, Lfp P E f → S f := by
  intro f hf
  induction hf with
  | base he => exact hBase _ he
  | infer hr _ ih => exact hStep _ ⟨_, hr, rfl, ih⟩

theorem lfp_idempotent {Fact : Type} {P : HornProgram Fact} {E : Fact → Prop} :
    ∀ f, Lfp P (Lfp P E) f ↔ Lfp P E f := by
  intro f
  constructor
  · exact lfp_least (fun _ hx => hx) (fun _ hx => lfp_closed hx)
  · exact Lfp.base

/-! ## Part 1: Backward Explicit-Proof Pruning & Exactness (Theorem 3a) -/

/-- Exact backward-pruning protection oracle `E' ∪ T_P(E')`: a fact is either
    explicitly asserted in post-delta `E'` or derivable in 1 step strictly from
    explicit leaves in `E'`. -/
def ProtectedExplicit {Fact : Type} (P : HornProgram Fact) (E' : Fact → Prop) (f : Fact) : Prop :=
  E' f ∨ step P E' f

/-- Every fact in `E' ∪ T_P(E')` unconditionally belongs to `Lfp P E'`. -/
theorem protected_subset_lfp {Fact : Type} {P : HornProgram Fact} {E' : Fact → Prop} :
    ∀ f, ProtectedExplicit P E' f → Lfp P E' f := by
  intro f h
  rcases h with he | ⟨r, hr, rfl, hbody⟩
  · exact Lfp.base he
  · exact Lfp.infer hr (fun b hb => Lfp.base (hbody b hb))

/-- Bounded-probe corollary (`MAX_PROBE = 16` in `rl.rs`): any sound subset
    `Prot ⊆ ProtectedExplicit P E'` satisfies `Prot ⊆ Lfp P E'`. -/
theorem bounded_protected_subset_lfp {Fact : Type} {P : HornProgram Fact}
    {E' Prot : Fact → Prop}
    (hSub : ∀ f, Prot f → ProtectedExplicit P E' f) :
    ∀ f, Prot f → Lfp P E' f :=
  fun f hp => protected_subset_lfp f (hSub f hp)

/-- Closure invariant of a backward-pruned over-deletion cone `D` computed
    against pre-delta `M = Lfp P E`, post-delta explicit `E'`, and any sound
    pruning predicate `Prot ⊆ Lfp P E'`. -/
structure ValidOverdeletion {Fact : Type} (P : HornProgram Fact)
    (E E' Prot D : Fact → Prop) : Prop where
  /-- Protection oracle is sound (`Prot ⊆ Lfp P E'`). -/
  prot_sound : ∀ f, Prot f → Lfp P E' f
  /-- Every deleted explicit fact that is not protected enters `D`. -/
  seed_covered : ∀ f, E f → ¬ E' f → ¬ Prot f → D f
  /-- Every rule firing in `Lfp P E` with at least one premise in `D` puts its
      head in `D` unless the head is protected. -/
  forward_closed : ∀ r ∈ P,
    (∀ b ∈ r.body, Lfp P E b) →
    (∃ b ∈ r.body, D b) →
    ¬ Prot r.head →
    D r.head

/-- **Key Lemma (No Circular Self-Support under Backward Pruning):**
    Every fact surviving the backward-pruned D-step (`f ∈ Lfp P E \ D`) has a
    well-founded proof strictly inside `Lfp P E'`. -/
theorem surviving_subset_lfp {Fact : Type} {P : HornProgram Fact}
    {E E' Prot D : Fact → Prop}
    (hValid : ValidOverdeletion P E E' Prot D) :
    ∀ {f}, Lfp P E f → ¬ D f → Lfp P E' f := by
  intro f hf hnd
  induction hf with
  | @base x hex =>
      by_cases hex' : E' x
      · exact Lfp.base hex'
      · by_cases hprot : Prot x
        · exact hValid.prot_sound x hprot
        · exact False.elim (hnd (hValid.seed_covered x hex hex' hprot))
  | @infer r hr hbody ih =>
      by_cases hprot : Prot r.head
      · exact hValid.prot_sound r.head hprot
      · apply Lfp.infer hr
        intro b hb
        by_cases hdb : D b
        · exact False.elim (hnd (hValid.forward_closed r hr hbody ⟨b, hb, hdb⟩ hprot))
        · exact ih b hb hdb

/-- Surviving store after stripping over-deletion `D`: `S = M \ D`. -/
def Surviving {Fact : Type} (M D : Fact → Prop) (f : Fact) : Prop :=
  M f ∧ ¬ D f

/-- B-step (1-step backward re-derivation over surviving `M \ D` and `E'`). -/
def BStep {Fact : Type} (P : HornProgram Fact) (E' M D : Fact → Prop) (f : Fact) : Prop :=
  D f ∧ (E' f ∨ step P (Surviving M D) f)

/-- Complete FBF seed fed into semi-naive forward saturation (F-step):
    surviving facts `M \ D`, B-step re-derived facts, and post-delta explicit `E'`. -/
def FbfSeed {Fact : Type} (P : HornProgram Fact) (E' M D : Fact → Prop) (f : Fact) : Prop :=
  Surviving M D f ∨ BStep P E' M D f ∨ E' f

/-- Final materialized store produced by backward-pruned FBF/DRed. -/
def FbfResult {Fact : Type} (P : HornProgram Fact) (E' M D : Fact → Prop) : Fact → Prop :=
  Lfp P (FbfSeed P E' M D)

/-- Every fact restored during the B-step belongs to `Lfp P E'`. -/
theorem bstep_subset_lfp {Fact : Type} {P : HornProgram Fact}
    {E E' Prot D : Fact → Prop}
    (hValid : ValidOverdeletion P E E' Prot D) :
    ∀ f, BStep P E' (Lfp P E) D f → Lfp P E' f := by
  intro f ⟨_, h⟩
  rcases h with he' | hstep
  · exact Lfp.base he'
  · exact lfp_closed (step_mono (fun x hx => surviving_subset_lfp hValid hx.1 hx.2) f hstep)

/-- **Theorem 3a (Backward-Pruned FBF/DRed Exactness):**
    For any valid backward-pruned over-deletion cone `D`, the FBF output
    `FbfResult P E' (Lfp P E) D` is logically identical to fresh from-scratch
    saturation `Lfp P E'`. -/
theorem fbf_exact {Fact : Type} {P : HornProgram Fact}
    {E E' Prot D : Fact → Prop}
    (hValid : ValidOverdeletion P E E' Prot D) :
    ∀ f, FbfResult P E' (Lfp P E) D f ↔ Lfp P E' f := by
  intro f
  constructor
  · apply lfp_least
    · intro x hx
      rcases hx with hsurv | hbstep | he'
      · exact surviving_subset_lfp hValid hsurv.1 hsurv.2
      · exact bstep_subset_lfp hValid x hbstep
      · exact Lfp.base he'
    · intro x hx
      exact lfp_closed hx
  · exact lfp_mono (fun x hx => Or.inr (Or.inr hx))

/-! ## Part 2: Atomic `O(|touched|)` Rollback on Cancellation (Theorem 3b) -/

/-- Journaled live-store state after stripping `D` and inserting novel facts `I`. -/
def liveAfterPartialF {Fact : Type} (M D I : Fact → Prop) (f : Fact) : Prop :=
  (M f ∧ ¬ D f) ∨ I f

/-- Reverse-journal rollback (`RlProgram::rollback_delta` in `rl.rs`):
    remove `I`, then re-insert `D`. -/
def rollbackLive {Fact : Type} (M₂ I D : Fact → Prop) (f : Fact) : Prop :=
  (M₂ f ∧ ¬ I f) ∨ D f

/-- **Theorem 3b (Live-Store Rollback Atomicity):**
    Whenever `D ⊆ M` and `I` contains only novel facts disjoint from `M \ D`,
    replaying `rollbackLive` restores the exact pre-delta store `M`. -/
theorem fbf_rollback_exact {Fact : Type} {M D I : Fact → Prop}
    (hDSub : ∀ f, D f → M f)
    (hIDisj : ∀ f, I f → ¬ (M f ∧ ¬ D f)) :
    ∀ f, rollbackLive (liveAfterPartialF M D I) I D f ↔ M f := by
  intro f
  unfold rollbackLive liveAfterPartialF
  constructor
  · rintro (⟨hsurv | hi, hni⟩ | hd)
    · exact hsurv.1
    · exact False.elim (hni hi)
    · exact hDSub f hd
  · intro hm
    by_cases hd : D f
    · exact Or.inr hd
    · exact Or.inl ⟨Or.inl ⟨hm, hd⟩, fun hi => hIDisj f hi ⟨hm, hd⟩⟩

/-- Multiplicity-table update entry `(key, oldCount, newCount)`. -/
structure CountPatch (Key : Type) where
  key : Key
  oldVal : Nat
  newVal : Nat

/-- Apply forward multiplicity updates (`key ↦ newVal`) over a list of patches. -/
def applyCountPatches {Key : Type} [DecidableEq Key] :
    List (CountPatch Key) → (Key → Nat) → (Key → Nat)
  | [], m => m
  | p :: ps, m =>
      let m' := fun k => if k = p.key then p.newVal else m k
      applyCountPatches ps m'

/-- Restore saved pre-delta multiplicities (`key ↦ oldVal`) over the same patch list. -/
def rollbackCountPatches {Key : Type} [DecidableEq Key] :
    List (CountPatch Key) → (Key → Nat) → (Key → Nat)
  | [], m => m
  | p :: ps, m =>
      let m' := fun k => if k = p.key then p.oldVal else m k
      rollbackCountPatches ps m'

/-- **Theorem 3b (Explicit-Count Rollback Atomicity):**
    For any duplicate-free patch list whose `oldVal` matches `m p.key`,
    `rollbackCountPatches ps (applyCountPatches ps m)` equals `m` identically. -/
theorem rollbackCounts_exact {Key : Type} [DecidableEq Key] :
    ∀ (ps : List (CountPatch Key)) (m : Key → Nat),
      (∀ p ∈ ps, p.oldVal = m p.key) →
      (∀ p ∈ ps, ∀ q ∈ ps, p.key = q.key → p.oldVal = q.oldVal) →
      ∀ k, rollbackCountPatches ps (applyCountPatches ps m) k = m k := by
  intro ps
  induction ps with
  | nil =>
      intro m _ _ k
      rfl
  | cons p ps ih =>
      intro m hOld hCompat k
      -- First prove a small helper: `applyCountPatches` only modifies keys in `ps`.
      have hApply_other : ∀ (qs : List (CountPatch Key)) (f : Key → Nat) (x : Key),
          (∀ q ∈ qs, q.key ≠ x) → applyCountPatches qs f x = f x := by
        intro qs
        induction qs with
        | nil => intro f x _; rfl
        | cons q qs' ihq =>
            intro f x hne
            simp only [applyCountPatches]
            rw [ihq _ x (fun r hr => hne r (List.mem_cons_of_mem q hr))]
            have hqx : x ≠ q.key := Ne.symm (hne q (List.mem_cons_self ..))
            simp [hqx]
      -- Generalize directly via the invariant that rolling back `p :: ps` overwrites every
      -- key touched by `p :: ps` with its `oldVal = m k` and leaves untouched keys unchanged.
      have hRollback_spec : ∀ (qs : List (CountPatch Key)) (f : Key → Nat) (x : Key),
          (∀ q ∈ qs, q.oldVal = m q.key) →
          ((∃ q ∈ qs, q.key = x) → rollbackCountPatches qs f x = m x) ∧
          ((∀ q ∈ qs, q.key ≠ x) → rollbackCountPatches qs f x = f x) := by
        intro qs
        induction qs with
        | nil =>
            intro f x _
            constructor
            · rintro ⟨_, h, _⟩
              exact nomatch h
            · intro _
              rfl
        | cons q qs' ihq =>
            intro f x hqOld
            have hTailOld : ∀ r ∈ qs', r.oldVal = m r.key :=
              fun r hr => hqOld r (List.mem_cons_of_mem q hr)
            have ⟨hInTail, hNotInTail⟩ := ihq (fun y => if y = q.key then q.oldVal else f y) x hTailOld
            simp only [rollbackCountPatches]
            constructor
            · rintro ⟨r, hr, rfl⟩
              by_cases hTail : ∃ t ∈ qs', t.key = r.key
              · exact hInTail hTail
              · have hNoTail : ∀ t ∈ qs', t.key ≠ r.key :=
                  fun t ht heq => hTail ⟨t, ht, heq⟩
                rw [hNotInTail hNoTail]
                rcases List.mem_cons.mp hr with hEq | hrTail
                · subst hEq
                  simp [hqOld r (List.mem_cons_self ..)]
                · exact False.elim (hNoTail r hrTail rfl)
            · intro hAllNe
              have hNoTail : ∀ t ∈ qs', t.key ≠ x :=
                fun t ht => hAllNe t (List.mem_cons_of_mem q ht)
              rw [hNotInTail hNoTail]
              have hqx : x ≠ q.key := Ne.symm (hAllNe q (List.mem_cons_self ..))
              simp [hqx]
      have ⟨hHit, hMiss⟩ := hRollback_spec (p :: ps) (applyCountPatches (p :: ps) m) k hOld
      by_cases hTouched : ∃ q ∈ p :: ps, q.key = k
      · exact hHit hTouched
      · have hNoTouch : ∀ q ∈ p :: ps, q.key ≠ k :=
          fun q hq heq => hTouched ⟨q, hq, heq⟩
        rw [hMiss hNoTouch, hApply_other (p :: ps) m k hNoTouch]

/-! ## Part 3: Incremental `O(|net_added|)` Clash Soundness (Theorem 3c) -/

/-- A positive clash constraint `p₁ ∧ … ∧ pₖ → ⊥` (covering `cls-nothing`,
    `cax-dw`, `prp-irp`, `prp-asyp`, `prp-pdw`, and `cls-maxc0`). -/
structure ClashRule (Fact : Type) where
  premises : List Fact

/-- Store `M` violates at least one clash constraint in `C`. -/
def HasClash {Fact : Type} (C : List (ClashRule Fact)) (M : Fact → Prop) : Prop :=
  ∃ c ∈ C, ∀ p ∈ c.premises, M p

/-- Incremental delta clash check (`RlProgram::detect_clash_for_added` in `rl.rs`):
    tests only clash constraints triggered by at least one net-added fact `M' \ M`. -/
def HasDeltaClash {Fact : Type} (C : List (ClashRule Fact))
    (M M' : Fact → Prop) : Prop :=
  ∃ c ∈ C, (∀ p ∈ c.premises, M' p) ∧ (∃ p ∈ c.premises, M' p ∧ ¬ M p)

/-- **Theorem 3c (`O(|net_added|)` Incremental Clash Soundness & Completeness):**
    Whenever the pre-delta store `M` is consistent (`¬ HasClash C M`), the
    post-delta store `M'` is inconsistent iff `HasDeltaClash C M M'` holds. -/
theorem fbf_clash_delta_exact {Fact : Type} {C : List (ClashRule Fact)}
    {M M' : Fact → Prop}
    (hConsistent : ¬ HasClash C M) :
    HasClash C M' ↔ HasDeltaClash C M M' := by
  constructor
  · rintro ⟨c, hc, hPrem⟩
    refine ⟨c, hc, hPrem, ?_⟩
    -- Proof by contradiction using classical exclusion: if every premise were
    -- already in `M`, then `M` itself would clash, contradicting `hConsistent`.
    by_cases hNew : ∃ p ∈ c.premises, M' p ∧ ¬ M p
    · exact hNew
    · exfalso
      apply hConsistent
      refine ⟨c, hc, fun p hp => ?_⟩
      by_cases hMp : M p
      · exact hMp
      · exact False.elim (hNew ⟨p, hp, ⟨hPrem p hp, hMp⟩⟩)
  · rintro ⟨c, hc, hPrem, _⟩
    exact ⟨c, hc, hPrem⟩

end SroiqProofs
