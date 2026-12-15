import SroiqProofs.Semantics
import SroiqProofs.CountermodelSoundness

/-!
# Proposition 2: Finite-Population Cancellation and Fibre Divisibility

Formalizes both algebraic cardinality-refutation mechanisms in `sroiq-tableau`:
1. **Proposition 2a (`population/verify.rs` — Finite-Population Cancellation):**
   If a concept `W` is bounded by a finite cardinality (via an injection path
   built from inclusions and total inverse-functional relations into a nominal
   enumeration `{o₁, …, oₙ}`) and admits an injection into one member `S ⊆ W`,
   then every member `E ⊆ W` disjoint from `S` is empty in every model
   (`VerifiedEmpty`), and emptiness propagates backward along requirement edges.
2. **Proposition 2b (`population/fibres/verify.rs` — Fibre Divisibility):**
   If a finite fibre `L` of exact cardinality `m` is partitioned by a functional
   role `q` into predecessor blocks of a class `G` each of exact cardinality
   `n > 0`, then `n ∣ m`. Consequently, `m % n ≠ 0` certifies ontology
   inconsistency over all interpretations.
-/

namespace SroiqProofs

/-! ## Part 1: Finite Pigeonhole and Injection Cancellation (Proposition 2a) -/

/-- Pure `Init` finite Pigeonhole Principle on `Fin (n + 1) → Fin n`. -/
theorem fin_pigeonhole :
    ∀ (n : Nat) (f : Fin (n + 1) → Fin n),
      ∃ i j : Fin (n + 1), i.val < j.val ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, by omega⟩)
  | n + 1, f => by
      by_cases hlast : ∃ i : Fin (n + 1), f ⟨i.val, by omega⟩ = f ⟨n + 1, by omega⟩
      · rcases hlast with ⟨i, hi⟩
        exact ⟨⟨i.val, by omega⟩, ⟨n + 1, by omega⟩, i.isLt, hi⟩
      · have hne_last : ∀ i : Fin (n + 1), f ⟨i.val, by omega⟩ ≠ f ⟨n + 1, by omega⟩ :=
          fun i heq => hlast ⟨i, heq⟩
        -- Punch out `val0 := (f ⟨n+1, _⟩).val` from `Fin (n + 1)` into `Fin n`.
        let val0 := (f ⟨n + 1, by omega⟩).val
        let punch : Fin (n + 1) → Fin n := fun i =>
          let v := (f ⟨i.val, by omega⟩).val
          if hlt : v < val0 then
            ⟨v, by
              have hv0 : val0 ≤ n := Nat.lt_succ_iff.mp (f ⟨n + 1, by omega⟩).isLt
              omega⟩
          else
            ⟨v - 1, by
              have hne : v ≠ val0 := fun heq => hne_last i (Fin.ext heq)
              have hv : v < n + 1 := (f ⟨i.val, by omega⟩).isLt
              omega⟩
        rcases fin_pigeonhole n punch with ⟨i, j, hij, hpunch⟩
        refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, hij, ?_⟩
        apply Fin.ext
        have hval := congrArg Fin.val hpunch
        dsimp only [punch] at hval
        have hnei : (f ⟨i.val, by omega⟩).val ≠ val0 := fun heq => hne_last i (Fin.ext heq)
        have hnej : (f ⟨j.val, by omega⟩).val ≠ val0 := fun heq => hne_last j (Fin.ext heq)
        split at hval <;> split at hval <;> dsimp only at hval <;> omega

private def iterFn {α : Type} (h : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => h (iterFn h k x)

private theorem iterFn_add {α : Type} (h : α → α) (a b : Nat) (x : α) :
    iterFn h (a + b) x = iterFn h a (iterFn h b x) := by
  induction a with
  | zero => simp [iterFn]
  | succ a ih => simp [iterFn, Nat.succ_add, ih]

private theorem iterFn_cancel {α : Type} {h : α → α} (hinj : Function.Injective h) :
    ∀ (k : Nat) {x y : α}, iterFn h k x = iterFn h k y → x = y
  | 0, _, _, heq => heq
  | k + 1, _, _, heq => iterFn_cancel hinj k (hinj heq)

/-- Any injective endomorphism of a type admitting an injection into `Fin n` is surjective. -/
theorem finite_inj_surj {α : Type} {n : Nat}
    (e : α → Fin n) (he : Function.Injective e)
    (h : α → α) (hh : Function.Injective h) :
    Function.Surjective h := by
  intro x
  rcases fin_pigeonhole n (fun k : Fin (n + 1) => e (iterFn h k.val x)) with ⟨i, j, hij, heq⟩
  have hiter : iterFn h i.val x = iterFn h j.val x := he heq
  have hsplit : j.val = i.val + (j.val - i.val) := by omega
  rw [hsplit, iterFn_add] at hiter
  have hfix : x = iterFn h (j.val - i.val) x := iterFn_cancel hh i.val hiter
  have hpos : ∃ d, j.val - i.val = d + 1 := ⟨j.val - i.val - 1, by omega⟩
  rcases hpos with ⟨d, hd⟩
  rw [hd] at hfix
  exact ⟨iterFn h d x, hfix.symm⟩

/-- **Proposition 2a (Finite-Population Cancellation):**
    If `W` embeds injectively into `Fin n`, `S ⊆ W`, `E ⊆ W`, `S ∩ E = ∅`,
    and there is an injection `g : W → S`, then `E` is empty. -/
theorem population_cancellation_empty {Dom : Type}
    {W S E : Dom → Prop}
    (hS : ∀ x, S x → W x)
    (hE : ∀ x, E x → W x)
    (hDisj : ∀ x, S x → E x → False)
    {n : Nat} (e : {x // W x} → Fin n) (he : Function.Injective e)
    (g : {x // W x} → {x // S x}) (hg : Function.Injective g) :
    ∀ x, ¬ E x := by
  intro x hxE
  let h : {y // W y} → {y // W y} := fun y => ⟨(g y).val, hS _ (g y).property⟩
  have hh : Function.Injective h := by
    intro a b hab
    apply hg
    have hv : (g a).val = (g b).val := congrArg (Subtype.val : {y // W y} → Dom) hab
    exact Subtype.ext hv
  rcases finite_inj_surj e he h hh ⟨x, hE x hxE⟩ with ⟨y, hy⟩
  have hxS : S x := by
    have hval : (g y).val = x := congrArg (Subtype.val : {y // W y} → Dom) hy
    exact hval ▸ (g y).property
  exact hDisj x hxS hxE

/-- Inclusion step (`A ⊑ B`) produces an injection `{x // A x} → {x // B x}`. -/
theorem injection_of_inclusion {Dom : Type} {A B : Dom → Prop}
    (hsub : ∀ x, A x → B x) :
    ∃ f : {x // A x} → {x // B x}, Function.Injective f :=
  ⟨fun x => ⟨x.val, hsub x.val x.property⟩, by
    intro a b h
    have hv : a.val = b.val := congrArg (Subtype.val : {x // B x} → Dom) h
    exact Subtype.ext hv⟩

/-- Total inverse-functional relation step (`A ⊑ ∃r.B` with `InvFunc(r)`) produces
    an injection `{x // A x} → {x // B x}` (using `Classical.choose` to pick a witness). -/
theorem injection_of_inv_functional {Dom : Type} {A B : Dom → Prop} {R : Dom → Dom → Prop}
    (htotal : ∀ x, A x → ∃ y, R x y ∧ B y)
    (hinvf : ∀ x₁ x₂ y, R x₁ y → R x₂ y → x₁ = x₂) :
    ∃ f : {x // A x} → {x // B x}, Function.Injective f := by
  classical
  refine ⟨fun x => ⟨Classical.choose (htotal x.val x.property),
                   (Classical.choose_spec (htotal x.val x.property)).2⟩, ?_⟩
  intro x₁ x₂ heq
  have hy : Classical.choose (htotal x₁.val x₁.property) =
            Classical.choose (htotal x₂.val x₂.property) := congrArg Subtype.val heq
  have hr₁ := (Classical.choose_spec (htotal x₁.val x₁.property)).1
  have hr₂ := (Classical.choose_spec (htotal x₂.val x₂.property)).1
  rw [← hy] at hr₂
  exact Subtype.ext (hinvf x₁.val x₂.val _ hr₁ hr₂)

/-- Nominal upper-bound step (`B ⊑ {o₀, …, o_{n-1}}`) embeds `{x // B x}` into `Fin n`. -/
theorem finite_embed_of_nominals {Dom : Type} {B : Dom → Prop}
    {n : Nat} (noms : Fin n → Dom)
    (hcov : ∀ x, B x → ∃ i : Fin n, x = noms i) :
    ∃ e : {x // B x} → Fin n, Function.Injective e := by
  classical
  refine ⟨fun x => Classical.choose (hcov x.val x.property), ?_⟩
  intro x₁ x₂ heq
  dsimp only at heq
  have h₁ := Classical.choose_spec (hcov x₁.val x₁.property)
  have h₂ := Classical.choose_spec (hcov x₂.val x₂.property)
  apply Subtype.ext
  rw [h₁, h₂, heq]

/-- Backward emptiness propagation: if `E` is empty and every `X` requires an `E`
    (by inclusion or existential restriction), then `X` is empty. -/
theorem empty_backward_inclusion {Dom : Type} {X E : Dom → Prop}
    (hE : ∀ y, ¬ E y) (hsub : ∀ x, X x → E x) : ∀ x, ¬ X x :=
  fun x hx => hE x (hsub x hx)

theorem empty_backward_exists {Dom : Type} {X E : Dom → Prop} {R : Dom → Dom → Prop}
    (hE : ∀ y, ¬ E y) (hreq : ∀ x, X x → ∃ y, R x y ∧ E y) : ∀ x, ¬ X x :=
  fun x hx => let ⟨y, _, hy⟩ := hreq x hx; hE y hy

/-! ## Part 2: Functional Fibre Divisibility (Proposition 2b) -/

private theorem length_filter_add_not {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length
  | [] => rfl
  | a :: xs => by
      have ih := length_filter_add_not p xs
      cases hp : p a <;> simp [List.filter, hp] <;> omega

/-- Exact-cardinality list characterization: if every witness is in `L` (`L.Nodup`),
    there exist `n` distinct witnesses, and at most `n` distinct witnesses,
    then the filtered list of witnesses inside `L` has exact length `n`. -/
private theorem filter_length_eq_exact {Dom : Type} [DecidableEq Dom]
    {L : List Dom} (hnd : L.Nodup) (P : Dom → Prop) [DecidablePred P]
    {n : Nat}
    (hcov : ∀ x, P x → x ∈ L)
    (hmin : ∃ ys : List Dom, ys.Nodup ∧ ys.length ≥ n ∧ ∀ y ∈ ys, P y)
    (hmax : ∀ ys : List Dom, ys.Nodup → (∀ y ∈ ys, P y) → ys.length ≤ n) :
    (L.filter (fun x => decide (P x))).length = n := by
  let F := L.filter (fun x => decide (P x))
  have hF_nd : F.Nodup := hnd.filter _
  have hF_P : ∀ y ∈ F, P y := by
    intro y hy
    exact of_decide_eq_true (List.mem_filter.mp hy).2
  have hle : F.length ≤ n := hmax F hF_nd hF_P
  rcases hmin with ⟨ys, hys_nd, hys_ge, hys_P⟩
  have hsub : ∀ y ∈ ys, y ∈ F := by
    intro y hy
    exact List.mem_filter.mpr ⟨hcov y (hys_P y hy), decide_eq_true (hys_P y hy)⟩
  have hge : ys.length ≤ F.length := nodup_length_le_of_subset hys_nd hsub
  exact Nat.le_antisymm hle (Nat.le_trans hys_ge hge)

/-- Strong-induction core for Proposition 2b: any duplicate-free finite list `L`
    partitioned by a functional relation `q` into fibres of `G`-elements each of
    exact size `n > 0` has `n ∣ L.length`. -/
private theorem fibre_partition_dvd_aux {Dom : Type}
    (n : Nat) (hn : 0 < n) (q : Dom → Dom → Prop)
    (hfunc : ∀ x g₁ g₂, q x g₁ → q x g₂ → g₁ = g₂) :
    ∀ (k : Nat) (L : List Dom) (G : Dom → Prop),
      L.length ≤ k →
      L.Nodup →
      (∀ x ∈ L, ∃ g, G g ∧ q x g) →
      (∀ x g, G g → q x g → x ∈ L) →
      (∀ g, G g →
        (∃ ys : List Dom, ys.Nodup ∧ ys.length ≥ n ∧ ∀ y ∈ ys, q y g) ∧
        (∀ ys : List Dom, ys.Nodup → (∀ y ∈ ys, q y g) → ys.length ≤ n)) →
      n ∣ L.length
  | 0, L, _, hlen, _, _, _, _ => by
      have h0 : L.length = 0 := Nat.eq_zero_of_le_zero hlen
      rw [h0]
      exact ⟨0, by simp⟩
  | k + 1, L, G, hlen, hnd, htot, hcov, hdeg => by
      classical
      cases L with
      | nil => exact ⟨0, by simp⟩
      | cons a rest =>
          rcases htot a (by simp) with ⟨g₀, hGg₀, _⟩
          let p : Dom → Bool := fun x => decide (q x g₀)
          let F := (a :: rest).filter p
          let L' := (a :: rest).filter (fun x => !p x)
          have hsplit : F.length + L'.length = (a :: rest).length :=
            length_filter_add_not p (a :: rest)
          have hF_len : F.length = n := by
            rcases hdeg g₀ hGg₀ with ⟨hmin, hmax⟩
            exact filter_length_eq_exact hnd (fun x => q x g₀)
              (fun x hx => hcov x g₀ hGg₀ hx) hmin hmax
          have hL'_len : L'.length ≤ k := by omega
          have hL'_nd : L'.Nodup := hnd.filter _
          let G' : Dom → Prop := fun g => G g ∧ g ≠ g₀
          have htot' : ∀ x ∈ L', ∃ g, G' g ∧ q x g := by
            intro x hx
            have hxL0 : x ∈ a :: rest := (List.mem_filter.mp hx).1
            have hnotg₀ : ¬ q x g₀ := by
              have hbf := (List.mem_filter.mp hx).2
              simp only [p, Bool.not_eq_true', decide_eq_false_iff_not] at hbf
              exact hbf
            rcases htot x hxL0 with ⟨g, hGg, hqxg⟩
            have hne : g ≠ g₀ := fun heq => hnotg₀ (heq ▸ hqxg)
            exact ⟨g, ⟨hGg, hne⟩, hqxg⟩
          have hcov' : ∀ x g, G' g → q x g → x ∈ L' := by
            intro x g ⟨hGg, hne⟩ hqxg
            have hxL0 : x ∈ a :: rest := hcov x g hGg hqxg
            have hnotg₀ : ¬ q x g₀ := fun hq0 => hne (hfunc x g g₀ hqxg hq0)
            exact List.mem_filter.mpr ⟨hxL0, by simp [p, hnotg₀]⟩
          have hdeg' : ∀ g, G' g →
              (∃ ys : List Dom, ys.Nodup ∧ ys.length ≥ n ∧ ∀ y ∈ ys, q y g) ∧
              (∀ ys : List Dom, ys.Nodup → (∀ y ∈ ys, q y g) → ys.length ≤ n) :=
            fun g ⟨hGg, _⟩ => hdeg g hGg
          rcases fibre_partition_dvd_aux n hn q hfunc k L' G' hL'_len hL'_nd htot' hcov' hdeg'
            with ⟨q_cnt, hq_cnt⟩
          refine ⟨q_cnt + 1, ?_⟩
          rw [Nat.mul_add, Nat.mul_one]
          omega

/-- **Proposition 2b (Fibre Divisibility Refutation):**
    Matches `crates/sroiq-tableau/src/population/fibres/verify.rs`.
    If a singleton `p₀` has exact `r`-predecessor fibre cardinality `m > 0`,
    that fibre equals `∃q.G`, `q` is functional, and every `g ∈ G` has exact
    `q`-predecessor cardinality `n > 0`, then `n ∣ m`. Therefore `m % n ≠ 0`
    proves no such interpretation can exist (ontology inconsistency). -/
theorem fibre_divisibility_inconsistent {Dom : Type}
    {m n : Nat} (hn : 0 < n) (hrem : m % n ≠ 0)
    (p₀ : Dom) (G : Dom → Prop) (r q : Dom → Dom → Prop)
    (hfunc : ∀ x g₁ g₂, q x g₁ → q x g₂ → g₁ = g₂)
    -- Point degree: exact `m` distinct `r`-predecessors of `p₀`
    (hpt_min : ∃ L : List Dom, L.Nodup ∧ L.length ≥ m ∧ ∀ x ∈ L, r x p₀)
    (hpt_max : ∀ L : List Dom, L.Nodup → (∀ x ∈ L, r x p₀) → L.length ≤ m)
    -- Partition equation: `∃r.{p₀} ≡ ∃q.G`
    (hpart : ∀ x, r x p₀ ↔ ∃ g, G g ∧ q x g)
    -- Group degree: every `g ∈ G` has exact `n` distinct `q`-predecessors
    (hgrp_deg : ∀ g, G g →
      (∃ ys : List Dom, ys.Nodup ∧ ys.length ≥ n ∧ ∀ y ∈ ys, q y g) ∧
      (∀ ys : List Dom, ys.Nodup → (∀ y ∈ ys, q y g) → ys.length ≤ n)) :
    False := by
  rcases hpt_min with ⟨L, hnd, hge, hL_r⟩
  have hle : L.length ≤ m := hpt_max L hnd hL_r
  have hlen : L.length = m := Nat.le_antisymm hle hge
  -- Any `x` with `r x p₀` MUST already lie in `L`, else `x :: L` has length `m + 1`.
  have hL_all : ∀ x, r x p₀ → x ∈ L := by
    intro x hrx
    exact Classical.byContradiction fun hnot => by
      have hnd' : (x :: L).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
      have hsub' : ∀ y ∈ (x :: L), r y p₀ := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hyL
        · exact hrx
        · exact hL_r y hyL
      have := hpt_max (x :: L) hnd' hsub'
      simp only [List.length_cons] at this
      omega
  have hdvd : n ∣ L.length :=
    fibre_partition_dvd_aux n hn q hfunc L.length L G (Nat.le_refl _) hnd
      (fun x hx => (hpart x).mp (hL_r x hx))
      (fun x g hGg hqxg => hL_all x ((hpart x).mpr ⟨g, hGg, hqxg⟩))
      hgrp_deg
  rw [hlen] at hdvd
  exact hrem (Nat.mod_eq_zero_of_dvd hdvd)

end SroiqProofs
