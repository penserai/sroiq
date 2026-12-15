import SroiqProofs.Semantics

/-!
# Theorem 1: Disjoint-Union Component Isolation

Formalizes Theorem 1 of the paper (`crates/sroiq-tableau/src/services/localized_abox.rs`):
Under the Component-Isolation Preconditions (no `Concept.nominal` and no
`RoleExpr.top` in any concept or axiom), every remaining object-level SROIQ
constructor (including negation, disjunction, universal restriction, qualified
at-least/at-most cardinality, `HasSelf`, inverses, role chains, transitivity,
functionality, symmetry, disjointness, and individual equality/inequality)
is preserved under disjoint union of interpretations `I₁ ⊔ I₂`.

From this we prove all three conclusions of Theorem 1:
1. `Consistent (T ∪ A_new) ↔ Consistent (T ∪ A_aff)` (assuming `O_old` is consistent),
2. `∀ a ∈ Ind(A_aff)`, `O_new ⊨ C(a) ↔ O_loc ⊨ C(a)`,
3. `∀ b ∈ Ind(A_rest)`, `O_new ⊨ C(b) ↔ O_old ⊨ C(b)`.
-/

namespace SroiqProofs

/-! ## Component-Isolation Preconditions (matching `localized_abox.rs`) -/

def RoleExpr.isIsolated : RoleExpr → Prop
  | .atomic _ => True
  | .inv _ => True
  | .top => False

def Concept.isIsolated : Concept → Prop
  | .top | .bot | .named _ => True
  | .nominal _ => False
  | .not c => c.isIsolated
  | .and c₁ c₂ | .or c₁ c₂ => c₁.isIsolated ∧ c₂.isIsolated
  | .existsR r c | .forallR r c | .atLeast _ r c | .atMost _ r c =>
      r.isIsolated ∧ c.isIsolated
  | .hasSelf r => r.isIsolated

def Axiom.isIsolated : Axiom → Prop
  | .subClassOf c d | .equivClasses c d | .disjointClasses c d =>
      c.isIsolated ∧ d.isIsolated
  | .subRole r s | .equivRoles r s | .disjointRoles r s | .inverseRoles r s =>
      r.isIsolated ∧ s.isIsolated
  | .roleChain rs s => (∀ r ∈ rs, r.isIsolated) ∧ s.isIsolated
  | .domain r c | .range r c => r.isIsolated ∧ c.isIsolated
  | .functional r | .inverseFunctional r | .reflexive r | .irreflexive r
  | .symmetric r | .asymmetric r | .transitive r => r.isIsolated
  | .classAssertion c _ => c.isIsolated
  | .roleAssertion r _ _ | .negRoleAssertion r _ _ => r.isIsolated
  | .sameIndividual _ _ | .differentIndividuals _ _ => True

def Axiom.isTBoxRBox : Axiom → Prop
  | .classAssertion _ _
  | .roleAssertion _ _ _
  | .negRoleAssertion _ _ _
  | .sameIndividual _ _
  | .differentIndividuals _ _ => False
  | _ => True

/-- Side predicate for ABox axioms: all individuals mentioned by `ax` satisfy `P`. -/
def Axiom.aboxIndsSatisfy (P : IndName → Prop) : Axiom → Prop
  | .classAssertion _ a => P a
  | .roleAssertion _ a b => P a ∧ P b
  | .negRoleAssertion _ a b => P a ∧ P b
  | .sameIndividual a b => P a ∧ P b
  | .differentIndividuals a b => P a ∧ P b
  | _ => False

/-! ## Disjoint Union of Two Interpretations -/

def disjointUnion (I₁ I₂ : Interpretation) (inLeft : IndName → Bool) : Interpretation where
  Dom := I₁.Dom ⊕ I₂.Dom
  nonempty := ⟨Sum.inl (Classical.choice I₁.nonempty)⟩
  interpC c
    | .inl x => I₁.interpC c x
    | .inr y => I₂.interpC c y
  interpR r
    | .inl x, .inl y => I₁.interpR r x y
    | .inr x, .inr y => I₂.interpR r x y
    | .inl _, .inr _ => False
    | .inr _, .inl _ => False
  interpI a := if inLeft a then Sum.inl (I₁.interpI a) else Sum.inr (I₂.interpI a)

theorem evalRole_disjointUnion_inl_inl {I₁ I₂ : Interpretation} {inLeft : IndName → Bool}
    {r : RoleExpr} (hr : r.isIsolated) (x y : I₁.Dom) :
    (disjointUnion I₁ I₂ inLeft).evalRole r (.inl x) (.inl y) ↔ I₁.evalRole r x y := by
  cases r with
  | atomic _ | inv _ => simp [disjointUnion, Interpretation.evalRole]
  | top => exact False.elim hr

theorem evalRole_disjointUnion_inr_inr {I₁ I₂ : Interpretation} {inLeft : IndName → Bool}
    {r : RoleExpr} (hr : r.isIsolated) (x y : I₂.Dom) :
    (disjointUnion I₁ I₂ inLeft).evalRole r (.inr x) (.inr y) ↔ I₂.evalRole r x y := by
  cases r with
  | atomic _ | inv _ => simp [disjointUnion, Interpretation.evalRole]
  | top => exact False.elim hr

theorem evalRole_disjointUnion_inl_inr {I₁ I₂ : Interpretation} {inLeft : IndName → Bool}
    {r : RoleExpr} (hr : r.isIsolated) (x : I₁.Dom) (y : I₂.Dom) :
    ¬ (disjointUnion I₁ I₂ inLeft).evalRole r (.inl x) (.inr y) := by
  cases r with
  | atomic _ | inv _ => simp [disjointUnion, Interpretation.evalRole]
  | top => exact False.elim hr

theorem evalRole_disjointUnion_inr_inl {I₁ I₂ : Interpretation} {inLeft : IndName → Bool}
    {r : RoleExpr} (hr : r.isIsolated) (x : I₂.Dom) (y : I₁.Dom) :
    ¬ (disjointUnion I₁ I₂ inLeft).evalRole r (.inr x) (.inl y) := by
  cases r with
  | atomic _ | inv _ => simp [disjointUnion, Interpretation.evalRole]
  | top => exact False.elim hr

theorem evalRoleChain_disjointUnion {I₁ I₂ : Interpretation} {inLeft : IndName → Bool} :
    ∀ {rs : List RoleExpr}, (∀ r ∈ rs, r.isIsolated) →
      (∀ x y : I₁.Dom,
        (disjointUnion I₁ I₂ inLeft).evalRoleChain rs (.inl x) (.inl y) ↔ I₁.evalRoleChain rs x y) ∧
      (∀ x y : I₂.Dom,
        (disjointUnion I₁ I₂ inLeft).evalRoleChain rs (.inr x) (.inr y) ↔ I₂.evalRoleChain rs x y) ∧
      (∀ (x : I₁.Dom) (y : I₂.Dom),
        ¬ (disjointUnion I₁ I₂ inLeft).evalRoleChain rs (.inl x) (.inr y)) ∧
      (∀ (x : I₂.Dom) (y : I₁.Dom),
        ¬ (disjointUnion I₁ I₂ inLeft).evalRoleChain rs (.inr x) (.inl y))
  | [], _ => by
      refine ⟨fun x y => ⟨fun h => Sum.inl.inj h, fun h => congrArg Sum.inl h⟩,
              fun x y => ⟨fun h => Sum.inr.inj h, fun h => congrArg Sum.inr h⟩,
              fun x y => by simp [Interpretation.evalRoleChain],
              fun x y => by simp [Interpretation.evalRoleChain]⟩
  | [r], hrs => by
      have hr : r.isIsolated := hrs r (by simp)
      refine ⟨fun x y => evalRole_disjointUnion_inl_inl hr x y,
              fun x y => evalRole_disjointUnion_inr_inr hr x y,
              fun x y => evalRole_disjointUnion_inl_inr hr x y,
              fun x y => evalRole_disjointUnion_inr_inl hr x y⟩
  | r :: r' :: rs, hrs => by
      have hr : r.isIsolated := hrs r (by simp)
      have hrest := evalRoleChain_disjointUnion (I₁ := I₁) (I₂ := I₂) (inLeft := inLeft)
        (rs := r' :: rs) (fun q hq => hrs q (by simp [hq]))
      rcases hrest with ⟨ihLL, ihRR, ihLR, ihRL⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x z
        constructor
        · rintro ⟨w, hw1, hw2⟩
          cases w with
          | inl y => exact ⟨y, (evalRole_disjointUnion_inl_inl hr x y).mp hw1, (ihLL y z).mp hw2⟩
          | inr y => exact False.elim (evalRole_disjointUnion_inl_inr hr x y hw1)
        · rintro ⟨y, hy1, hy2⟩
          exact ⟨.inl y, (evalRole_disjointUnion_inl_inl hr x y).mpr hy1, (ihLL y z).mpr hy2⟩
      · intro x z
        constructor
        · rintro ⟨w, hw1, hw2⟩
          cases w with
          | inl y => exact False.elim (evalRole_disjointUnion_inr_inl hr x y hw1)
          | inr y => exact ⟨y, (evalRole_disjointUnion_inr_inr hr x y).mp hw1, (ihRR y z).mp hw2⟩
        · rintro ⟨y, hy1, hy2⟩
          exact ⟨.inr y, (evalRole_disjointUnion_inr_inr hr x y).mpr hy1, (ihRR y z).mpr hy2⟩
      · intro x z ⟨w, hw1, hw2⟩
        cases w with
        | inl y => exact ihLR y z hw2
        | inr y => exact evalRole_disjointUnion_inl_inr hr x y hw1
      · intro x z ⟨w, hw1, hw2⟩
        cases w with
        | inl y => exact evalRole_disjointUnion_inr_inl hr x y hw1
        | inr y => exact ihRL y z hw2

/-- Helper: pull back a duplicate-free list of `Sum.inl` elements to `I₁.Dom` preserving length. -/
private theorem pullback_inl_nodup {α β : Type} :
    ∀ (ys : List (α ⊕ β)), ys.Nodup → (∀ y ∈ ys, ∃ a, y = .inl a) →
      ∃ xs : List α, xs.Nodup ∧ xs.length = ys.length ∧ ∀ x ∈ xs, Sum.inl x ∈ ys
  | [], _, _ => ⟨[], List.nodup_nil, rfl, fun _ h => nomatch h⟩
  | y :: ys, hnd, hall => by
      rcases hall y (by simp) with ⟨a, rfl⟩
      have hnd_ys : ys.Nodup := (List.nodup_cons.mp hnd).2
      have ha_not : Sum.inl a ∉ ys := (List.nodup_cons.mp hnd).1
      rcases pullback_inl_nodup ys hnd_ys (fun z hz => hall z (by simp [hz])) with
        ⟨xs, hxs_nd, hxs_len, hxs_mem⟩
      refine ⟨a :: xs, List.nodup_cons.mpr ⟨fun ha_xs => ha_not (hxs_mem a ha_xs), hxs_nd⟩,
              by simp [hxs_len], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp
      · exact List.mem_cons_of_mem _ (hxs_mem x hx')

private theorem pullback_inr_nodup {α β : Type} :
    ∀ (ys : List (α ⊕ β)), ys.Nodup → (∀ y ∈ ys, ∃ b, y = .inr b) →
      ∃ xs : List β, xs.Nodup ∧ xs.length = ys.length ∧ ∀ x ∈ xs, Sum.inr x ∈ ys
  | [], _, _ => ⟨[], List.nodup_nil, rfl, fun _ h => nomatch h⟩
  | y :: ys, hnd, hall => by
      rcases hall y (by simp) with ⟨b, rfl⟩
      have hnd_ys : ys.Nodup := (List.nodup_cons.mp hnd).2
      have hb_not : Sum.inr b ∉ ys := (List.nodup_cons.mp hnd).1
      rcases pullback_inr_nodup ys hnd_ys (fun z hz => hall z (by simp [hz])) with
        ⟨xs, hxs_nd, hxs_len, hxs_mem⟩
      refine ⟨b :: xs, List.nodup_cons.mpr ⟨fun hb_xs => hb_not (hxs_mem b hb_xs), hxs_nd⟩,
              by simp [hxs_len], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp
      · exact List.mem_cons_of_mem _ (hxs_mem x hx')

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : Function.Injective f) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: xs, hnd => by
      have ha_not := (List.nodup_cons.mp hnd).1
      have hxs_nd := (List.nodup_cons.mp hnd).2
      refine List.nodup_cons.mpr ⟨?_, nodup_map_inj hinj hxs_nd⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
      exact ha_not (hinj hfx ▸ hx)

private theorem nodup_map_inl {α β : Type} {xs : List α} (hnd : xs.Nodup) :
    (xs.map (Sum.inl : α → α ⊕ β)).Nodup :=
  nodup_map_inj (fun _ _ h => Sum.inl.inj h) hnd

private theorem nodup_map_inr {α β : Type} {xs : List β} (hnd : xs.Nodup) :
    (xs.map (Sum.inr : β → α ⊕ β)).Nodup :=
  nodup_map_inj (fun _ _ h => Sum.inr.inj h) hnd

/-- Every component-isolated SROIQ concept has identical truth values on `inl x`
    and `inr y` in `I₁ ⊔ I₂` as in `I₁` and `I₂` respectively. -/
theorem evalConcept_disjointUnion {I₁ I₂ : Interpretation} {inLeft : IndName → Bool} :
    ∀ {c : Concept}, c.isIsolated →
      (∀ x : I₁.Dom, (disjointUnion I₁ I₂ inLeft).evalConcept c (.inl x) ↔ I₁.evalConcept c x) ∧
      (∀ y : I₂.Dom, (disjointUnion I₁ I₂ inLeft).evalConcept c (.inr y) ↔ I₂.evalConcept c y) := by
  intro c
  induction c with
  | top => intro _; exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | bot => intro _; exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | named _ => intro _; exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | nominal _ => intro hc; exact False.elim hc
  | not c ih =>
      intro hc
      rcases ih hc with ⟨ih1, ih2⟩
      exact ⟨fun x => not_congr (ih1 x), fun y => not_congr (ih2 y)⟩
  | and c₁ c₂ ih₁ ih₂ =>
      rintro ⟨h1, h2⟩
      rcases ih₁ h1 with ⟨l1, r1⟩
      rcases ih₂ h2 with ⟨l2, r2⟩
      exact ⟨fun x => and_congr (l1 x) (l2 x), fun y => and_congr (r1 y) (r2 y)⟩
  | or c₁ c₂ ih₁ ih₂ =>
      rintro ⟨h1, h2⟩
      rcases ih₁ h1 with ⟨l1, r1⟩
      rcases ih₂ h2 with ⟨l2, r2⟩
      exact ⟨fun x => or_congr (l1 x) (l2 x), fun y => or_congr (r1 y) (r2 y)⟩
  | existsR r c ih =>
      rintro ⟨hr, hc⟩
      rcases ih hc with ⟨ih1, ih2⟩
      constructor
      · intro x
        constructor
        · rintro ⟨w, hrel, hw⟩
          cases w with
          | inl y => exact ⟨y, (evalRole_disjointUnion_inl_inl hr x y).mp hrel, (ih1 y).mp hw⟩
          | inr y => exact False.elim (evalRole_disjointUnion_inl_inr hr x y hrel)
        · rintro ⟨y, hrel, hy⟩
          exact ⟨.inl y, (evalRole_disjointUnion_inl_inl hr x y).mpr hrel, (ih1 y).mpr hy⟩
      · intro x
        constructor
        · rintro ⟨w, hrel, hw⟩
          cases w with
          | inl y => exact False.elim (evalRole_disjointUnion_inr_inl hr x y hrel)
          | inr y => exact ⟨y, (evalRole_disjointUnion_inr_inr hr x y).mp hrel, (ih2 y).mp hw⟩
        · rintro ⟨y, hrel, hy⟩
          exact ⟨.inr y, (evalRole_disjointUnion_inr_inr hr x y).mpr hrel, (ih2 y).mpr hy⟩
  | forallR r c ih =>
      rintro ⟨hr, hc⟩
      rcases ih hc with ⟨ih1, ih2⟩
      constructor
      · intro x
        constructor
        · intro h y hrel
          exact (ih1 y).mp (h (.inl y) ((evalRole_disjointUnion_inl_inl hr x y).mpr hrel))
        · intro h w hrel
          cases w with
          | inl y => exact (ih1 y).mpr (h y ((evalRole_disjointUnion_inl_inl hr x y).mp hrel))
          | inr y => exact False.elim (evalRole_disjointUnion_inl_inr hr x y hrel)
      · intro x
        constructor
        · intro h y hrel
          exact (ih2 y).mp (h (.inr y) ((evalRole_disjointUnion_inr_inr hr x y).mpr hrel))
        · intro h w hrel
          cases w with
          | inl y => exact False.elim (evalRole_disjointUnion_inr_inl hr x y hrel)
          | inr y => exact (ih2 y).mpr (h y ((evalRole_disjointUnion_inr_inr hr x y).mp hrel))
  | hasSelf r =>
      intro hr
      exact ⟨fun x => evalRole_disjointUnion_inl_inl hr x x,
             fun y => evalRole_disjointUnion_inr_inr hr y y⟩
  | atLeast n r c ih =>
      rintro ⟨hr, hc⟩
      rcases ih hc with ⟨ih1, ih2⟩
      constructor
      · intro x
        constructor
        · rintro ⟨ys, hnd, hlen, hok⟩
          have hall : ∀ w ∈ ys, ∃ a, w = .inl a := by
            intro w hw
            cases w with
            | inl a => exact ⟨a, rfl⟩
            | inr b => exact False.elim (evalRole_disjointUnion_inl_inr hr x b (hok _ hw).1)
          rcases pullback_inl_nodup ys hnd hall with ⟨xs, hxs_nd, hxs_len, hxs_mem⟩
          refine ⟨xs, hxs_nd, by rw [hxs_len]; exact hlen, fun a ha => ?_⟩
          rcases hok (.inl a) (hxs_mem a ha) with ⟨hrel, hc'⟩
          exact ⟨(evalRole_disjointUnion_inl_inl hr x a).mp hrel, (ih1 a).mp hc'⟩
        · rintro ⟨xs, hnd, hlen, hok⟩
          refine ⟨xs.map (Sum.inl : I₁.Dom → I₁.Dom ⊕ I₂.Dom), nodup_map_inl hnd,
                  ?_, fun w hw => ?_⟩
          · change (xs.map (Sum.inl : I₁.Dom → I₁.Dom ⊕ I₂.Dom)).length ≥ n
            rw [List.length_map]; exact hlen
          · rcases List.mem_map.mp hw with ⟨a, ha, rfl⟩
            rcases hok a ha with ⟨hrel, hc'⟩
            exact ⟨(evalRole_disjointUnion_inl_inl hr x a).mpr hrel, (ih1 a).mpr hc'⟩
      · intro x
        constructor
        · rintro ⟨ys, hnd, hlen, hok⟩
          have hall : ∀ w ∈ ys, ∃ b, w = .inr b := by
            intro w hw
            cases w with
            | inl a => exact False.elim (evalRole_disjointUnion_inr_inl hr x a (hok _ hw).1)
            | inr b => exact ⟨b, rfl⟩
          rcases pullback_inr_nodup ys hnd hall with ⟨xs, hxs_nd, hxs_len, hxs_mem⟩
          refine ⟨xs, hxs_nd, by rw [hxs_len]; exact hlen, fun b hb => ?_⟩
          rcases hok (.inr b) (hxs_mem b hb) with ⟨hrel, hc'⟩
          exact ⟨(evalRole_disjointUnion_inr_inr hr x b).mp hrel, (ih2 b).mp hc'⟩
        · rintro ⟨xs, hnd, hlen, hok⟩
          refine ⟨xs.map (Sum.inr : I₂.Dom → I₁.Dom ⊕ I₂.Dom), nodup_map_inr hnd,
                  ?_, fun w hw => ?_⟩
          · change (xs.map (Sum.inr : I₂.Dom → I₁.Dom ⊕ I₂.Dom)).length ≥ n
            rw [List.length_map]; exact hlen
          · rcases List.mem_map.mp hw with ⟨b, hb, rfl⟩
            rcases hok b hb with ⟨hrel, hc'⟩
            exact ⟨(evalRole_disjointUnion_inr_inr hr x b).mpr hrel, (ih2 b).mpr hc'⟩
  | atMost n r c ih =>
      rintro ⟨hr, hc⟩
      rcases ih hc with ⟨ih1, ih2⟩
      constructor
      · intro x
        constructor
        · intro hmax xs hnd hok
          have := hmax (xs.map (Sum.inl : I₁.Dom → I₁.Dom ⊕ I₂.Dom)) (nodup_map_inl hnd) (fun w hw => by
            rcases List.mem_map.mp hw with ⟨a, ha, rfl⟩
            rcases hok a ha with ⟨hrel, hc'⟩
            exact ⟨(evalRole_disjointUnion_inl_inl hr x a).mpr hrel, (ih1 a).mpr hc'⟩)
          change (xs.map (Sum.inl : I₁.Dom → I₁.Dom ⊕ I₂.Dom)).length ≤ n at this
          rw [List.length_map] at this
          exact this
        · intro hmax ys hnd hok
          have hall : ∀ w ∈ ys, ∃ a, w = .inl a := by
            intro w hw
            cases w with
            | inl a => exact ⟨a, rfl⟩
            | inr b => exact False.elim (evalRole_disjointUnion_inl_inr hr x b (hok _ hw).1)
          rcases pullback_inl_nodup ys hnd hall with ⟨xs, hxs_nd, hxs_len, hxs_mem⟩
          have := hmax xs hxs_nd (fun a ha => by
            rcases hok (.inl a) (hxs_mem a ha) with ⟨hrel, hc'⟩
            exact ⟨(evalRole_disjointUnion_inl_inl hr x a).mp hrel, (ih1 a).mp hc'⟩)
          exact hxs_len ▸ this
      · intro x
        constructor
        · intro hmax xs hnd hok
          have := hmax (xs.map (Sum.inr : I₂.Dom → I₁.Dom ⊕ I₂.Dom)) (nodup_map_inr hnd) (fun w hw => by
            rcases List.mem_map.mp hw with ⟨b, hb, rfl⟩
            rcases hok b hb with ⟨hrel, hc'⟩
            exact ⟨(evalRole_disjointUnion_inr_inr hr x b).mpr hrel, (ih2 b).mpr hc'⟩)
          change (xs.map (Sum.inr : I₂.Dom → I₁.Dom ⊕ I₂.Dom)).length ≤ n at this
          rw [List.length_map] at this
          exact this
        · intro hmax ys hnd hok
          have hall : ∀ w ∈ ys, ∃ b, w = .inr b := by
            intro w hw
            cases w with
            | inl a => exact False.elim (evalRole_disjointUnion_inr_inl hr x a (hok _ hw).1)
            | inr b => exact ⟨b, rfl⟩
          rcases pullback_inr_nodup ys hnd hall with ⟨xs, hxs_nd, hxs_len, hxs_mem⟩
          have := hmax xs hxs_nd (fun b hb => by
            rcases hok (.inr b) (hxs_mem b hb) with ⟨hrel, hc'⟩
            exact ⟨(evalRole_disjointUnion_inr_inr hr x b).mp hrel, (ih2 b).mp hc'⟩)
          exact hxs_len ▸ this

/-- Every isolated TBox/RBox axiom satisfied by both `I₁` and `I₂` is satisfied by `I₁ ⊔ I₂`. -/
theorem satisfies_tbox_disjointUnion {I₁ I₂ : Interpretation} {inLeft : IndName → Bool}
    {ax : Axiom} (hIso : ax.isIsolated) (hTR : ax.isTBoxRBox)
    (h1 : Satisfies I₁ ax) (h2 : Satisfies I₂ ax) :
    Satisfies (disjointUnion I₁ I₂ inLeft) ax := by
  cases ax with
  | subClassOf c d =>
      rcases hIso with ⟨hc, hd⟩
      rcases evalConcept_disjointUnion (I₁ := I₁) (I₂ := I₂) (inLeft := inLeft) hc with ⟨cl, cr⟩
      rcases evalConcept_disjointUnion (I₁ := I₁) (I₂ := I₂) (inLeft := inLeft) hd with ⟨dl, dr⟩
      intro w hw
      cases w with
      | inl x => exact (dl x).mpr (h1 x ((cl x).mp hw))
      | inr y => exact (dr y).mpr (h2 y ((cr y).mp hw))
  | equivClasses c d =>
      rcases hIso with ⟨hc, hd⟩
      rcases evalConcept_disjointUnion (I₁ := I₁) (I₂ := I₂) (inLeft := inLeft) hc with ⟨cl, cr⟩
      rcases evalConcept_disjointUnion (I₁ := I₁) (I₂ := I₂) (inLeft := inLeft) hd with ⟨dl, dr⟩
      intro w
      cases w with
      | inl x => rw [cl x, dl x]; exact h1 x
      | inr y => rw [cr y, dr y]; exact h2 y
  | disjointClasses c d =>
      rcases hIso with ⟨hc, hd⟩
      rcases evalConcept_disjointUnion (I₁ := I₁) (I₂ := I₂) (inLeft := inLeft) hc with ⟨cl, cr⟩
      rcases evalConcept_disjointUnion (I₁ := I₁) (I₂ := I₂) (inLeft := inLeft) hd with ⟨dl, dr⟩
      intro w hcw hdw
      cases w with
      | inl x => exact h1 x ((cl x).mp hcw) ((dl x).mp hdw)
      | inr y => exact h2 y ((cr y).mp hcw) ((dr y).mp hdw)
  | subRole r s =>
      rcases hIso with ⟨hr, hs⟩
      intro w₁ w₂ hrel
      cases w₁ <;> cases w₂
      · exact (evalRole_disjointUnion_inl_inl hs _ _).mpr
          (h1 _ _ ((evalRole_disjointUnion_inl_inl hr _ _).mp hrel))
      · exact False.elim (evalRole_disjointUnion_inl_inr hr _ _ hrel)
      · exact False.elim (evalRole_disjointUnion_inr_inl hr _ _ hrel)
      · exact (evalRole_disjointUnion_inr_inr hs _ _).mpr
          (h2 _ _ ((evalRole_disjointUnion_inr_inr hr _ _).mp hrel))
  | roleChain rs s =>
      rcases hIso with ⟨hrs, hs⟩
      rcases evalRoleChain_disjointUnion (I₁ := I₁) (I₂ := I₂) (inLeft := inLeft) hrs with
        ⟨cLL, cRR, cLR, cRL⟩
      intro w₁ w₂ hrel
      cases w₁ <;> cases w₂
      · exact (evalRole_disjointUnion_inl_inl hs _ _).mpr (h1 _ _ ((cLL _ _).mp hrel))
      · exact False.elim (cLR _ _ hrel)
      · exact False.elim (cRL _ _ hrel)
      · exact (evalRole_disjointUnion_inr_inr hs _ _).mpr (h2 _ _ ((cRR _ _).mp hrel))
  | equivRoles r s =>
      rcases hIso with ⟨hr, hs⟩
      intro w₁ w₂
      cases w₁ <;> cases w₂
      · rw [evalRole_disjointUnion_inl_inl hr, evalRole_disjointUnion_inl_inl hs]; exact h1 _ _
      · exact ⟨fun h => False.elim (evalRole_disjointUnion_inl_inr hr _ _ h),
               fun h => False.elim (evalRole_disjointUnion_inl_inr hs _ _ h)⟩
      · exact ⟨fun h => False.elim (evalRole_disjointUnion_inr_inl hr _ _ h),
               fun h => False.elim (evalRole_disjointUnion_inr_inl hs _ _ h)⟩
      · rw [evalRole_disjointUnion_inr_inr hr, evalRole_disjointUnion_inr_inr hs]; exact h2 _ _
  | disjointRoles r s =>
      rcases hIso with ⟨hr, hs⟩
      intro w₁ w₂ hrel1 hrel2
      cases w₁ <;> cases w₂
      · exact h1 _ _ ((evalRole_disjointUnion_inl_inl hr _ _).mp hrel1)
          ((evalRole_disjointUnion_inl_inl hs _ _).mp hrel2)
      · exact evalRole_disjointUnion_inl_inr hr _ _ hrel1
      · exact evalRole_disjointUnion_inr_inl hr _ _ hrel1
      · exact h2 _ _ ((evalRole_disjointUnion_inr_inr hr _ _).mp hrel1)
          ((evalRole_disjointUnion_inr_inr hs _ _).mp hrel2)
  | inverseRoles r s =>
      rcases hIso with ⟨hr, hs⟩
      intro w₁ w₂
      cases w₁ <;> cases w₂
      · rw [evalRole_disjointUnion_inl_inl hr, evalRole_disjointUnion_inl_inl hs]; exact h1 _ _
      · exact ⟨fun h => False.elim (evalRole_disjointUnion_inl_inr hr _ _ h),
               fun h => False.elim (evalRole_disjointUnion_inr_inl hs _ _ h)⟩
      · exact ⟨fun h => False.elim (evalRole_disjointUnion_inr_inl hr _ _ h),
               fun h => False.elim (evalRole_disjointUnion_inl_inr hs _ _ h)⟩
      · rw [evalRole_disjointUnion_inr_inr hr, evalRole_disjointUnion_inr_inr hs]; exact h2 _ _
  | domain r c =>
      rcases hIso with ⟨hr, hc⟩
      rcases evalConcept_disjointUnion (I₁ := I₁) (I₂ := I₂) (inLeft := inLeft) hc with ⟨cl, cr⟩
      intro w₁ w₂ hrel
      cases w₁ <;> cases w₂
      · exact (cl _).mpr (h1 _ _ ((evalRole_disjointUnion_inl_inl hr _ _).mp hrel))
      · exact False.elim (evalRole_disjointUnion_inl_inr hr _ _ hrel)
      · exact False.elim (evalRole_disjointUnion_inr_inl hr _ _ hrel)
      · exact (cr _).mpr (h2 _ _ ((evalRole_disjointUnion_inr_inr hr _ _).mp hrel))
  | range r c =>
      rcases hIso with ⟨hr, hc⟩
      rcases evalConcept_disjointUnion (I₁ := I₁) (I₂ := I₂) (inLeft := inLeft) hc with ⟨cl, cr⟩
      intro w₁ w₂ hrel
      cases w₁ <;> cases w₂
      · exact (cl _).mpr (h1 _ _ ((evalRole_disjointUnion_inl_inl hr _ _).mp hrel))
      · exact False.elim (evalRole_disjointUnion_inl_inr hr _ _ hrel)
      · exact False.elim (evalRole_disjointUnion_inr_inl hr _ _ hrel)
      · exact (cr _).mpr (h2 _ _ ((evalRole_disjointUnion_inr_inr hr _ _).mp hrel))
  | functional r =>
      intro w₁ w₂ w₃ h12 h13
      cases w₁ <;> cases w₂ <;> cases w₃
      · exact congrArg Sum.inl (h1 _ _ _
          ((evalRole_disjointUnion_inl_inl hIso _ _).mp h12)
          ((evalRole_disjointUnion_inl_inl hIso _ _).mp h13))
      · exact False.elim (evalRole_disjointUnion_inl_inr hIso _ _ h13)
      · exact False.elim (evalRole_disjointUnion_inl_inr hIso _ _ h12)
      · exact False.elim (evalRole_disjointUnion_inl_inr hIso _ _ h12)
      · exact False.elim (evalRole_disjointUnion_inr_inl hIso _ _ h12)
      · exact False.elim (evalRole_disjointUnion_inr_inl hIso _ _ h12)
      · exact False.elim (evalRole_disjointUnion_inr_inl hIso _ _ h13)
      · exact congrArg Sum.inr (h2 _ _ _
          ((evalRole_disjointUnion_inr_inr hIso _ _).mp h12)
          ((evalRole_disjointUnion_inr_inr hIso _ _).mp h13))
  | inverseFunctional r =>
      intro w₁ w₂ w₃ h13 h23
      cases w₁ <;> cases w₂ <;> cases w₃
      · exact congrArg Sum.inl (h1 _ _ _
          ((evalRole_disjointUnion_inl_inl hIso _ _).mp h13)
          ((evalRole_disjointUnion_inl_inl hIso _ _).mp h23))
      · exact False.elim (evalRole_disjointUnion_inl_inr hIso _ _ h13)
      · exact False.elim (evalRole_disjointUnion_inr_inl hIso _ _ h23)
      · exact False.elim (evalRole_disjointUnion_inl_inr hIso _ _ h13)
      · exact False.elim (evalRole_disjointUnion_inr_inl hIso _ _ h13)
      · exact False.elim (evalRole_disjointUnion_inl_inr hIso _ _ h23)
      · exact False.elim (evalRole_disjointUnion_inr_inl hIso _ _ h13)
      · exact congrArg Sum.inr (h2 _ _ _
          ((evalRole_disjointUnion_inr_inr hIso _ _).mp h13)
          ((evalRole_disjointUnion_inr_inr hIso _ _).mp h23))
  | reflexive r =>
      intro w
      cases w with
      | inl x => exact (evalRole_disjointUnion_inl_inl hIso x x).mpr (h1 x)
      | inr y => exact (evalRole_disjointUnion_inr_inr hIso y y).mpr (h2 y)
  | irreflexive r =>
      intro w hww
      cases w with
      | inl x => exact h1 x ((evalRole_disjointUnion_inl_inl hIso x x).mp hww)
      | inr y => exact h2 y ((evalRole_disjointUnion_inr_inr hIso y y).mp hww)
  | symmetric r =>
      intro w₁ w₂ hrel
      cases w₁ <;> cases w₂
      · exact (evalRole_disjointUnion_inl_inl hIso _ _).mpr
          (h1 _ _ ((evalRole_disjointUnion_inl_inl hIso _ _).mp hrel))
      · exact False.elim (evalRole_disjointUnion_inl_inr hIso _ _ hrel)
      · exact False.elim (evalRole_disjointUnion_inr_inl hIso _ _ hrel)
      · exact (evalRole_disjointUnion_inr_inr hIso _ _).mpr
          (h2 _ _ ((evalRole_disjointUnion_inr_inr hIso _ _).mp hrel))
  | asymmetric r =>
      intro w₁ w₂ h12 h21
      cases w₁ <;> cases w₂
      · exact h1 _ _ ((evalRole_disjointUnion_inl_inl hIso _ _).mp h12)
          ((evalRole_disjointUnion_inl_inl hIso _ _).mp h21)
      · exact evalRole_disjointUnion_inl_inr hIso _ _ h12
      · exact evalRole_disjointUnion_inr_inl hIso _ _ h12
      · exact h2 _ _ ((evalRole_disjointUnion_inr_inr hIso _ _).mp h12)
          ((evalRole_disjointUnion_inr_inr hIso _ _).mp h21)
  | transitive r =>
      intro w₁ w₂ w₃ h12 h23
      cases w₁ <;> cases w₂ <;> cases w₃
      · exact (evalRole_disjointUnion_inl_inl hIso _ _).mpr (h1 _ _ _
          ((evalRole_disjointUnion_inl_inl hIso _ _).mp h12)
          ((evalRole_disjointUnion_inl_inl hIso _ _).mp h23))
      · exact False.elim (evalRole_disjointUnion_inl_inr hIso _ _ h23)
      · exact False.elim (evalRole_disjointUnion_inl_inr hIso _ _ h12)
      · exact False.elim (evalRole_disjointUnion_inl_inr hIso _ _ h12)
      · exact False.elim (evalRole_disjointUnion_inr_inl hIso _ _ h12)
      · exact False.elim (evalRole_disjointUnion_inr_inl hIso _ _ h12)
      · exact False.elim (evalRole_disjointUnion_inr_inl hIso _ _ h23)
      · exact (evalRole_disjointUnion_inr_inr hIso _ _).mpr (h2 _ _ _
          ((evalRole_disjointUnion_inr_inr hIso _ _).mp h12)
          ((evalRole_disjointUnion_inr_inr hIso _ _).mp h23))
  | classAssertion _ _ | roleAssertion _ _ _ | negRoleAssertion _ _ _
  | sameIndividual _ _ | differentIndividuals _ _ => exact False.elim hTR

theorem satisfies_abox_left_disjointUnion {I₁ I₂ : Interpretation} {inLeft : IndName → Bool}
    {ax : Axiom} (hIso : ax.isIsolated) (hLeft : ax.aboxIndsSatisfy (fun a => inLeft a = true))
    (h1 : Satisfies I₁ ax) :
    Satisfies (disjointUnion I₁ I₂ inLeft) ax := by
  cases ax with
  | classAssertion c a =>
      have ha : inLeft a = true := hLeft
      simp only [Satisfies, disjointUnion, ha, ite_true]
      exact (evalConcept_disjointUnion (I₁ := I₁) (I₂ := I₂) (inLeft := inLeft) hIso).1
        (I₁.interpI a) |>.mpr h1
  | roleAssertion r a b =>
      rcases hLeft with ⟨ha, hb⟩
      simp only [Satisfies, disjointUnion, ha, hb, ite_true]
      exact (evalRole_disjointUnion_inl_inl hIso (I₁.interpI a) (I₁.interpI b)).mpr h1
  | negRoleAssertion r a b =>
      rcases hLeft with ⟨ha, hb⟩
      simp only [Satisfies, disjointUnion, ha, hb, ite_true]
      intro hr
      exact h1 ((evalRole_disjointUnion_inl_inl hIso (I₁.interpI a) (I₁.interpI b)).mp hr)
  | sameIndividual a b =>
      rcases hLeft with ⟨ha, hb⟩
      simp only [Satisfies, disjointUnion, ha, hb, ite_true]
      exact congrArg Sum.inl h1
  | differentIndividuals a b =>
      rcases hLeft with ⟨ha, hb⟩
      simp only [Satisfies, disjointUnion, ha, hb, ite_true]
      intro heq
      exact h1 (Sum.inl.inj heq)
  | _ => exact False.elim hLeft

theorem satisfies_abox_right_disjointUnion {I₁ I₂ : Interpretation} {inLeft : IndName → Bool}
    {ax : Axiom} (hIso : ax.isIsolated) (hRight : ax.aboxIndsSatisfy (fun a => inLeft a = false))
    (h2 : Satisfies I₂ ax) :
    Satisfies (disjointUnion I₁ I₂ inLeft) ax := by
  cases ax with
  | classAssertion c a =>
      have ha : inLeft a = false := hRight
      simp only [Satisfies, disjointUnion, ha, Bool.false_eq_true, ite_false]
      exact (evalConcept_disjointUnion (I₁ := I₁) (I₂ := I₂) (inLeft := inLeft) hIso).2
        (I₂.interpI a) |>.mpr h2
  | roleAssertion r a b =>
      rcases hRight with ⟨ha, hb⟩
      simp only [Satisfies, disjointUnion, ha, hb, Bool.false_eq_true, ite_false]
      exact (evalRole_disjointUnion_inr_inr hIso (I₂.interpI a) (I₂.interpI b)).mpr h2
  | negRoleAssertion r a b =>
      rcases hRight with ⟨ha, hb⟩
      simp only [Satisfies, disjointUnion, ha, hb, Bool.false_eq_true, ite_false]
      intro hr
      exact h2 ((evalRole_disjointUnion_inr_inr hIso (I₂.interpI a) (I₂.interpI b)).mp hr)
  | sameIndividual a b =>
      rcases hRight with ⟨ha, hb⟩
      simp only [Satisfies, disjointUnion, ha, hb, Bool.false_eq_true, ite_false]
      exact congrArg Sum.inr h2
  | differentIndividuals a b =>
      rcases hRight with ⟨ha, hb⟩
      simp only [Satisfies, disjointUnion, ha, hb, Bool.false_eq_true, ite_false]
      intro heq
      exact h2 (Sum.inr.inj heq)
  | _ => exact False.elim hRight

/-- Disjoint-union model combination lemma: if `I₁ ⊨ T ∪ A₁` and `I₂ ⊨ T ∪ A₂`
    over disjoint individual signatures separated by `inLeft`, then
    `I₁ ⊔ I₂ ⊨ T ∪ A₁ ∪ A₂`. -/
theorem models_disjointUnion {T A₁ A₂ : Ontology} {inLeft : IndName → Bool}
    {I₁ I₂ : Interpretation}
    (hT_iso : ∀ ax ∈ T, ax.isIsolated ∧ ax.isTBoxRBox)
    (hA₁_iso : ∀ ax ∈ A₁, ax.isIsolated ∧ ax.aboxIndsSatisfy (fun a => inLeft a = true))
    (hA₂_iso : ∀ ax ∈ A₂, ax.isIsolated ∧ ax.aboxIndsSatisfy (fun a => inLeft a = false))
    (hM₁ : Models I₁ (T ++ A₁))
    (hM₂ : Models I₂ (T ++ A₂)) :
    Models (disjointUnion I₁ I₂ inLeft) (T ++ (A₁ ++ A₂)) := by
  have ⟨hT₁, hA₁⟩ := models_append.mp hM₁
  have ⟨hT₂, hA₂⟩ := models_append.mp hM₂
  refine models_append.mpr ⟨?_, models_append.mpr ⟨?_, ?_⟩⟩
  · intro ax hax
    rcases hT_iso ax hax with ⟨hIso, hTR⟩
    exact satisfies_tbox_disjointUnion hIso hTR (hT₁ ax hax) (hT₂ ax hax)
  · intro ax hax
    rcases hA₁_iso ax hax with ⟨hIso, hL⟩
    exact satisfies_abox_left_disjointUnion hIso hL (hA₁ ax hax)
  · intro ax hax
    rcases hA₂_iso ax hax with ⟨hIso, hR⟩
    exact satisfies_abox_right_disjointUnion hIso hR (hA₂ ax hax)

/-! ## Theorem 1: Disjoint-Union Component Isolation -/

/-- **Theorem 1 (Disjoint-Union Component Isolation):**
    Let `T` be a component-isolated TBox/RBox, `O_old = T ++ (A_old_aff ++ A_rest)`
    be consistent, and `O_new = T ++ (A_aff ++ A_rest)` with `inLeft` separating
    the affected components `K_Δ` (`inLeft a = true`) from the complement
    (`inLeft b = false`). Then:
    1. `Consistent O_new ↔ Consistent (T ++ A_aff)`;
    2. For every `a` with `inLeft a = true` and isolated concept `C`,
       `Entails O_new (C(a)) ↔ Entails (T ++ A_aff) (C(a))`;
    3. For every `b` with `inLeft b = false` and isolated concept `C`
       (assuming `Consistent O_new`),
       `Entails O_new (C(b)) ↔ Entails O_old (C(b))`. -/
theorem disjoint_union_isolation {T A_old_aff A_aff A_rest : Ontology}
    {inLeft : IndName → Bool}
    (hT_iso : ∀ ax ∈ T, ax.isIsolated ∧ ax.isTBoxRBox)
    (hOldAff : ∀ ax ∈ A_old_aff, ax.isIsolated ∧ ax.aboxIndsSatisfy (fun a => inLeft a = true))
    (hNewAff : ∀ ax ∈ A_aff, ax.isIsolated ∧ ax.aboxIndsSatisfy (fun a => inLeft a = true))
    (hRest : ∀ ax ∈ A_rest, ax.isIsolated ∧ ax.aboxIndsSatisfy (fun a => inLeft a = false))
    (hOldCons : Consistent (T ++ (A_old_aff ++ A_rest))) :
    -- (1) Consistency equivalence
    (Consistent (T ++ (A_aff ++ A_rest)) ↔ Consistent (T ++ A_aff)) ∧
    -- (2) Affected-component exactness
    (∀ (a : IndName) (C : Concept), inLeft a = true → C.isIsolated →
      (Entails (T ++ (A_aff ++ A_rest)) (.classAssertion C a) ↔
       Entails (T ++ A_aff) (.classAssertion C a))) ∧
    -- (3) Unaffected-component invariance (when O_new is consistent)
    (Consistent (T ++ (A_aff ++ A_rest)) →
      ∀ (b : IndName) (C : Concept), inLeft b = false → C.isIsolated →
        (Entails (T ++ (A_aff ++ A_rest)) (.classAssertion C b) ↔
         Entails (T ++ (A_old_aff ++ A_rest)) (.classAssertion C b))) := by
  rcases hOldCons with ⟨I_old, hM_old⟩
  have hM_rest : Models I_old (T ++ A_rest) := by
    have ⟨hT, hA⟩ := models_append.mp hM_old
    exact models_append.mpr ⟨hT, (models_append.mp hA).2⟩
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Consistency
    constructor
    · rintro ⟨I, hI⟩
      have ⟨hT, hA⟩ := models_append.mp hI
      exact ⟨I, models_append.mpr ⟨hT, (models_append.mp hA).1⟩⟩
    · rintro ⟨I_loc, hI_loc⟩
      exact ⟨disjointUnion I_loc I_old inLeft,
             models_disjointUnion hT_iso hNewAff hRest hI_loc hM_rest⟩
  · -- (2) Affected component exactness
    intro a C ha hC
    constructor
    · intro hEnt I_loc hI_loc
      have hU := models_disjointUnion hT_iso hNewAff hRest hI_loc hM_rest
      have hsat := hEnt (disjointUnion I_loc I_old inLeft) hU
      simp only [Satisfies, disjointUnion, ha, ite_true] at hsat
      exact (evalConcept_disjointUnion (I₁ := I_loc) (I₂ := I_old) (inLeft := inLeft) hC).1
        (I_loc.interpI a) |>.mp hsat
    · intro hEnt I hI
      have ⟨hT, hA⟩ := models_append.mp hI
      exact hEnt I (models_append.mpr ⟨hT, (models_append.mp hA).1⟩)
  · -- (3) Unaffected component invariance
    rintro ⟨I_new, hM_new⟩ b C hb hC
    have hM_new_aff : Models I_new (T ++ A_aff) := by
      have ⟨hT, hA⟩ := models_append.mp hM_new
      exact models_append.mpr ⟨hT, (models_append.mp hA).1⟩
    have hM_old_aff : Models I_old (T ++ A_old_aff) := by
      have ⟨hT, hA⟩ := models_append.mp hM_old
      exact models_append.mpr ⟨hT, (models_append.mp hA).1⟩
    constructor
    · intro hEnt I hI_old
      have hI_rest : Models I (T ++ A_rest) := by
        have ⟨hT, hA⟩ := models_append.mp hI_old
        exact models_append.mpr ⟨hT, (models_append.mp hA).2⟩
      have hU := models_disjointUnion hT_iso hNewAff hRest hM_new_aff hI_rest
      have hsat := hEnt (disjointUnion I_new I inLeft) hU
      simp only [Satisfies, disjointUnion, hb, Bool.false_eq_true, ite_false] at hsat
      exact (evalConcept_disjointUnion (I₁ := I_new) (I₂ := I) (inLeft := inLeft) hC).2
        (I.interpI b) |>.mp hsat
    · intro hEnt I hI_new
      have hI_rest : Models I (T ++ A_rest) := by
        have ⟨hT, hA⟩ := models_append.mp hI_new
        exact models_append.mpr ⟨hT, (models_append.mp hA).2⟩
      have hU := models_disjointUnion hT_iso hOldAff hRest hM_old_aff hI_rest
      have hsat := hEnt (disjointUnion I_old I inLeft) hU
      simp only [Satisfies, disjointUnion, hb, Bool.false_eq_true, ite_false] at hsat
      exact (evalConcept_disjointUnion (I₁ := I_old) (I₂ := I) (inLeft := inLeft) hC).2
        (I.interpI b) |>.mp hsat

end SroiqProofs
