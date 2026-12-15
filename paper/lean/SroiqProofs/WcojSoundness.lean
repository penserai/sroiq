import SroiqProofs.Semantics

/-!
# Theorem 4: RoleQueryIndex Sandwich Soundness & Leapfrog Triejoin Exactness

Formalizes both halves of Section 6 (`crates/sroiq-tableau/src/services/role_queries.rs`
and `crates/sroiq-tableau/src/services/wcoj.rs`):

1. **Theorem 3a (Two-Sided Role Query Sandwich):**
   If `lower ⊆ exact ⊆ upper` (where `lower` is the asserted RBox-DFA closure
   and `upper` is extracted from a single consistent saturated model `I₀ ⊨ O`),
   then deciding `o ∈ exact` via early accept on `lower`, early reject outside
   `upper`, and tableau probing ONLY on `upper \ lower` is 100% sound and complete.
   We also prove the model-theoretic upper-bound inclusion: for any model
   `I₀ ⊨ O`, `Entails O (r(a, b)) → I₀.evalRole r (I₀.interpI a) (I₀.interpI b)`.
2. **Theorem 3b (Leapfrog Triejoin Multi-Way Sorted Intersection & Cyclic Join Exactness):**
   Formalizes strictly ascending sorted lists (`StrictlySorted`), `seek` (advance
   to the first element `≥ target`), two-way and multi-way `leapfrogIntersect`,
   and proves:
   - `leapfrogIntersect_mem`: `x ∈ leapfrogIntersect ls ↔ ∀ s ∈ ls, x ∈ s`;
   - `leapfrogIntersect_sorted`: `StrictlySorted (leapfrogIntersect ls)`;
   - `wcoj_triangle_exact`: variable-at-a-time Leapfrog Triejoin evaluation of a
     cyclic triangle BGP `R(x, y) ∧ S(y, z) ∧ T(x, z)` computes the exact set
     of answer triples.
-/

namespace SroiqProofs

/-! ## Part 1: RoleQueryIndex Sandwich Soundness (Theorem 3a) -/

/-- Single-consistent-model upper bound: any entailed role assertion `O ⊨ r(a, b)`
    MUST hold in every consistent model `I₀ ⊨ O` (so any pair absent from `I₀`
    is soundly pruned without invoking the tableau). -/
theorem base_model_role_upper_bound {O : Ontology} {I₀ : Interpretation}
    (hM : Models I₀ O) {r : RoleExpr} {a b : IndName}
    (hEnt : Entails O (.roleAssertion r a b)) :
    I₀.evalRole r (I₀.interpI a) (I₀.interpI b) :=
  hEnt I₀ hM

/-- Asserted RBox closure lower bound: if `O` directly asserts `r(a, b)` (or any
    RBox-entailed derivation of `r(a, b)`), then `O ⊨ r(a, b)`. -/
theorem asserted_role_lower_bound {O : Ontology} {r : RoleExpr} {a b : IndName}
    (hMem : Axiom.roleAssertion r a b ∈ O) :
    Entails O (.roleAssertion r a b) :=
  fun _ hI => hI _ hMem

/-- Two-sided sandwich query evaluation (`role_queries.rs` `fast_is_related` and
    `fast_object_property_values`): accept immediately on `lower`, reject
    immediately outside `upper`, and invoke the exact oracle `probe` ONLY on
    candidates in `upper \ lower`. -/
def sandwichEval (lower upper probe : IndName → Prop) (o : IndName) : Prop :=
  lower o ∨ (upper o ∧ ¬ lower o ∧ probe o)

/-- **Theorem 3a (RoleQueryIndex Sandwich Exactness):**
    Whenever `lower ⊆ exact ⊆ upper` and `probe` agrees with `exact` on
    `upper \ lower`, `sandwichEval lower upper probe` is logically equivalent
    to `exact`, and invokes `probe` exclusively on `upper \ lower`. -/
theorem role_sandwich_exact {lower exact upper probe : IndName → Prop}
    (hLo : ∀ o, lower o → exact o)
    (hHi : ∀ o, exact o → upper o)
    (hProbe : ∀ o, upper o → ¬ lower o → (probe o ↔ exact o)) :
    ∀ o, sandwichEval lower upper probe o ↔ exact o := by
  intro o
  unfold sandwichEval
  constructor
  · rintro (hl | ⟨hu, hnl, hp⟩)
    · exact hLo o hl
    · exact (hProbe o hu hnl).mp hp
  · intro hex
    by_cases hl : lower o
    · exact Or.inl hl
    · exact Or.inr ⟨hHi o hex, hl, (hProbe o (hHi o hex) hl).mpr hex⟩

/-! ## Part 2: Leapfrog Triejoin Exactness (Theorem 3b) -/

/-- Strictly ascending `Nat` list (matching sorted deduplicated `IndividualName` slices). -/
def StrictlySorted : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ StrictlySorted (b :: rest)

theorem strictlySorted_tail {a : Nat} {xs : List Nat}
    (h : StrictlySorted (a :: xs)) : StrictlySorted xs := by
  cases xs with
  | nil => trivial
  | cons b rest => exact h.2

theorem strictlySorted_head_lt_mem :
    ∀ {a : Nat} {xs : List Nat}, StrictlySorted (a :: xs) → ∀ x ∈ xs, a < x
  | _, [], _, _, h => nomatch h
  | a, b :: rest, ⟨hab, hrest⟩, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hab
      · exact Nat.lt_trans hab (strictlySorted_head_lt_mem hrest x hx')

theorem strictlySorted_not_mem_of_lt {a : Nat} {xs : List Nat}
    (h : StrictlySorted (a :: xs)) {t : Nat} (hlt : t < a) : t ∉ a :: xs := by
  intro hmem
  rcases List.mem_cons.mp hmem with rfl | hx
  · exact Nat.lt_irrefl _ hlt
  · have := strictlySorted_head_lt_mem h t hx
    omega

/-- `seek target xs` advances a sorted list past all elements `< target`
    (the exact functional specification of `SliceIter::seek` in `wcoj.rs`). -/
def seek (target : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x < target then seek target xs else x :: xs

theorem seek_strictlySorted (target : Nat) :
    ∀ {xs : List Nat}, StrictlySorted xs → StrictlySorted (seek target xs)
  | [], _ => trivial
  | x :: xs, h => by
      simp only [seek]
      split
      · exact seek_strictlySorted target (strictlySorted_tail h)
      · exact h

theorem seek_mem_iff (target : Nat) :
    ∀ {xs : List Nat}, StrictlySorted xs →
      ∀ y, y ∈ seek target xs ↔ y ∈ xs ∧ target ≤ y
  | [], _, y => by simp [seek]
  | x :: xs, h, y => by
      simp only [seek]
      split
      · rename_i hlt
        rw [seek_mem_iff target (strictlySorted_tail h) y]
        constructor
        · rintro ⟨hy, hge⟩
          exact ⟨List.mem_cons_of_mem x hy, hge⟩
        · rintro ⟨hy, hge⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · omega
          · exact ⟨hy', hge⟩
      · rename_i hnotlt
        constructor
        · intro hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact ⟨by simp, by omega⟩
          · have hxy := strictlySorted_head_lt_mem h y hy'
            exact ⟨List.mem_cons_of_mem x hy', by omega⟩
        · rintro ⟨hy, _⟩
          exact hy

/-- Length never increases under `seek`. -/
theorem seek_length_le (target : Nat) :
    ∀ (xs : List Nat), (seek target xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      simp only [seek]
      split
      · have := seek_length_le target xs
        simp only [List.length_cons]
        omega
      · exact Nat.le_refl _

/-- Two-way Leapfrog intersection using `seek` (advance the smaller cursor via `seek`
    to the larger cursor's key, emitting on equality). -/
def leapfrog2 : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys =>
      if x < y then
        leapfrog2 (seek y xs) (y :: ys)
      else if y < x then
        leapfrog2 (x :: xs) (seek x ys)
      else
        x :: leapfrog2 xs ys
termination_by a b => a.length + b.length
decreasing_by
  · have := seek_length_le y xs; simp only [List.length_cons]; omega
  · have := seek_length_le x ys; simp only [List.length_cons]; omega
  · simp only [List.length_cons]; omega

theorem leapfrog2_mem_iff :
    ∀ (a b : List Nat), StrictlySorted a → StrictlySorted b →
      ∀ z, z ∈ leapfrog2 a b ↔ z ∈ a ∧ z ∈ b
  | [], _, _, _, z => by simp [leapfrog2]
  | _ :: _, [], _, _, z => by simp [leapfrog2]
  | x :: xs, y :: ys, ha, hb, z => by
      rw [leapfrog2]
      by_cases hlt : x < y
      · simp only [hlt, ↓reduceIte]
        have ih := leapfrog2_mem_iff (seek y xs) (y :: ys)
          (seek_strictlySorted y (strictlySorted_tail ha)) hb z
        rw [ih, seek_mem_iff y (strictlySorted_tail ha) z]
        constructor
        · rintro ⟨⟨hzxs, _⟩, hzb⟩
          exact ⟨List.mem_cons_of_mem x hzxs, hzb⟩
        · rintro ⟨hza, hzb⟩
          have hzy : y ≤ z := by
            rcases List.mem_cons.mp hzb with rfl | hzys
            · exact Nat.le_refl _
            · exact Nat.le_of_lt (strictlySorted_head_lt_mem hb z hzys)
          rcases List.mem_cons.mp hza with rfl | hzxs
          · omega
          · exact ⟨⟨hzxs, hzy⟩, hzb⟩
      · by_cases hgt : y < x
        · simp only [hlt, hgt, ↓reduceIte]
          have ih := leapfrog2_mem_iff (x :: xs) (seek x ys)
            ha (seek_strictlySorted x (strictlySorted_tail hb)) z
          rw [ih, seek_mem_iff x (strictlySorted_tail hb) z]
          constructor
          · rintro ⟨hza, ⟨hzys, _⟩⟩
            exact ⟨hza, List.mem_cons_of_mem y hzys⟩
          · rintro ⟨hza, hzb⟩
            have hzx : x ≤ z := by
              rcases List.mem_cons.mp hza with rfl | hzxs
              · exact Nat.le_refl _
              · exact Nat.le_of_lt (strictlySorted_head_lt_mem ha z hzxs)
            rcases List.mem_cons.mp hzb with rfl | hzys
            · omega
            · exact ⟨hza, ⟨hzys, hzx⟩⟩
        · have heq : x = y := by omega
          subst heq
          simp only [Nat.lt_irrefl, ↓reduceIte, List.mem_cons]
          have ih := leapfrog2_mem_iff xs ys (strictlySorted_tail ha) (strictlySorted_tail hb) z
          rw [ih]
          constructor
          · rintro (rfl | ⟨hzxs, hzys⟩)
            · exact ⟨Or.inl rfl, Or.inl rfl⟩
            · exact ⟨Or.inr hzxs, Or.inr hzys⟩
          · rintro ⟨rfl | hzxs, heq2 | hzys⟩
            · exact Or.inl rfl
            · exact Or.inl rfl
            · exact Or.inl heq2
            · exact Or.inr ⟨hzxs, hzys⟩
termination_by a b => a.length + b.length
decreasing_by
  · have := seek_length_le y xs; simp only [List.length_cons]; omega
  · have := seek_length_le x ys; simp only [List.length_cons]; omega
  · simp only [List.length_cons]; omega

theorem leapfrog2_strictlySorted :
    ∀ (a b : List Nat), StrictlySorted a → StrictlySorted b →
      StrictlySorted (leapfrog2 a b)
  | [], _, _, _ => by simp [leapfrog2, StrictlySorted]
  | _ :: _, [], _, _ => by simp [leapfrog2, StrictlySorted]
  | x :: xs, y :: ys, ha, hb => by
      rw [leapfrog2]
      by_cases hlt : x < y
      · simp only [hlt, ↓reduceIte]
        exact leapfrog2_strictlySorted (seek y xs) (y :: ys)
          (seek_strictlySorted y (strictlySorted_tail ha)) hb
      · by_cases hgt : y < x
        · simp only [hlt, hgt, ↓reduceIte]
          exact leapfrog2_strictlySorted (x :: xs) (seek x ys)
            ha (seek_strictlySorted x (strictlySorted_tail hb))
        · have heq : x = y := by omega
          subst heq
          simp only [Nat.lt_irrefl, ↓reduceIte]
          have htail := leapfrog2_strictlySorted xs ys
            (strictlySorted_tail ha) (strictlySorted_tail hb)
          cases hres : leapfrog2 xs ys with
          | nil => trivial
          | cons w ws =>
              rw [hres] at htail
              refine ⟨?_, htail⟩
              have hw : w ∈ leapfrog2 xs ys := by rw [hres]; simp
              have hw_xs : w ∈ xs := ((leapfrog2_mem_iff xs ys
                (strictlySorted_tail ha) (strictlySorted_tail hb) w).mp hw).1
              exact strictlySorted_head_lt_mem ha w hw_xs
termination_by a b => a.length + b.length
decreasing_by
  · have := seek_length_le y xs; simp only [List.length_cons]; omega
  · have := seek_length_le x ys; simp only [List.length_cons]; omega
  · simp only [List.length_cons]; omega

/-- Multi-way Leapfrog intersection over a non-empty list of sorted iterators. -/
def leapfrogIntersect : List (List Nat) → List Nat
  | [] => []
  | [s] => s
  | s :: rest => leapfrog2 s (leapfrogIntersect rest)

/-- **Theorem 3b (Leapfrog Intersection Exactness & Strict Order):**
    For any non-empty family `ls` of strictly sorted lists, `leapfrogIntersect ls`
    is strictly sorted and contains `z` iff `z` belongs to EVERY list in `ls`. -/
theorem leapfrogIntersect_strictlySorted :
    ∀ (ls : List (List Nat)), (∀ s ∈ ls, StrictlySorted s) →
      StrictlySorted (leapfrogIntersect ls)
  | [], _ => trivial
  | [s], hs => hs s (by simp)
  | s₁ :: s₂ :: rest, hs =>
      leapfrog2_strictlySorted s₁ (leapfrogIntersect (s₂ :: rest))
        (hs s₁ (by simp))
        (leapfrogIntersect_strictlySorted (s₂ :: rest) (fun s h => hs s (List.mem_cons_of_mem _ h)))

theorem leapfrogIntersect_mem_iff :
    ∀ (ls : List (List Nat)), ls ≠ [] → (∀ s ∈ ls, StrictlySorted s) →
      ∀ z, z ∈ leapfrogIntersect ls ↔ ∀ s ∈ ls, z ∈ s
  | [], hne, _, _ => False.elim (hne rfl)
  | [s], _, _, z => by simp [leapfrogIntersect]
  | s₁ :: s₂ :: rest, _, hs, z => by
      simp only [leapfrogIntersect]
      have hss1 := hs s₁ (by simp)
      have hss_rest := leapfrogIntersect_strictlySorted (s₂ :: rest)
        (fun s h => hs s (List.mem_cons_of_mem _ h))
      rw [leapfrog2_mem_iff s₁ (leapfrogIntersect (s₂ :: rest)) hss1 hss_rest z]
      rw [leapfrogIntersect_mem_iff (s₂ :: rest) (by simp)
        (fun s h => hs s (List.mem_cons_of_mem _ h)) z]
      constructor
      · rintro ⟨h1, hrest⟩ s hs_mem
        rcases List.mem_cons.mp hs_mem with rfl | h'
        · exact h1
        · exact hrest s h'
      · intro hall
        exact ⟨hall s₁ (by simp), fun s h => hall s (List.mem_cons_of_mem _ h)⟩

/-- **Corollary (Cyclic Triangle WCOJ Exactness — `LUBM-Q9` / `wcoj.rs`):**
    Evaluating the 3-way cyclic triangle BGP `D_x(x) ∧ D_y(y) ∧ D_z(z) ∧
    R(x, y) ∧ S(y, z) ∧ T(x, z)` variable-at-a-time by intersecting
    `[D_y, adjR(x)]` for `y` and `[D_z, adjS(y), adjT(x)]` for `z` via
    `leapfrogIntersect` produces the exact set of answer triples. -/
def evalTriangleWcoj
    (Dx Dy Dz : List Nat)
    (adjR adjS adjT : Nat → List Nat) : List (Nat × Nat × Nat) :=
  Dx.flatMap fun x =>
    (leapfrogIntersect [Dy, adjR x]).flatMap fun y =>
      (leapfrogIntersect [Dz, adjS y, adjT x]).map fun z => (x, y, z)

theorem wcoj_triangle_exact
    {Dx Dy Dz : List Nat}
    {adjR adjS adjT : Nat → List Nat}
    (hDy : StrictlySorted Dy) (hDz : StrictlySorted Dz)
    (hR : ∀ x, StrictlySorted (adjR x))
    (hS : ∀ y, StrictlySorted (adjS y))
    (hT : ∀ x, StrictlySorted (adjT x)) :
    ∀ x y z, (x, y, z) ∈ evalTriangleWcoj Dx Dy Dz adjR adjS adjT ↔
      x ∈ Dx ∧ y ∈ Dy ∧ z ∈ Dz ∧ y ∈ adjR x ∧ z ∈ adjS y ∧ z ∈ adjT x := by
  intro x y z
  unfold evalTriangleWcoj
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨x', hx', y', hy', z', hz', heq⟩
    cases heq
    have hy_all := (leapfrogIntersect_mem_iff [Dy, adjR x] (by simp)
      (by intro s hs; rcases List.mem_cons.mp hs with rfl | hs'
          · exact hDy
          · rcases List.mem_cons.mp hs' with rfl | hnil
            · exact hR x
            · exact nomatch hnil) y).mp hy'
    have hz_all := (leapfrogIntersect_mem_iff [Dz, adjS y, adjT x] (by simp)
      (by intro s hs; rcases List.mem_cons.mp hs with rfl | hs'
          · exact hDz
          · rcases List.mem_cons.mp hs' with rfl | hs''
            · exact hS y
            · rcases List.mem_cons.mp hs'' with rfl | hnil
              · exact hT x
              · exact nomatch hnil) z).mp hz'
    exact ⟨hx', hy_all Dy (by simp), hz_all Dz (by simp),
           hy_all (adjR x) (by simp), hz_all (adjS y) (by simp), hz_all (adjT x) (by simp)⟩
  · rintro ⟨hx, hy, hz, hxy, hyz, hxz⟩
    refine ⟨x, hx, y, ?_, z, ?_, rfl⟩
    · rw [leapfrogIntersect_mem_iff [Dy, adjR x] (by simp)
        (by intro s hs; rcases List.mem_cons.mp hs with rfl | hs'
            · exact hDy
            · rcases List.mem_cons.mp hs' with rfl | hnil
              · exact hR x
              · exact nomatch hnil)]
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact hy
      · rcases List.mem_cons.mp hs' with rfl | hnil
        · exact hxy
        · exact nomatch hnil
    · rw [leapfrogIntersect_mem_iff [Dz, adjS y, adjT x] (by simp)
        (by intro s hs; rcases List.mem_cons.mp hs with rfl | hs'
            · exact hDz
            · rcases List.mem_cons.mp hs' with rfl | hs''
              · exact hS y
              · rcases List.mem_cons.mp hs'' with rfl | hnil
                · exact hT x
                · exact nomatch hnil)]
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact hz
      · rcases List.mem_cons.mp hs' with rfl | hs''
        · exact hyz
        · rcases List.mem_cons.mp hs'' with rfl | hnil
          · exact hxz
          · exact nomatch hnil

end SroiqProofs
