import SroiqProofs.Semantics

/-!
# Proposition 1: Source-Certified Finite Countermodel Soundness

Formalizes Proposition 1 of the paper:
1. Any model `I` of the unnormalized source ontology `O` that refutes a
   subsumption `C ⊑ D`, class assertion `C(a)`, or role assertion `r(a, b)`
   soundly certifies non-entailment (`¬ Entails O α`), independently of any
   CNF translation, normalization, or heuristic proposer.
2. The `Fin k` boolean decision procedure used by `export_countermodel_lean4`
   (`certificates.rs`) is formally sound and complete with respect to the
   model-theoretic semantics `Interpretation.evalConcept` and `Satisfies`.
-/

namespace SroiqProofs

/-! ## Part 1: Model-Theoretic Soundness Isolation (Proposition 1) -/

theorem countermodel_certifies_consistency {O : Ontology} {I : Interpretation}
    (hM : Models I O) : Consistent O :=
  ⟨I, hM⟩

theorem countermodel_refutes_subsumption {O : Ontology} {I : Interpretation}
    {C D : Concept} (hM : Models I O)
    (hw : ∃ d : I.Dom, I.evalConcept C d ∧ ¬ I.evalConcept D d) :
    ¬ Entails O (.subClassOf C D) := by
  intro hEnt
  rcases hw with ⟨d, hC, hNotD⟩
  exact hNotD (hEnt I hM d hC)

theorem countermodel_refutes_class_assertion {O : Ontology} {I : Interpretation}
    {C : Concept} {a : IndName} (hM : Models I O)
    (hw : ¬ I.evalConcept C (I.interpI a)) :
    ¬ Entails O (.classAssertion C a) := by
  intro hEnt
  exact hw (hEnt I hM)

theorem countermodel_refutes_role_assertion {O : Ontology} {I : Interpretation}
    {r : RoleExpr} {a b : IndName} (hM : Models I O)
    (hw : ¬ I.evalRole r (I.interpI a) (I.interpI b)) :
    ¬ Entails O (.roleAssertion r a b) := by
  intro hEnt
  exact hw (hEnt I hM)

/-! ## Part 2: `Fin k` Boolean Evaluator Bridge (`export_countermodel_lean4`) -/

/-- Auxiliary finite-list cardinality lemma (pure `Init`): a duplicate-free list
    whose elements all belong to another list has length at most that list's length. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | a :: xs, ys, hnd, hsub => by
      have ha : a ∈ ys := hsub a (by simp)
      have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
      have ha_not_xs : a ∉ xs := (List.nodup_cons.mp hnd).1
      have hsub_erase : ∀ x ∈ xs, x ∈ ys.erase a := by
        intro x hx
        have hne : x ≠ a := fun h => ha_not_xs (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
      have ih := nodup_length_le_of_subset hnd_xs hsub_erase
      have herase_len : (ys.erase a).length + 1 = ys.length := by
        have hlen := List.length_erase_of_mem ha
        have hpos : 0 < ys.length := List.length_pos_of_mem ha
        omega
      simp only [List.length_cons]
      omega

/-- A computable finite interpretation over carrier `Fin k` (`k > 0`), matching
    the exact representation emitted by `sroiq::certificates::export_countermodel_lean4`. -/
structure FinInterpretation (k : Nat) (hk : 0 < k) where
  interpC : ConceptName → Fin k → Bool
  interpR : RoleName → Fin k → Fin k → Bool
  interpI : IndName → Fin k

def FinInterpretation.toInterpretation {k : Nat} {hk : 0 < k}
    (M : FinInterpretation k hk) : Interpretation where
  Dom := Fin k
  nonempty := ⟨⟨0, hk⟩⟩
  interpC c x := M.interpC c x = true
  interpR r x y := M.interpR r x y = true
  interpI a := M.interpI a

def evalRoleBool {k : Nat} {hk : 0 < k} (M : FinInterpretation k hk) :
    RoleExpr → Fin k → Fin k → Bool
  | .atomic r, x, y => M.interpR r x y
  | .inv r, x, y => M.interpR r y x
  | .top, _, _ => true

def evalRoleChainBool {k : Nat} {hk : 0 < k} (M : FinInterpretation k hk) :
    List RoleExpr → Fin k → Fin k → Bool
  | [], x, y => x == y
  | [r], x, y => evalRoleBool M r x y
  | r :: rs, x, z =>
      (List.finRange k).any fun y =>
        evalRoleBool M r x y && evalRoleChainBool M rs y z

def evalConceptBool {k : Nat} {hk : 0 < k} (M : FinInterpretation k hk) :
    Concept → Fin k → Bool
  | .top, _ => true
  | .bot, _ => false
  | .named c, x => M.interpC c x
  | .nominal a, x => x == M.interpI a
  | .not c, x => ! evalConceptBool M c x
  | .and c₁ c₂, x => evalConceptBool M c₁ x && evalConceptBool M c₂ x
  | .or c₁ c₂, x => evalConceptBool M c₁ x || evalConceptBool M c₂ x
  | .existsR r c, x =>
      (List.finRange k).any fun y => evalRoleBool M r x y && evalConceptBool M c y
  | .forallR r c, x =>
      (List.finRange k).all fun y => (! evalRoleBool M r x y) || evalConceptBool M c y
  | .hasSelf r, x => evalRoleBool M r x x
  | .atLeast n r c, x =>
      decide (((List.finRange k).filter fun y =>
        evalRoleBool M r x y && evalConceptBool M c y).length ≥ n)
  | .atMost n r c, x =>
      decide (((List.finRange k).filter fun y =>
        evalRoleBool M r x y && evalConceptBool M c y).length ≤ n)

def checkAxiomBool {k : Nat} {hk : 0 < k} (M : FinInterpretation k hk) :
    Axiom → Bool
  | .subClassOf c d =>
      (List.finRange k).all fun x => (! evalConceptBool M c x) || evalConceptBool M d x
  | .equivClasses c d =>
      (List.finRange k).all fun x => evalConceptBool M c x == evalConceptBool M d x
  | .disjointClasses c d =>
      (List.finRange k).all fun x => (! evalConceptBool M c x) || (! evalConceptBool M d x)
  | .subRole r s =>
      (List.finRange k).all fun x =>
        (List.finRange k).all fun y => (! evalRoleBool M r x y) || evalRoleBool M s x y
  | .roleChain rs s =>
      (List.finRange k).all fun x =>
        (List.finRange k).all fun y => (! evalRoleChainBool M rs x y) || evalRoleBool M s x y
  | .equivRoles r s =>
      (List.finRange k).all fun x =>
        (List.finRange k).all fun y => evalRoleBool M r x y == evalRoleBool M s x y
  | .disjointRoles r s =>
      (List.finRange k).all fun x =>
        (List.finRange k).all fun y => (! evalRoleBool M r x y) || (! evalRoleBool M s x y)
  | .inverseRoles r s =>
      (List.finRange k).all fun x =>
        (List.finRange k).all fun y => evalRoleBool M r x y == evalRoleBool M s y x
  | .domain r c =>
      (List.finRange k).all fun x =>
        (List.finRange k).all fun y => (! evalRoleBool M r x y) || evalConceptBool M c x
  | .range r c =>
      (List.finRange k).all fun x =>
        (List.finRange k).all fun y => (! evalRoleBool M r x y) || evalConceptBool M c y
  | .functional r =>
      (List.finRange k).all fun x =>
        (List.finRange k).all fun y =>
          (List.finRange k).all fun z =>
            (! (evalRoleBool M r x y && evalRoleBool M r x z)) || (y == z)
  | .inverseFunctional r =>
      (List.finRange k).all fun x =>
        (List.finRange k).all fun y =>
          (List.finRange k).all fun z =>
            (! (evalRoleBool M r x z && evalRoleBool M r y z)) || (x == y)
  | .reflexive r => (List.finRange k).all fun x => evalRoleBool M r x x
  | .irreflexive r => (List.finRange k).all fun x => ! evalRoleBool M r x x
  | .symmetric r =>
      (List.finRange k).all fun x =>
        (List.finRange k).all fun y => (! evalRoleBool M r x y) || evalRoleBool M r y x
  | .asymmetric r =>
      (List.finRange k).all fun x =>
        (List.finRange k).all fun y => (! evalRoleBool M r x y) || (! evalRoleBool M r y x)
  | .transitive r =>
      (List.finRange k).all fun x =>
        (List.finRange k).all fun y =>
          (List.finRange k).all fun z =>
            (! (evalRoleBool M r x y && evalRoleBool M r y z)) || evalRoleBool M r x z
  | .classAssertion c a => evalConceptBool M c (M.interpI a)
  | .roleAssertion r a b => evalRoleBool M r (M.interpI a) (M.interpI b)
  | .negRoleAssertion r a b => ! evalRoleBool M r (M.interpI a) (M.interpI b)
  | .sameIndividual a b => M.interpI a == M.interpI b
  | .differentIndividuals a b => M.interpI a != M.interpI b

def checkOntologyBool {k : Nat} {hk : 0 < k} (M : FinInterpretation k hk)
    (O : Ontology) : Bool :=
  O.all (checkAxiomBool M)

theorem evalRoleBool_iff {k : Nat} {hk : 0 < k} (M : FinInterpretation k hk)
    (r : RoleExpr) (x y : Fin k) :
    evalRoleBool M r x y = true ↔ M.toInterpretation.evalRole r x y := by
  cases r <;> simp [evalRoleBool, FinInterpretation.toInterpretation, Interpretation.evalRole]

theorem evalRoleChainBool_iff {k : Nat} {hk : 0 < k} (M : FinInterpretation k hk) :
    ∀ (rs : List RoleExpr) (x y : Fin k),
      evalRoleChainBool M rs x y = true ↔ M.toInterpretation.evalRoleChain rs x y
  | [], x, y => by
      simp [evalRoleChainBool, Interpretation.evalRoleChain]
      exact Iff.rfl
  | [r], x, y => by
      simpa [evalRoleChainBool, Interpretation.evalRoleChain] using evalRoleBool_iff M r x y
  | r :: r' :: rs, x, z => by
      simp only [evalRoleChainBool, Interpretation.evalRoleChain, List.any_eq_true,
        Bool.and_eq_true]
      constructor
      · rintro ⟨y, _, hr, hrest⟩
        exact ⟨y, (evalRoleBool_iff M r x y).mp hr,
          (evalRoleChainBool_iff M (r' :: rs) y z).mp hrest⟩
      · rintro ⟨y, hr, hrest⟩
        exact ⟨y, List.mem_finRange y, (evalRoleBool_iff M r x y).mpr hr,
          (evalRoleChainBool_iff M (r' :: rs) y z).mpr hrest⟩

theorem evalConceptBool_iff {k : Nat} {hk : 0 < k} (M : FinInterpretation k hk) :
    ∀ (c : Concept) (x : Fin k),
      evalConceptBool M c x = true ↔ M.toInterpretation.evalConcept c x
  | .top, _ => by simp [evalConceptBool, Interpretation.evalConcept]
  | .bot, _ => by simp [evalConceptBool, Interpretation.evalConcept]
  | .named c, x => by
      simp [evalConceptBool, Interpretation.evalConcept, FinInterpretation.toInterpretation]
  | .nominal a, x => by
      simp [evalConceptBool, Interpretation.evalConcept, FinInterpretation.toInterpretation]
  | .not c, x => by
      simp only [evalConceptBool, Interpretation.evalConcept, Bool.not_eq_true']
      have ih := evalConceptBool_iff M c x
      constructor
      · intro h htrue; exact Bool.false_ne_true (h.symm.trans (ih.mpr htrue))
      · intro hnot
        cases hb : evalConceptBool M c x
        · rfl
        · exact False.elim (hnot (ih.mp hb))
  | .and c₁ c₂, x => by
      simp only [evalConceptBool, Interpretation.evalConcept, Bool.and_eq_true]
      exact ⟨fun ⟨h1, h2⟩ => ⟨(evalConceptBool_iff M c₁ x).mp h1, (evalConceptBool_iff M c₂ x).mp h2⟩,
             fun ⟨h1, h2⟩ => ⟨(evalConceptBool_iff M c₁ x).mpr h1, (evalConceptBool_iff M c₂ x).mpr h2⟩⟩
  | .or c₁ c₂, x => by
      simp only [evalConceptBool, Interpretation.evalConcept, Bool.or_eq_true]
      exact ⟨fun h => h.elim (fun h1 => Or.inl ((evalConceptBool_iff M c₁ x).mp h1))
                             (fun h2 => Or.inr ((evalConceptBool_iff M c₂ x).mp h2)),
             fun h => h.elim (fun h1 => Or.inl ((evalConceptBool_iff M c₁ x).mpr h1))
                             (fun h2 => Or.inr ((evalConceptBool_iff M c₂ x).mpr h2))⟩
  | .existsR r c, x => by
      simp only [evalConceptBool, Interpretation.evalConcept, List.any_eq_true, Bool.and_eq_true]
      constructor
      · rintro ⟨y, _, hr, hc⟩
        exact ⟨y, (evalRoleBool_iff M r x y).mp hr, (evalConceptBool_iff M c y).mp hc⟩
      · rintro ⟨y, hr, hc⟩
        exact ⟨y, List.mem_finRange y, (evalRoleBool_iff M r x y).mpr hr,
          (evalConceptBool_iff M c y).mpr hc⟩
  | .forallR r c, x => by
      simp only [evalConceptBool, Interpretation.evalConcept, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true']
      constructor
      · intro h y hr
        rcases h y (List.mem_finRange y) with hnr | hc
        · exact False.elim (Bool.false_ne_true (hnr.symm.trans ((evalRoleBool_iff M r x y).mpr hr)))
        · exact (evalConceptBool_iff M c y).mp hc
      · intro h y _
        cases hr : evalRoleBool M r x y
        · exact Or.inl rfl
        · exact Or.inr ((evalConceptBool_iff M c y).mpr (h y ((evalRoleBool_iff M r x y).mp hr)))
  | .hasSelf r, x => by
      simpa [evalConceptBool, Interpretation.evalConcept] using evalRoleBool_iff M r x x
  | .atLeast n r c, x => by
      simp only [evalConceptBool, Interpretation.evalConcept, decide_eq_true_eq]
      let p : Fin k → Bool := fun y => evalRoleBool M r x y && evalConceptBool M c y
      let ws := (List.finRange k).filter p
      have hws_nd : ws.Nodup := (List.nodup_finRange k).filter p
      have hws_mem : ∀ y, y ∈ ws ↔ M.toInterpretation.evalRole r x y ∧ M.toInterpretation.evalConcept c y := by
        intro y
        simp only [ws, p, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true]
        exact ⟨fun ⟨hr, hc⟩ => ⟨(evalRoleBool_iff M r x y).mp hr, (evalConceptBool_iff M c y).mp hc⟩,
               fun ⟨hr, hc⟩ => ⟨(evalRoleBool_iff M r x y).mpr hr, (evalConceptBool_iff M c y).mpr hc⟩⟩
      constructor
      · intro hlen
        exact ⟨ws, hws_nd, hlen, fun y hy => (hws_mem y).mp hy⟩
      · rintro ⟨ys, hnd, hlen, hy_ok⟩
        have hsub : ∀ y ∈ (ys : List (Fin k)), y ∈ ws := fun y hy => (hws_mem y).mpr (hy_ok y hy)
        have hle := nodup_length_le_of_subset (α := Fin k) hnd hsub
        exact Nat.le_trans hlen hle
  | .atMost n r c, x => by
      simp only [evalConceptBool, Interpretation.evalConcept, decide_eq_true_eq]
      let p : Fin k → Bool := fun y => evalRoleBool M r x y && evalConceptBool M c y
      let ws := (List.finRange k).filter p
      have hws_nd : ws.Nodup := (List.nodup_finRange k).filter p
      have hws_mem : ∀ y, y ∈ ws ↔ M.toInterpretation.evalRole r x y ∧ M.toInterpretation.evalConcept c y := by
        intro y
        simp only [ws, p, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true]
        exact ⟨fun ⟨hr, hc⟩ => ⟨(evalRoleBool_iff M r x y).mp hr, (evalConceptBool_iff M c y).mp hc⟩,
               fun ⟨hr, hc⟩ => ⟨(evalRoleBool_iff M r x y).mpr hr, (evalConceptBool_iff M c y).mpr hc⟩⟩
      constructor
      · intro hle ys hnd hy_ok
        have hsub : ∀ y ∈ (ys : List (Fin k)), y ∈ ws := fun y hy => (hws_mem y).mpr (hy_ok y hy)
        have hys_le := nodup_length_le_of_subset (α := Fin k) hnd hsub
        exact Nat.le_trans hys_le hle
      · intro hmax
        exact hmax ws hws_nd (fun y hy => (hws_mem y).mp hy)

theorem checkAxiomBool_sound {k : Nat} {hk : 0 < k} (M : FinInterpretation k hk)
    (ax : Axiom) (h : checkAxiomBool M ax = true) :
    Satisfies M.toInterpretation ax := by
  cases ax with
  | subClassOf c d =>
      intro x hc
      simp only [checkAxiomBool, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      rcases h x (List.mem_finRange x) with hnc | hd
      · exact False.elim (Bool.false_ne_true (hnc.symm.trans ((evalConceptBool_iff M c x).mpr hc)))
      · exact (evalConceptBool_iff M d x).mp hd
  | equivClasses c d =>
      intro x
      simp only [checkAxiomBool, List.all_eq_true, beq_iff_eq] at h
      have hx := h x (List.mem_finRange x)
      rw [← evalConceptBool_iff M c x, ← evalConceptBool_iff M d x, hx]
  | disjointClasses c d =>
      intro x hc hd
      simp only [checkAxiomBool, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      rcases h x (List.mem_finRange x) with hnc | hnd
      · exact Bool.false_ne_true (hnc.symm.trans ((evalConceptBool_iff M c x).mpr hc))
      · exact Bool.false_ne_true (hnd.symm.trans ((evalConceptBool_iff M d x).mpr hd))
  | subRole r s =>
      intro x y hr
      simp only [checkAxiomBool, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      rcases h x (List.mem_finRange x) y (List.mem_finRange y) with hnr | hs
      · exact False.elim (Bool.false_ne_true (hnr.symm.trans ((evalRoleBool_iff M r x y).mpr hr)))
      · exact (evalRoleBool_iff M s x y).mp hs
  | roleChain rs s =>
      intro x y hrs
      simp only [checkAxiomBool, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      rcases h x (List.mem_finRange x) y (List.mem_finRange y) with hnrs | hs
      · exact False.elim (Bool.false_ne_true (hnrs.symm.trans ((evalRoleChainBool_iff M rs x y).mpr hrs)))
      · exact (evalRoleBool_iff M s x y).mp hs
  | equivRoles r s =>
      intro x y
      simp only [checkAxiomBool, List.all_eq_true, beq_iff_eq] at h
      have hxy := h x (List.mem_finRange x) y (List.mem_finRange y)
      rw [← evalRoleBool_iff M r x y, ← evalRoleBool_iff M s x y, hxy]
  | disjointRoles r s =>
      intro x y hr hs
      simp only [checkAxiomBool, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      rcases h x (List.mem_finRange x) y (List.mem_finRange y) with hnr | hns
      · exact Bool.false_ne_true (hnr.symm.trans ((evalRoleBool_iff M r x y).mpr hr))
      · exact Bool.false_ne_true (hns.symm.trans ((evalRoleBool_iff M s x y).mpr hs))
  | inverseRoles r s =>
      intro x y
      simp only [checkAxiomBool, List.all_eq_true, beq_iff_eq] at h
      have hxy := h x (List.mem_finRange x) y (List.mem_finRange y)
      rw [← evalRoleBool_iff M r x y, ← evalRoleBool_iff M s y x, hxy]
  | domain r c =>
      intro x y hr
      simp only [checkAxiomBool, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      rcases h x (List.mem_finRange x) y (List.mem_finRange y) with hnr | hc
      · exact False.elim (Bool.false_ne_true (hnr.symm.trans ((evalRoleBool_iff M r x y).mpr hr)))
      · exact (evalConceptBool_iff M c x).mp hc
  | range r c =>
      intro x y hr
      simp only [checkAxiomBool, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      rcases h x (List.mem_finRange x) y (List.mem_finRange y) with hnr | hc
      · exact False.elim (Bool.false_ne_true (hnr.symm.trans ((evalRoleBool_iff M r x y).mpr hr)))
      · exact (evalConceptBool_iff M c y).mp hc
  | functional r =>
      intro x y z hxy hxz
      simp only [checkAxiomBool, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, beq_iff_eq] at h
      rcases h x (List.mem_finRange x) y (List.mem_finRange y) z (List.mem_finRange z) with (h1 | h2) | heq
      · exact False.elim (Bool.false_ne_true (h1.symm.trans ((evalRoleBool_iff M r x y).mpr hxy)))
      · exact False.elim (Bool.false_ne_true (h2.symm.trans ((evalRoleBool_iff M r x z).mpr hxz)))
      · exact heq
  | inverseFunctional r =>
      intro x y z hxz hyz
      simp only [checkAxiomBool, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, beq_iff_eq] at h
      rcases h x (List.mem_finRange x) y (List.mem_finRange y) z (List.mem_finRange z) with (h1 | h2) | heq
      · exact False.elim (Bool.false_ne_true (h1.symm.trans ((evalRoleBool_iff M r x z).mpr hxz)))
      · exact False.elim (Bool.false_ne_true (h2.symm.trans ((evalRoleBool_iff M r y z).mpr hyz)))
      · exact heq
  | reflexive r =>
      intro x
      simp only [checkAxiomBool, List.all_eq_true] at h
      exact (evalRoleBool_iff M r x x).mp (h x (List.mem_finRange x))
  | irreflexive r =>
      intro x hxx
      simp only [checkAxiomBool, List.all_eq_true, Bool.not_eq_true'] at h
      exact Bool.false_ne_true ((h x (List.mem_finRange x)).symm.trans ((evalRoleBool_iff M r x x).mpr hxx))
  | symmetric r =>
      intro x y hxy
      simp only [checkAxiomBool, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      rcases h x (List.mem_finRange x) y (List.mem_finRange y) with hn | hyx
      · exact False.elim (Bool.false_ne_true (hn.symm.trans ((evalRoleBool_iff M r x y).mpr hxy)))
      · exact (evalRoleBool_iff M r y x).mp hyx
  | asymmetric r =>
      intro x y hxy hyx
      simp only [checkAxiomBool, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      rcases h x (List.mem_finRange x) y (List.mem_finRange y) with h1 | h2
      · exact Bool.false_ne_true (h1.symm.trans ((evalRoleBool_iff M r x y).mpr hxy))
      · exact Bool.false_ne_true (h2.symm.trans ((evalRoleBool_iff M r y x).mpr hyx))
  | transitive r =>
      intro x y z hxy hyz
      simp only [checkAxiomBool, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff] at h
      rcases h x (List.mem_finRange x) y (List.mem_finRange y) z (List.mem_finRange z) with (h1 | h2) | hxz
      · exact False.elim (Bool.false_ne_true (h1.symm.trans ((evalRoleBool_iff M r x y).mpr hxy)))
      · exact False.elim (Bool.false_ne_true (h2.symm.trans ((evalRoleBool_iff M r y z).mpr hyz)))
      · exact (evalRoleBool_iff M r x z).mp hxz
  | classAssertion c a =>
      exact (evalConceptBool_iff M c (M.interpI a)).mp h
  | roleAssertion r a b =>
      exact (evalRoleBool_iff M r (M.interpI a) (M.interpI b)).mp h
  | negRoleAssertion r a b =>
      intro hr
      simp only [checkAxiomBool, Bool.not_eq_true'] at h
      exact Bool.false_ne_true (h.symm.trans ((evalRoleBool_iff M r (M.interpI a) (M.interpI b)).mpr hr))
  | sameIndividual a b =>
      simpa [checkAxiomBool, Satisfies, FinInterpretation.toInterpretation] using h
  | differentIndividuals a b =>
      simpa [checkAxiomBool, Satisfies, FinInterpretation.toInterpretation] using h

/-- End-to-end kernel soundness of `export_countermodel_lean4`: if the computable
    boolean validator approves `M` on `O` and finds a counterexample `d ∈ C^M \ D^M`,
    then `O ⊭ C ⊑ D` over ALL (finite and infinite) SROIQ interpretations. -/
theorem finite_countermodel_refutes_subsumption {k : Nat} {hk : 0 < k}
    (M : FinInterpretation k hk) (O : Ontology) (C D : Concept)
    (hO : checkOntologyBool M O = true)
    (hRef : ((List.finRange k).any fun x =>
      evalConceptBool M C x && ! evalConceptBool M D x) = true) :
    ¬ Entails O (.subClassOf C D) := by
  have hM : Models M.toInterpretation O := by
    intro ax hax
    simp only [checkOntologyBool, List.all_eq_true] at hO
    exact checkAxiomBool_sound M ax (hO ax hax)
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hRef
  rcases hRef with ⟨d, _, hC, hNotD⟩
  apply countermodel_refutes_subsumption hM
  refine ⟨d, (evalConceptBool_iff M C d).mp hC, ?_⟩
  intro hD
  exact Bool.false_ne_true (hNotD.symm.trans ((evalConceptBool_iff M D d).mpr hD))

end SroiqProofs
