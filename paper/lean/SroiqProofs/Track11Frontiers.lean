/-
  SroiqProofs/Track11Frontiers.lean
  ---------------------------------
  Machine-checked Lean 4 (v4.36.0, pure core Init, zero Mathlib, zero gaps,
  zero custom assumptions) formalization of Track 11 soundness & exactness
  invariants (Theorem 13):

    13a. Inert RHS Existential-Role Elimination Taxonomy Exactness
         (`inert_rhs_exists_role_taxonomy_invariant`).
    13b. Positive Ontology 1-Element Total Model Consistency
         (`positive_total_one_element_consistent`).
    13c. Step-1 Satisfiability Caching & Frontier Partition Exactness
         (`step2_known_satisfiable_shortcut_exact`, `frontier_partition_exact`).
    13d. Retained Prefix-Cell Assumption Witness Soundness
         (`prefix_cell_assumption_refutes_subsumption`).
    13e. Signed Equivalence Clause Quotient Equisatisfiability
         (`equiv_clause_reduction_preserves_sat`).
    13f. Streaming Annotation-Filtered XML & Parallel Chunked OFN Equivalence
         (`streaming_annotation_filter_models_equiv`, `parallel_chunk_models_equiv`).
-/

import SroiqProofs.Semantics
import SroiqProofs.CountermodelSoundness

namespace SroiqProofs

-- ============================================================================
-- 13a. Inert RHS Existential-Role Elimination Taxonomy Exactness
-- ============================================================================

/-- Positive EL-style concepts whose roles all lie in `Active` (no `bot`, `not`,
    `nominal`, `atMost`, `hasSelf`, `top`-role, or `atLeast ≥ 2`). -/
def PositiveActiveConcept (Active : RoleName → Prop) : Concept → Prop
  | .top => True
  | .named _ => True
  | .and c₁ c₂ => PositiveActiveConcept Active c₁ ∧ PositiveActiveConcept Active c₂
  | .or c₁ c₂ => PositiveActiveConcept Active c₁ ∧ PositiveActiveConcept Active c₂
  | .existsR (.atomic r) c => Active r ∧ PositiveActiveConcept Active c
  | .existsR (.inv r) c => Active r ∧ PositiveActiveConcept Active c
  | .forallR (.atomic r) c => Active r ∧ PositiveActiveConcept Active c
  | .forallR (.inv r) c => Active r ∧ PositiveActiveConcept Active c
  | .atLeast n (.atomic r) c => n ≤ 1 ∧ Active r ∧ PositiveActiveConcept Active c
  | .atLeast n (.inv r) c => n ≤ 1 ∧ Active r ∧ PositiveActiveConcept Active c
  | _ => False

/-- Base positive TBox/RBox axioms restricted to `Active` roles. -/
def PositiveActiveAxiom (Active : RoleName → Prop) : Axiom → Prop
  | .subClassOf c d => PositiveActiveConcept Active c ∧ PositiveActiveConcept Active d
  | .equivClasses c d => PositiveActiveConcept Active c ∧ PositiveActiveConcept Active d
  | .subRole (.atomic r) (.atomic s) => Active r ∧ Active s
  | .roleChain rs (.atomic s) =>
      Active s ∧ ∀ re ∈ rs, match re with | .atomic r => Active r | _ => False
  | .domain (.atomic r) c => Active r ∧ PositiveActiveConcept Active c
  | .range (.atomic r) c => Active r ∧ PositiveActiveConcept Active c
  | .inverseRoles (.atomic r) (.atomic s) => Active r ∧ Active s
  | .symmetric (.atomic r) => Active r
  | .transitive (.atomic r) => Active r
  | _ => False

/-- An inert RHS existential axiom `A ⊑ ∃r.B` with `¬ Active r`. -/
def InertRhsExistsAxiom (Active : RoleName → Prop) : Axiom → Prop
  | .subClassOf (.named _) (.existsR (.atomic r) (.named _)) => ¬ Active r
  | _ => False

/-- Extend an interpretation `I` with one fresh total witness `none : Option I.Dom`:
    - `some x` preserves `I` identically on all concepts and `Active` roles;
    - `none` belongs to every concept and has self-loops on every `Active` role;
    - every inert role `r` (`¬ Active r`) links every element `u` to `none`. -/
@[reducible] noncomputable def extendWithInertWitness
    (I : Interpretation) (Active : RoleName → Prop) [DecidablePred Active] :
    Interpretation where
  Dom := Option I.Dom
  nonempty := ⟨none⟩
  interpC c u := match u with
    | some x => I.interpC c x
    | none => True
  interpR r u v :=
    if Active r then
      match u, v with
      | some x, some y => I.interpR r x y
      | none, none => True
      | _, _ => False
    else
      v = none
  interpI a := some (I.interpI a)

private theorem evalConcept_extend_some
    (I : Interpretation) (Active : RoleName → Prop) [DecidablePred Active]
    (c : Concept) (hc : PositiveActiveConcept Active c) (x : I.Dom) :
    (extendWithInertWitness I Active).evalConcept c (some x) ↔ I.evalConcept c x := by
  induction c generalizing x with
  | top => simp [Interpretation.evalConcept]
  | named a => simp [Interpretation.evalConcept]
  | and c₁ c₂ ih₁ ih₂ =>
      rcases hc with ⟨hc₁, hc₂⟩
      simp only [Interpretation.evalConcept]
      exact and_congr (ih₁ hc₁ x) (ih₂ hc₂ x)
  | or c₁ c₂ ih₁ ih₂ =>
      rcases hc with ⟨hc₁, hc₂⟩
      simp only [Interpretation.evalConcept]
      exact or_congr (ih₁ hc₁ x) (ih₂ hc₂ x)
  | existsR re c ih =>
      cases re with
      | atomic r =>
          rcases hc with ⟨hr, hc'⟩
          simp only [Interpretation.evalConcept, Interpretation.evalRole,
            hr, ↓reduceIte]
          constructor
          · rintro ⟨u, hrel, hcu⟩
            cases u with
            | none => exact False.elim hrel
            | some y => exact ⟨y, hrel, (ih hc' y).mp hcu⟩
          · rintro ⟨y, hrel, hcy⟩
            exact ⟨some y, hrel, (ih hc' y).mpr hcy⟩
      | inv r =>
          rcases hc with ⟨hr, hc'⟩
          simp only [Interpretation.evalConcept, Interpretation.evalRole,
            hr, ↓reduceIte]
          constructor
          · rintro ⟨u, hrel, hcu⟩
            cases u with
            | none => exact False.elim hrel
            | some y => exact ⟨y, hrel, (ih hc' y).mp hcu⟩
          · rintro ⟨y, hrel, hcy⟩
            exact ⟨some y, hrel, (ih hc' y).mpr hcy⟩
      | top => exact False.elim hc
  | forallR re c ih =>
      cases re with
      | atomic r =>
          rcases hc with ⟨hr, hc'⟩
          simp only [Interpretation.evalConcept, Interpretation.evalRole,
            hr, ↓reduceIte]
          constructor
          · intro h y hrel
            exact (ih hc' y).mp (h (some y) hrel)
          · intro h u hrel
            cases u with
            | none => exact False.elim hrel
            | some y => exact (ih hc' y).mpr (h y hrel)
      | inv r =>
          rcases hc with ⟨hr, hc'⟩
          simp only [Interpretation.evalConcept, Interpretation.evalRole,
            hr, ↓reduceIte]
          constructor
          · intro h y hrel
            exact (ih hc' y).mp (h (some y) hrel)
          · intro h u hrel
            cases u with
            | none => exact False.elim hrel
            | some y => exact (ih hc' y).mpr (h y hrel)
      | top => exact False.elim hc
  | atLeast n re c ih =>
      cases re with
      | atomic r =>
          rcases hc with ⟨hn, hr, hc'⟩
          simp only [Interpretation.evalConcept, Interpretation.evalRole,
            hr, ↓reduceIte]
          constructor
          · rintro ⟨ys, hnd, hlen, hmem⟩
            cases n with
            | zero => exact ⟨[], List.nodup_nil, Nat.zero_le _, by simp⟩
            | succ k =>
                have hk : k = 0 := by omega
                subst hk
                cases ys with
                | nil => simp at hlen
                | cons u rest =>
                    have hu := hmem u (by simp)
                    cases u with
                    | none => exact False.elim hu.1
                    | some y =>
                        exact ⟨[y], by simp, Nat.le_refl 1, by
                          intro z hz
                          simp at hz
                          rcases hz with rfl
                          exact ⟨hu.1, (ih hc' z).mp hu.2⟩⟩
          · rintro ⟨ys, hnd, hlen, hmem⟩
            cases n with
            | zero => exact ⟨[], List.nodup_nil, Nat.zero_le _, by simp⟩
            | succ k =>
                have hk : k = 0 := by omega
                subst hk
                cases ys with
                | nil => simp at hlen
                | cons y rest =>
                    have hy := hmem y (by simp)
                    exact ⟨[some y], by simp, Nat.le_refl 1, by
                      intro z hz
                      simp at hz
                      subst hz
                      exact ⟨hy.1, (ih hc' y).mpr hy.2⟩⟩
      | inv r =>
          rcases hc with ⟨hn, hr, hc'⟩
          simp only [Interpretation.evalConcept, Interpretation.evalRole,
            hr, ↓reduceIte]
          constructor
          · rintro ⟨ys, hnd, hlen, hmem⟩
            cases n with
            | zero => exact ⟨[], List.nodup_nil, Nat.zero_le _, by simp⟩
            | succ k =>
                have hk : k = 0 := by omega
                subst hk
                cases ys with
                | nil => simp at hlen
                | cons u rest =>
                    have hu := hmem u (by simp)
                    cases u with
                    | none => exact False.elim hu.1
                    | some y =>
                        exact ⟨[y], by simp, Nat.le_refl 1, by
                          intro z hz
                          simp at hz
                          rcases hz with rfl
                          exact ⟨hu.1, (ih hc' z).mp hu.2⟩⟩
          · rintro ⟨ys, hnd, hlen, hmem⟩
            cases n with
            | zero => exact ⟨[], List.nodup_nil, Nat.zero_le _, by simp⟩
            | succ k =>
                have hk : k = 0 := by omega
                subst hk
                cases ys with
                | nil => simp at hlen
                | cons y rest =>
                    have hy := hmem y (by simp)
                    exact ⟨[some y], by simp, Nat.le_refl 1, by
                      intro z hz
                      simp at hz
                      subst hz
                      exact ⟨hy.1, (ih hc' y).mpr hy.2⟩⟩
      | top => exact False.elim hc
  | bot | nominal _ | not _ | hasSelf _ | atMost _ _ _ => exact False.elim hc

private theorem evalConcept_extend_none
    (I : Interpretation) (Active : RoleName → Prop) [DecidablePred Active]
    (c : Concept) (hc : PositiveActiveConcept Active c) :
    (extendWithInertWitness I Active).evalConcept c none := by
  induction c with
  | top => trivial
  | named _ => trivial
  | and c₁ c₂ ih₁ ih₂ => exact ⟨ih₁ hc.1, ih₂ hc.2⟩
  | or c₁ c₂ ih₁ _ => exact Or.inl (ih₁ hc.1)
  | existsR re c ih =>
      cases re with
      | atomic r =>
          rcases hc with ⟨hr, hc'⟩
          exact ⟨none, by simp [Interpretation.evalRole, hr], ih hc'⟩
      | inv r =>
          rcases hc with ⟨hr, hc'⟩
          exact ⟨none, by simp [Interpretation.evalRole, hr], ih hc'⟩
      | top => exact False.elim hc
  | forallR re c ih =>
      cases re with
      | atomic r =>
          rcases hc with ⟨hr, hc'⟩
          intro u hu
          simp [Interpretation.evalRole, hr] at hu
          cases u with
          | none => exact ih hc'
          | some _ => exact False.elim hu
      | inv r =>
          rcases hc with ⟨hr, hc'⟩
          intro u hu
          simp [Interpretation.evalRole, hr] at hu
          cases u with
          | none => exact ih hc'
          | some _ => exact False.elim hu
      | top => exact False.elim hc
  | atLeast n re c ih =>
      cases re with
      | atomic r =>
          rcases hc with ⟨hn, hr, hc'⟩
          refine ⟨[none], by simp, hn, ?_⟩
          intro u hu
          simp at hu
          subst hu
          exact ⟨by simp [Interpretation.evalRole, hr], ih hc'⟩
      | inv r =>
          rcases hc with ⟨hn, hr, hc'⟩
          refine ⟨[none], by simp, hn, ?_⟩
          intro u hu
          simp at hu
          subst hu
          exact ⟨by simp [Interpretation.evalRole, hr], ih hc'⟩
      | top => exact False.elim hc
  | bot | nominal _ | not _ | hasSelf _ | atMost _ _ _ => exact False.elim hc

private theorem evalRoleChain_extend
    (I : Interpretation) (Active : RoleName → Prop) [DecidablePred Active]
    (rs : List RoleExpr)
    (hrs : ∀ re ∈ rs, match re with | .atomic r => Active r | _ => False) :
    (∀ x y, (extendWithInertWitness I Active).evalRoleChain rs (some x) (some y) →
      I.evalRoleChain rs x y) ∧
    (∀ x, ¬ (extendWithInertWitness I Active).evalRoleChain rs (some x) none) ∧
    (∀ y, ¬ (extendWithInertWitness I Active).evalRoleChain rs none (some y)) := by
  induction rs with
  | nil =>
      refine ⟨?_, ?_, ?_⟩
      · intro x y h
        simp [Interpretation.evalRoleChain] at h
        exact h
      · intro x h; simp [Interpretation.evalRoleChain] at h
      · intro y h; simp [Interpretation.evalRoleChain] at h
  | cons re rest ih =>
      cases re with
      | atomic r =>
          have hr : Active r := hrs (.atomic r) (by simp)
          have hrest : ∀ re' ∈ rest, match re' with | .atomic r' => Active r' | _ => False :=
            fun re' hmem => hrs re' (by simp [hmem])
          cases rest with
          | nil =>
              simp [Interpretation.evalRoleChain, Interpretation.evalRole,
                hr]
          | cons re2 rest2 =>
              rcases ih hrest with ⟨ih_ss, ih_sn, ih_ns⟩
              refine ⟨?_, ?_, ?_⟩
              · intro x y ⟨u, hrel, hchain⟩
                simp [Interpretation.evalRole, hr] at hrel
                cases u with
                | none => exact False.elim hrel
                | some z => exact ⟨z, hrel, ih_ss z y hchain⟩
              · intro x ⟨u, hrel, hchain⟩
                simp [Interpretation.evalRole, hr] at hrel
                cases u with
                | none => exact False.elim hrel
                | some z => exact ih_sn z hchain
              · intro y ⟨u, hrel, hchain⟩
                simp [Interpretation.evalRole, hr] at hrel
                cases u with
                | some _ => exact False.elim hrel
                | none => exact ih_ns y hchain
      | inv r => exact False.elim (hrs (.inv r) (by simp))
      | top => exact False.elim (hrs .top (by simp))

private theorem satisfies_extend_active
    (I : Interpretation) (Active : RoleName → Prop) [DecidablePred Active]
    (ax : Axiom) (hax : PositiveActiveAxiom Active ax) (hsat : Satisfies I ax) :
    Satisfies (extendWithInertWitness I Active) ax := by
  cases ax with
  | subClassOf c d =>
      rcases hax with ⟨hc, hd⟩
      intro u hu
      cases u with
      | none => exact evalConcept_extend_none I Active d hd
      | some x =>
          exact (evalConcept_extend_some I Active d hd x).mpr
            (hsat x ((evalConcept_extend_some I Active c hc x).mp hu))
  | equivClasses c d =>
      rcases hax with ⟨hc, hd⟩
      intro u
      cases u with
      | none =>
          exact ⟨fun _ => evalConcept_extend_none I Active d hd,
                 fun _ => evalConcept_extend_none I Active c hc⟩
      | some x =>
          exact (evalConcept_extend_some I Active c hc x).trans
            ((hsat x).trans (evalConcept_extend_some I Active d hd x).symm)
  | subRole r s =>
      cases r <;> cases s <;> try exact False.elim hax
      rename_i r s
      rcases hax with ⟨hr, hs⟩
      intro u v huv
      simp only [Interpretation.evalRole, hr, hs, ↓reduceIte] at huv ⊢
      cases u <;> cases v <;> first | exact False.elim huv | trivial | exact hsat _ _ huv
  | roleChain rs s =>
      cases s <;> try exact False.elim hax
      rename_i s
      rcases hax with ⟨hs, hrs⟩
      rcases evalRoleChain_extend I Active rs hrs with ⟨hss, hsn, hns⟩
      intro u v huv
      simp only [Interpretation.evalRole, hs, ↓reduceIte]
      cases u with
      | none =>
          cases v with
          | none => trivial
          | some y => exact False.elim (hns y huv)
      | some x =>
          cases v with
          | none => exact False.elim (hsn x huv)
          | some y => exact hsat x y (hss x y huv)
  | domain r c =>
      cases r <;> try exact False.elim hax
      rename_i r
      rcases hax with ⟨hr, hc⟩
      intro u v huv
      simp only [Interpretation.evalRole, hr, ↓reduceIte] at huv
      cases u with
      | none => exact evalConcept_extend_none I Active c hc
      | some x =>
          cases v with
          | none => exact False.elim huv
          | some y => exact (evalConcept_extend_some I Active c hc x).mpr (hsat x y huv)
  | range r c =>
      cases r <;> try exact False.elim hax
      rename_i r
      rcases hax with ⟨hr, hc⟩
      intro u v huv
      simp only [Interpretation.evalRole, hr, ↓reduceIte] at huv
      cases v with
      | none => exact evalConcept_extend_none I Active c hc
      | some y =>
          cases u with
          | none => exact False.elim huv
          | some x => exact (evalConcept_extend_some I Active c hc y).mpr (hsat x y huv)
  | inverseRoles r s =>
      cases r <;> cases s <;> try exact False.elim hax
      rename_i r s
      rcases hax with ⟨hr, hs⟩
      intro u v
      simp only [Interpretation.evalRole, hr, hs, ↓reduceIte]
      cases u <;> cases v <;> first | exact Iff.rfl | exact hsat _ _
  | symmetric r =>
      cases r <;> try exact False.elim hax
      rename_i r
      have hr : Active r := hax
      intro u v huv
      simp only [Interpretation.evalRole, hr, ↓reduceIte] at huv ⊢
      cases u <;> cases v <;> first | exact False.elim huv | trivial | exact hsat _ _ huv
  | transitive r =>
      cases r <;> try exact False.elim hax
      rename_i r
      have hr : Active r := hax
      intro u v w huv hvw
      simp only [Interpretation.evalRole, hr, ↓reduceIte] at huv hvw ⊢
      cases u <;> cases v <;> cases w <;>
        first | exact False.elim huv | exact False.elim hvw | trivial | exact hsat _ _ _ huv hvw
  | disjointClasses _ _ | equivRoles _ _ | disjointRoles _ _ | functional _
  | inverseFunctional _ | reflexive _ | irreflexive _ | asymmetric _
  | classAssertion _ _ | roleAssertion _ _ _ | negRoleAssertion _ _ _
  | sameIndividual _ _ | differentIndividuals _ _ => exact False.elim hax

/-- **Theorem 13a (Inert RHS Existential-Role Elimination Taxonomy Exactness)**:
    Dropping CR3 axioms `A ⊑ ∃r.B` whose role `r` has no active consumer in a
    positive TBox/RBox preserves every named-class subsumption `C ⊑ D` exactly
    (`el.rs::ElClassifier::without_inert_cr3_roles`). -/
theorem inert_rhs_exists_role_taxonomy_invariant
    (Active : RoleName → Prop) [DecidablePred Active]
    (O_base O_inert : Ontology)
    (hBase : ∀ ax ∈ O_base, PositiveActiveAxiom Active ax)
    (hInert : ∀ ax ∈ O_inert, InertRhsExistsAxiom Active ax)
    (C D : ConceptName) :
    Entails (O_base ++ O_inert) (.subClassOf (.named C) (.named D)) ↔
    Entails O_base (.subClassOf (.named C) (.named D)) := by
  constructor
  · intro hAll I hMod x hx
    let I' := extendWithInertWitness I Active
    have hMod' : Models I' (O_base ++ O_inert) := by
      rw [models_append]
      refine ⟨fun ax hax => satisfies_extend_active I Active ax (hBase ax hax) (hMod ax hax), ?_⟩
      intro ax hax
      have hi := hInert ax hax
      cases ax with
      | subClassOf lhs rhs =>
          cases lhs <;> cases rhs <;> try exact False.elim hi
          rename_i a re b
          cases re <;> cases b <;> try exact False.elim hi
          rename_i r bname
          intro u _
          have hnr : ¬ Active r := hi
          exact ⟨none, by simp [I', Interpretation.evalRole, hnr], trivial⟩
      | _ => exact False.elim hi
    exact hAll I' hMod' (some x) hx
  · intro hBaseEnt
    exact entails_mono (fun a ha => List.mem_append_left O_inert ha) hBaseEnt

-- ============================================================================
-- 13b. Positive Ontology 1-Element Total Model Consistency
-- ============================================================================

/-- Positive object-level concepts satisfied by the 1-element total model. -/
def TotalModelPositiveConcept : Concept → Prop
  | .top => True
  | .named _ => True
  | .nominal _ => True
  | .and c₁ c₂ => TotalModelPositiveConcept c₁ ∧ TotalModelPositiveConcept c₂
  | .or c₁ c₂ => TotalModelPositiveConcept c₁ ∧ TotalModelPositiveConcept c₂
  | .existsR _ c => TotalModelPositiveConcept c
  | .forallR _ c => TotalModelPositiveConcept c
  | .hasSelf _ => True
  | .atLeast n _ c => n ≤ 1 ∧ TotalModelPositiveConcept c
  | .atMost n _ _ => 1 ≤ n
  | _ => False

/-- Positive object-level axioms satisfied by the 1-element total model. -/
def TotalModelPositiveAxiom : Axiom → Prop
  | .subClassOf c d => TotalModelPositiveConcept c ∧ TotalModelPositiveConcept d
  | .equivClasses c d => TotalModelPositiveConcept c ∧ TotalModelPositiveConcept d
  | .subRole _ _ => True
  | .roleChain _ _ => True
  | .equivRoles _ _ => True
  | .inverseRoles _ _ => True
  | .domain _ c => TotalModelPositiveConcept c
  | .range _ c => TotalModelPositiveConcept c
  | .functional _ => True
  | .inverseFunctional _ => True
  | .reflexive _ => True
  | .symmetric _ => True
  | .transitive _ => True
  | .classAssertion c _ => TotalModelPositiveConcept c
  | .roleAssertion _ _ _ => True
  | .sameIndividual _ _ => True
  | _ => False

@[reducible] def unitTotalInterp : Interpretation where
  Dom := Unit
  nonempty := ⟨()⟩
  interpC _ _ := True
  interpR _ _ _ := True
  interpI _ := ()

private theorem evalRole_unitTotal (r : RoleExpr) (x y : Unit) :
    unitTotalInterp.evalRole r x y := by
  cases r <;> trivial

private theorem evalConcept_unitTotal (c : Concept) (hc : TotalModelPositiveConcept c) (x : Unit) :
    unitTotalInterp.evalConcept c x := by
  induction c generalizing x with
  | top | named _ => trivial
  | hasSelf r => exact evalRole_unitTotal r x x
  | nominal _ => cases x; rfl
  | and c₁ c₂ ih₁ ih₂ => exact ⟨ih₁ hc.1 x, ih₂ hc.2 x⟩
  | or c₁ c₂ ih₁ _ => exact Or.inl (ih₁ hc.1 x)
  | existsR r c ih => exact ⟨(), evalRole_unitTotal r x (), ih hc ()⟩
  | forallR _ c ih => intro y _; exact ih hc y
  | atLeast n r c ih =>
      refine ⟨[()], ?_, hc.1, ?_⟩
      · simp
      · intro y _
        exact ⟨evalRole_unitTotal r x y, ih hc.2 y⟩
  | atMost n _ _ =>
      intro ys hnd _
      cases ys with
      | nil => exact Nat.zero_le n
      | cons u rest =>
          cases rest with
          | nil => exact hc
          | cons v _ =>
              cases u; cases v
              have h := (List.nodup_cons.mp hnd).1
              exact False.elim (h (by simp))
  | bot | not _ => exact False.elim hc

/-- **Theorem 13b (Positive 1-Element Total Model Consistency)**:
    Every ontology composed of positive axioms (such as the 2.25M-axiom
    `ore_ont_15203.owl`) is satisfied by `unitTotalInterp` and is therefore
    consistent. -/
theorem positive_total_one_element_consistent
    (O : Ontology) (hPos : ∀ ax ∈ O, TotalModelPositiveAxiom ax) :
    Consistent O := by
  refine ⟨unitTotalInterp, fun ax hax => ?_⟩
  have hp := hPos ax hax
  cases ax with
  | subClassOf _ d => intro x _; exact evalConcept_unitTotal d hp.2 x
  | equivClasses c d =>
      intro x
      exact ⟨fun _ => evalConcept_unitTotal d hp.2 x,
             fun _ => evalConcept_unitTotal c hp.1 x⟩
  | subRole _ s => intro x y _; exact evalRole_unitTotal s x y
  | roleChain _ s => intro x y _; exact evalRole_unitTotal s x y
  | equivRoles r s =>
      intro x y
      exact ⟨fun _ => evalRole_unitTotal s x y, fun _ => evalRole_unitTotal r x y⟩
  | inverseRoles r s =>
      intro x y
      exact ⟨fun _ => evalRole_unitTotal s y x, fun _ => evalRole_unitTotal r x y⟩
  | domain _ c => intro x _ _; exact evalConcept_unitTotal c hp x
  | range _ c => intro _ y _; exact evalConcept_unitTotal c hp y
  | functional _ => intro _ y z _ _; cases y; cases z; rfl
  | inverseFunctional _ => intro x y _ _ _; cases x; cases y; rfl
  | reflexive r => intro x; exact evalRole_unitTotal r x x
  | symmetric r => intro x y _; exact evalRole_unitTotal r y x
  | transitive r => intro x _ z _ _ ; exact evalRole_unitTotal r x z
  | classAssertion c _ => exact evalConcept_unitTotal c hp ()
  | roleAssertion r _ _ => exact evalRole_unitTotal r () ()
  | sameIndividual _ _ => rfl
  | disjointClasses _ _ | disjointRoles _ _ | irreflexive _ | asymmetric _
  | negRoleAssertion _ _ _ | differentIndividuals _ _ => exact False.elim hp

-- ============================================================================
-- 13c. Step-1 Satisfiability Caching & Frontier Pre-Filter Partition Exactness
-- ============================================================================

/-- **Theorem 13c-1 (Step-1 Satisfiability Cache Soundness)**:
    If `sub` was certified satisfiable in Step 1 (`∃ I, Models I O ∧ ∃ d,
    evalConcept I (.named sub) d`) and `O ⊨ Disjoint(sub, sup)`, then
    `¬ (O ⊨ sub ⊑ sup)` without re-running satisfiability in Step 2. -/
theorem step2_known_satisfiable_shortcut_exact
    (O : Ontology) (sub sup : ConceptName)
    (hSat : ∃ I : Interpretation, Models I O ∧ ∃ d : I.Dom, I.evalConcept (.named sub) d)
    (hDisj : Entails O (.disjointClasses (.named sub) (.named sup))) :
    ¬ Entails O (.subClassOf (.named sub) (.named sup)) := by
  intro hSub
  rcases hSat with ⟨I, hMod, d, hd⟩
  exact hDisj I hMod d hd (hSub I hMod d hd)

/-- **Theorem 13c-2 (Lock-Free Frontier Pre-Filter Partition Exactness)**:
    Resolving a frontier `targets` by applying a sound partial fast-filter
    `fast : α → Option Bool` sequentially and dispatching only the `None`
    entries to a complete oracle `oracle : α → Bool` yields the exact same
    verdict list as running `oracle` on every element. -/
theorem frontier_partition_exact
    {α : Type} (fast : α → Option Bool) (oracle : α → Bool)
    (hSound : ∀ x b, fast x = some b → b = oracle x)
    (targets : List α) :
    targets.map (fun x => match fast x with | some b => b | none => oracle x) =
    targets.map oracle := by
  induction targets with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons]
      cases hfx : fast x with
      | none => simp [ih]
      | some b => simp [hSound x b hfx, ih]

-- ============================================================================
-- 13d. Retained Prefix-Cell Assumption Witness Soundness
-- ============================================================================

/-- **Theorem 13d (Retained Prefix-Cell Assumption Witness Soundness)**:
    Regardless of how an untrusted retained incremental SAT solver proposes a
    finite interpretation `M` over `Fin k` (`k > 0`) under cell assumptions on
    the free cell `w : Fin k`, once `M` passes the independent unnormalized AST
    checker `checkOntologyBool M O = true` and witnesses `sub(w) ∧ ¬ sup(w)`,
    it strictly refutes `O ⊨ sub ⊑ sup`. -/
theorem prefix_cell_assumption_refutes_subsumption
    {k : Nat} {hk : 0 < k} (M : FinInterpretation k hk) (O : Ontology)
    (sub sup : Concept) (w : Fin k)
    (hCheck : checkOntologyBool M O = true)
    (hSub : evalConceptBool M sub w = true)
    (hNotSup : evalConceptBool M sup w = false) :
    ¬ Entails O (.subClassOf sub sup) := by
  apply finite_countermodel_refutes_subsumption M O sub sup hCheck
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨w, List.mem_finRange w, hSub, hNotSup⟩

-- ============================================================================
-- 13e. Signed Equivalence Clause Quotient Equisatisfiability
-- ============================================================================

/-- **Theorem 13e (Signed Equivalence Clause Reduction Equisatisfiability)**:
    For any CNF clause set `Φ` over propositional assignments `σ : Var → Bool`
    and any equivalence pair `(x, y)` entailed by `Φ` (every model of `Φ`
    satisfies `σ x = σ y`), substituting `y ↦ x` in every clause preserves
    satisfiability and every satisfying assignment of the reduced formula
    extends to a satisfying assignment of `Φ`. -/
theorem equiv_clause_reduction_preserves_sat
    {Var : Type} [DecidableEq Var]
    (Φ : (Var → Bool) → Prop)
    (x y : Var)
    (hImplied : ∀ σ, Φ σ → σ x = σ y)
    (subst : (Var → Bool) → (Var → Bool))
    (hSubst : ∀ σ, subst σ = fun v => if v = y then σ x else σ v) :
    (∃ σ, Φ σ) ↔ (∃ σ, Φ (subst σ)) := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    have heq : subst σ = σ := by
      rw [hSubst σ]
      funext v
      by_cases hvy : v = y
      · subst hvy; simp [hImplied σ hσ]
      · simp [hvy]
    rw [heq]
    exact hσ
  · rintro ⟨σ, hσ⟩
    exact ⟨subst σ, hσ⟩

-- ============================================================================
-- 13f. Streaming Annotation-Filtered XML & Parallel Chunked OFN Equivalence
-- ============================================================================

/-- **Theorem 13f-1 (Streaming Annotation Filter Equivalence)**:
    Skipping annotation elements on the fly during streaming OWL/XML parsing
    produces the exact same logical axiom list (and hence identical model set)
    as materializing all top-level elements and filtering annotations afterward. -/
theorem streaming_annotation_filter_models_equiv
    {Elem : Type} (isAnnot : Elem → Bool) (toAxioms : Elem → List Axiom)
    (elems : List Elem) (I : Interpretation) :
    Models I ((elems.filter (fun e => !isAnnot e)).flatMap toAxioms) ↔
    ∀ e ∈ elems, isAnnot e = false → Models I (toAxioms e) := by
  constructor
  · intro h e he hnot ax hax
    apply h ax
    exact List.mem_flatMap.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp [hnot]⟩, hax⟩
  · intro h ax hax
    rcases List.mem_flatMap.mp hax with ⟨e, he, hax'⟩
    rcases List.mem_filter.mp he with ⟨he', hnot⟩
    have hfalse : isAnnot e = false := by
      cases hb : isAnnot e <;> simp [hb] at hnot ⊢
    exact h e he' hfalse ax hax'

/-- **Theorem 13f-2 (Parallel Chunked OFN Merge Equivalence)**:
    Partitioning an OFN axiom stream into arbitrary contiguous chunks parsed in
    parallel and concatenated in source order preserves the exact model set. -/
theorem parallel_chunk_models_equiv
    (chunks : List Ontology) (I : Interpretation) :
    Models I chunks.flatten ↔ ∀ c ∈ chunks, Models I c := by
  induction chunks with
  | nil => simp [Models]
  | cons c cs ih =>
      simp only [List.flatten_cons, models_append, ih, List.mem_cons, forall_eq_or_imp]

end SroiqProofs
