/-
  SroiqProofs/Track9Frontiers.lean
  --------------------------------
  Machine-checked Lean 4 (v4.36.0, pure core Init, zero Mathlib, zero gaps,
  zero custom assumptions) formalization of Track 9 soundness & completeness
  invariants (Theorem 11):

    11a. Canonical-Model Non-Subsumption & Satisfiability Harvesting Soundness
         (`canonical_model_non_subsumption_harvest_sound`).
    11b. Canonical-Model Realization Denial Soundness
         (`canonical_model_realization_denial_sound`).
    11c. Vacuous Data-Property Domain/Range Conservative Removal
         (`vacuous_property_domain_range_conservative`).
    11d. ABox-Free TBox Taxonomy Reduction via Disjoint Union
         (`abox_free_tbox_taxonomy_reduction`).
    11e. Necessary Bottom-Locality Activator Reverse-Reachability Soundness
         (`necessary_locality_activator_sound`).
    11f. Disjunctive Named Equivalence Splitting Equivalence
         (`disjunctive_equivalence_splitting_equiv`).
    11g. Horn-Strengthening Sandwich Completeness for Positive Disjunctions
         (`branch_strengthening_models_disjunction`,
          `horn_strengthening_sandwich_exact`).
    11h. Redundant Edge-Local Filler Skip Exactness
         (`redundant_local_filler_skip_exact`).
-/

import SroiqProofs.Semantics
import SroiqProofs.DisjointUnionIsolation

namespace SroiqProofs

-- ============================================================================
-- 11a. Canonical-Model Non-Subsumption & Satisfiability Harvesting Soundness
-- ============================================================================

/-- **Theorem 11a (Canonical-Model Non-Subsumption Harvesting Soundness)**:
    Given any model `I` of ontology `O` (e.g. extracted from a clean,
    clash-free, fully saturated canonical tableau completion) and any domain
    element `u` satisfying `u ∈ A^I` and `u ∉ B^I`, the ontology `O` entails
    neither `A ⊑ B` nor `A ⊑ ⊥`. -/
theorem canonical_model_non_subsumption_harvest_sound
    (O : Ontology) (A B : ConceptName)
    (I : Interpretation) (u : I.Dom)
    (hMod : Models I O)
    (hInA : I.interpC A u)
    (hNotInB : ¬ I.interpC B u) :
    ¬ Entails O (.subClassOf (.named A) (.named B)) ∧
    ¬ Entails O (.subClassOf (.named A) .bot) := by
  refine ⟨?_, ?_⟩
  · intro hEnt
    exact hNotInB (hEnt I hMod u hInA)
  · intro hUnsat
    exact hUnsat I hMod u hInA

-- ============================================================================
-- 11b. Canonical-Model Realization Denial Soundness
-- ============================================================================

/-- **Theorem 11b (Canonical-Model Realization Denial Soundness)**:
    Given any model `I` of ontology `O` and named individual `a` with
    `a^I ∉ C^I`, `O` does not entail the class assertion `C(a)`. Thus any
    public non-eliminated concept absent from `a`'s positive label in a clean
    full-ABox saturated completion is immediately refuted without running a
    per-pair tableau probe. -/
theorem canonical_model_realization_denial_sound
    (O : Ontology) (C : ConceptName) (a : IndName)
    (I : Interpretation)
    (hMod : Models I O)
    (hNotInC : ¬ I.interpC C (I.interpI a)) :
    ¬ Entails O (.classAssertion (.named C) a) := by
  intro hEnt
  exact hNotInC (hEnt I hMod)

-- ============================================================================
-- 11c. Vacuous Property Domain/Range Conservative Removal
-- ============================================================================

/-- Zero out every inactive property/role in `Inactive`, leaving domain,
    concepts, individuals, and active relations untouched. -/
def zeroInactiveRoles (I : Interpretation) (Inactive : RoleName → Prop) : Interpretation where
  Dom := I.Dom
  nonempty := I.nonempty
  interpC := I.interpC
  interpR r x y := ¬ Inactive r ∧ I.interpR r x y
  interpI := I.interpI

/-- A vacuous domain/range axiom on an inactive atomic property is always
    satisfied once every inactive property is mapped to the empty relation. -/
def Axiom.isVacuousDomainRange (Inactive : RoleName → Prop) : Axiom → Prop
  | .domain (.atomic r) _ => Inactive r
  | .range (.atomic r) _ => Inactive r
  | _ => False

theorem satisfies_vacuous_domain_range_zeroed
    (I : Interpretation) (Inactive : RoleName → Prop) (ax : Axiom)
    (hVac : ax.isVacuousDomainRange Inactive) :
    Satisfies (zeroInactiveRoles I Inactive) ax := by
  cases ax with
  | domain r c =>
    cases r with
    | atomic rn =>
      intro x y hEdge
      exact False.elim (hEdge.1 hVac)
    | inv _ => exact False.elim hVac
    | top => exact False.elim hVac
  | range r c =>
    cases r with
    | atomic rn =>
      intro x y hEdge
      exact False.elim (hEdge.1 hVac)
    | inv _ => exact False.elim hVac
    | top => exact False.elim hVac
  | _ => exact False.elim hVac

/-- **Theorem 11c (Vacuous Property Domain/Range Conservative Removal)**:
    If `O = Base ++ Vac`, every axiom in `Vac` is a domain/range declaration on
    an inactive property in `Inactive`, and zeroing `Inactive` preserves every
    model of `Base` (because `Base` never mentions any inactive property), then:
    1. `Consistent (Base ++ Vac) ↔ Consistent Base`, and
    2. For every query axiom `q` whose truth is invariant under zeroing
       `Inactive` (including every named subsumption and class assertion over
       active symbols), `Entails (Base ++ Vac) q ↔ Entails Base q`. -/
theorem vacuous_property_domain_range_conservative
    (Base Vac : Ontology) (Inactive : RoleName → Prop)
    (hVac : ∀ ax ∈ Vac, ax.isVacuousDomainRange Inactive)
    (hBasePres : ∀ I, Models I Base → Models (zeroInactiveRoles I Inactive) Base) :
    (Consistent (Base ++ Vac) ↔ Consistent Base) ∧
    (∀ q : Axiom,
      (∀ I, Satisfies (zeroInactiveRoles I Inactive) q ↔ Satisfies I q) →
      (Entails (Base ++ Vac) q ↔ Entails Base q)) := by
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨I, hMod⟩
      exact ⟨I, (models_append.mp hMod).1⟩
    · rintro ⟨I, hMod⟩
      refine ⟨zeroInactiveRoles I Inactive, models_append.mpr ⟨hBasePres I hMod, ?_⟩⟩
      intro ax hMem
      exact satisfies_vacuous_domain_range_zeroed I Inactive ax (hVac ax hMem)
  · intro q hInv
    constructor
    · intro hEnt I hModBase
      have hModAll : Models (zeroInactiveRoles I Inactive) (Base ++ Vac) := by
        refine models_append.mpr ⟨hBasePres I hModBase, ?_⟩
        intro ax hMem
        exact satisfies_vacuous_domain_range_zeroed I Inactive ax (hVac ax hMem)
      exact (hInv I).mp (hEnt (zeroInactiveRoles I Inactive) hModAll)
    · intro hEnt I hModAll
      exact hEnt I (models_append.mp hModAll).1

-- ============================================================================
-- 11d. ABox-Free TBox Taxonomy Reduction via Disjoint Union
-- ============================================================================

/-- **Theorem 11d (ABox-Free TBox Taxonomy Reduction)**:
    Let `T` be a nominal-free, universal-role-free TBox/RBox and `A` an
    isolated ABox such that `T ++ A` is consistent. Then for any isolated
    concepts `C, D` (in particular all named classes), ABox assertions have zero
    effect on TBox subsumption: `Entails (T ++ A) (C ⊑ D) ↔ Entails T (C ⊑ D)`. -/
theorem abox_free_tbox_taxonomy_reduction
    {T A : Ontology}
    (hT_iso : ∀ ax ∈ T, ax.isIsolated ∧ ax.isTBoxRBox)
    (hA_iso : ∀ ax ∈ A, ax.isIsolated ∧ ax.aboxIndsSatisfy (fun _ => True))
    (hCons : Consistent (T ++ A))
    (C D : Concept) (hC : C.isIsolated) (hD : D.isIsolated) :
    Entails (T ++ A) (.subClassOf C D) ↔ Entails T (.subClassOf C D) := by
  constructor
  · intro hEnt I₁ hModT
    rcases hCons with ⟨I₂, hModTA⟩
    have hLeftEmpty : ∀ ax ∈ ([] : Ontology),
        ax.isIsolated ∧ ax.aboxIndsSatisfy (fun (_ : IndName) => false = true) := by
      intro ax hMem; cases hMem
    have hRightA : ∀ ax ∈ A,
        ax.isIsolated ∧ ax.aboxIndsSatisfy (fun (_ : IndName) => false = false) := by
      intro ax hMem
      rcases hA_iso ax hMem with ⟨hIso, hInds⟩
      refine ⟨hIso, ?_⟩
      cases ax with
      | classAssertion _ _ => rfl
      | roleAssertion _ _ _ => exact ⟨rfl, rfl⟩
      | negRoleAssertion _ _ _ => exact ⟨rfl, rfl⟩
      | sameIndividual _ _ => exact ⟨rfl, rfl⟩
      | differentIndividuals _ _ => exact ⟨rfl, rfl⟩
      | _ => exact False.elim hInds
    have hModLeft : Models I₁ (T ++ []) := models_append.mpr ⟨hModT, fun _ h => by cases h⟩
    have hUnion : Models (disjointUnion I₁ I₂ (fun _ => false)) (T ++ ([] ++ A)) :=
      models_disjointUnion hT_iso hLeftEmpty hRightA hModLeft hModTA
    have hUnionTA : Models (disjointUnion I₁ I₂ (fun _ => false)) (T ++ A) := by
      simpa using hUnion
    intro x hx
    have hxU : (disjointUnion I₁ I₂ (fun _ => false)).evalConcept C (.inl x) :=
      (evalConcept_disjointUnion (I₁ := I₁) (I₂ := I₂) (inLeft := fun _ => false) hC).1 x |>.mpr hx
    have hDU : (disjointUnion I₁ I₂ (fun _ => false)).evalConcept D (.inl x) :=
      hEnt (disjointUnion I₁ I₂ (fun _ => false)) hUnionTA (.inl x) hxU
    exact (evalConcept_disjointUnion (I₁ := I₁) (I₂ := I₂) (inLeft := fun _ => false) hD).1 x |>.mp hDU
  · intro hEnt I hModTA
    exact hEnt I (models_append.mp hModTA).1

-- ============================================================================
-- 11e. Necessary Bottom-Locality Activator Reverse-Reachability Soundness
-- ============================================================================

/-- One-step or multi-step reverse reachability along necessary locality
    activators: if `s` is reachable and `s ∈ sig(ax)` for an ontology axiom
    `ax` with necessary triggers `T(ax)`, then every `t ∈ T(ax)` is reachable. -/
inductive RevReach {Sym Ax : Type}
    (sig : Ax → Sym → Prop)
    (trig : Ax → Sym → Prop)
    (targets : Sym → Prop) : Sym → Prop where
  | base {s : Sym} : targets s → RevReach sig trig targets s
  | step {ax : Ax} {s t : Sym} :
      RevReach sig trig targets s → sig ax s → trig ax t → RevReach sig trig targets t

/-- Valid bottom-locality module-extraction trace starting from signature `S₀`:
    each step pulls an axiom `ax` that is non-local w.r.t. the current signature
    `S` and extends `S` with `sig(ax)`. -/
inductive LocalityTrace {Sym Ax : Type}
    (sig : Ax → Sym → Prop)
    (isLocal : Ax → (Sym → Prop) → Prop) :
    (Sym → Prop) → (Sym → Prop) → List Ax → Prop where
  | nil {S : Sym → Prop} : LocalityTrace sig isLocal S S []
  | cons {S S' : Sym → Prop} {ax : Ax} {rest : List Ax} :
      ¬ isLocal ax S →
      LocalityTrace sig isLocal (fun s => S s ∨ sig ax s) S' rest →
      LocalityTrace sig isLocal S S' (ax :: rest)

/-- **Theorem 11e (Necessary Bottom-Locality Activator Soundness)**:
    Let `trig` be a sound necessary-activator assignment for syntactic
    bottom-locality (`∀ ax S, ¬ isLocal ax S → ∃ t, trig ax t ∧ S t`), e.g.
    choosing the single lowest-frequency conjunct guard in `And(P₁, …, Pₖ)`.
    If a bottom-locality extraction trace starting from seed `{c}` reaches a
    signature containing any symbol in `RevReach sig trig targets` (in
    particular, whenever any residue axiom `α ∈ R` with `trig α ⊆ targets` is
    pulled), then the seed `c` itself is reverse-reachable in
    `RevReach sig trig targets`. -/
theorem necessary_locality_activator_sound
    {Sym Ax : Type}
    (sig : Ax → Sym → Prop)
    (isLocal : Ax → (Sym → Prop) → Prop)
    (trig : Ax → Sym → Prop)
    (targets : Sym → Prop)
    (hNec : ∀ ax S, ¬ isLocal ax S → ∃ t, trig ax t ∧ S t)
    {S₀ S_end : Sym → Prop} {trace : List Ax}
    (hTrace : LocalityTrace sig isLocal S₀ S_end trace)
    (hHit : ∃ s, RevReach sig trig targets s ∧ S_end s) :
    ∃ s₀, RevReach sig trig targets s₀ ∧ S₀ s₀ := by
  induction hTrace with
  | nil => exact hHit
  | cons hNonLocal _ ih =>
    rcases ih hHit with ⟨s, hReach, hInNext⟩
    rcases hInNext with hInCur | hInAx
    · exact ⟨s, hReach, hInCur⟩
    · rcases hNec _ _ hNonLocal with ⟨t, hTrig, hInCur⟩
      exact ⟨t, RevReach.step hReach hInAx hTrig, hInCur⟩

-- ============================================================================
-- 11f. Disjunctive Named Equivalence Splitting Equivalence
-- ============================================================================

/-- **Theorem 11f (Disjunctive Named Equivalence Splitting Equivalence)**:
    In every SROIQ interpretation `I`, a disjunctive named class definition
    `A ≡ P ⊓ (B₁ ⊔ B₂)` is 100% semantically equivalent to the four `SubClassOf`
    axioms `{A ⊑ P, A ⊑ B₁ ⊔ B₂, P ⊓ B₁ ⊑ A, P ⊓ B₂ ⊑ A}` — three of which are
    pure Horn and the fourth of which exposes only `A` as its bottom-locality
    trigger. -/
theorem disjunctive_equivalence_splitting_equiv
    (I : Interpretation) (A : ConceptName) (P B₁ B₂ : Concept) :
    Satisfies I (.equivClasses (.named A) (.and P (.or B₁ B₂))) ↔
      Satisfies I (.subClassOf (.named A) P) ∧
      Satisfies I (.subClassOf (.named A) (.or B₁ B₂)) ∧
      Satisfies I (.subClassOf (.and P B₁) (.named A)) ∧
      Satisfies I (.subClassOf (.and P B₂) (.named A)) := by
  constructor
  · intro hEq
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx; exact ((hEq x).mp hx).1
    · intro x hx; exact ((hEq x).mp hx).2
    · intro x ⟨hP, hB₁⟩; exact (hEq x).mpr ⟨hP, Or.inl hB₁⟩
    · intro x ⟨hP, hB₂⟩; exact (hEq x).mpr ⟨hP, Or.inr hB₂⟩
  · rintro ⟨hAP, hAOr, hPB₁, hPB₂⟩ x
    constructor
    · intro hA
      exact ⟨hAP x hA, hAOr x hA⟩
    · rintro ⟨hP, hB₁ | hB₂⟩
      · exact hPB₁ x ⟨hP, hB₁⟩
      · exact hPB₂ x ⟨hP, hB₂⟩

-- ============================================================================
-- 11g. Horn-Strengthening Sandwich Completeness for Positive Disjunctions
-- ============================================================================

/-- Replacing a positive disjunction `L ⊑ B₁ ⊔ B₂` with either single-branch
    strengthening `L ⊑ B₁` or `L ⊑ B₂` always entails the original disjunction. -/
theorem branch_strengthening_models_disjunction
    (I : Interpretation) (L B₁ B₂ : Concept) :
    (Satisfies I (.subClassOf L B₁) → Satisfies I (.subClassOf L (.or B₁ B₂))) ∧
    (Satisfies I (.subClassOf L B₂) → Satisfies I (.subClassOf L (.or B₁ B₂))) := by
  exact ⟨fun h x hx => Or.inl (h x hx), fun h x hx => Or.inr (h x hx)⟩

/-- **Theorem 11g (Horn-Strengthening Sandwich Completeness)**:
    Let `O` be an ontology, `H ⊆ O` its Horn lower bound, and `Hs` a family of
    deterministic Horn branch strengthenings such that every model of any
    `H_r ∈ Hs` is a model of `O` (by `branch_strengthening_models_disjunction`).
    Then for every axiom `q`:
    1. `Entails H q → Entails O q` (lower bound),
    2. `Entails O q → ∀ H_r ∈ Hs, Entails H_r q` (upper bound), and
    3. Whenever the upper bound meets the lower bound
       (`(∀ H_r ∈ Hs, Entails H_r q) → Entails H q`), `Entails O q ↔ Entails H q`
       holds with 100% soundness and completeness. -/
theorem horn_strengthening_sandwich_exact
    (O H : Ontology) (Hs : List Ontology)
    (hSub : ∀ ax ∈ H, ax ∈ O)
    (hStr : ∀ H_r ∈ Hs, ∀ I, Models I H_r → Models I O)
    (q : Axiom) :
    (Entails H q → Entails O q) ∧
    (Entails O q → ∀ H_r ∈ Hs, Entails H_r q) ∧
    (((∀ H_r ∈ Hs, Entails H_r q) → Entails H q) → (Entails O q ↔ Entails H q)) := by
  have hLo : Entails H q → Entails O q := entails_mono hSub
  have hHi : Entails O q → ∀ H_r ∈ Hs, Entails H_r q :=
    fun hEnt H_r hMem I hModR => hEnt I (hStr H_r hMem I hModR)
  refine ⟨hLo, hHi, ?_⟩
  intro hMeet
  exact ⟨fun hEnt => hMeet (hHi hEnt), hLo⟩

-- ============================================================================
-- 11h. Redundant Edge-Local Filler Skip Exactness
-- ============================================================================

/-- **Theorem 11h (Redundant Edge-Local Filler Skip Exactness)**:
    In Horn-SHIF witness-local completion, if a range or universal filler `f` is
    already present in the target concept's canonical subsumer row `S`, then
    dropping `f` from the edge-local filler list `F` leaves the combined
    witness type set `S ∪ F` identically unchanged. -/
theorem redundant_local_filler_skip_exact
    {α : Type} (S : α → Prop) (f : α) (F : α → Prop)
    (hInS : S f) :
    ∀ x, (S x ∨ (x = f ∨ F x)) ↔ (S x ∨ F x) := by
  intro x
  constructor
  · rintro (hS | rfl | hF)
    · exact Or.inl hS
    · exact Or.inl hInS
    · exact Or.inr hF
  · rintro (hS | hF)
    · exact Or.inl hS
    · exact Or.inr (Or.inr hF)

end SroiqProofs
