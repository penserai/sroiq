import SroiqProofs.Semantics
import SroiqProofs.CountermodelSoundness

/-!
# Real Kernel-Verified Certificates Emitted by `sroiq::certificates`

Contains concrete countermodel and constructive subsumption certificates
generated verbatim by `sroiq-tableau`'s `export_countermodel_lean4` and
`export_constructive_subsumption_lean4`, kernel-checked via `by decide` and
constructive modus ponens, plus an end-to-end instantiation of
`finite_countermodel_refutes_subsumption` showing `O ⊭ B ⊑ A` over ALL
(finite and infinite) SROIQ interpretations.
-/

-- 1. Verbatim output of `export_countermodel_lean4` (SROIQ with AtLeast, Functional, Transitive)
-- SROIQ Kernel-Decidable Finite Countermodel Certificate (Lean 4 Core / Init-only)
-- Domain size: 2 | Kernel-decidable (by decide)
namespace SroiqModel_b_not_sub_a
abbrev Dom := Fin 2
def domElems : List Dom := [⟨0, by decide⟩, ⟨1, by decide⟩]

def C_A_0 (x : Dom) : Bool := decide (x.val ∈ [0])
def C_B_1 (x : Dom) : Bool := decide (x.val ∈ [0, 1])
def R_r_0 (x y : Dom) : Bool := decide ((x.val, y.val) ∈ [(0, 1)])

theorem ax_0_holds : (domElems.all fun x => (! (C_A_0 x)) || (C_B_1 x)) = true := by decide
theorem ax_1_holds : (domElems.all fun x => (! (C_A_0 x)) || (decide ((domElems.filter fun y0 => (R_r_0 x y0) && (C_B_1 y0)).length ≥ 1))) = true := by decide
theorem ax_2_holds : (domElems.all fun x => domElems.all fun y => domElems.all fun z => (! ((R_r_0 x y) && (R_r_0 x z))) || (y == z)) = true := by decide
theorem ax_3_holds : (domElems.all fun x => domElems.all fun y => domElems.all fun z => (! ((R_r_0 x y) && (R_r_0 y z))) || (R_r_0 x z)) = true := by decide

theorem b_not_sub_a_refuted : (domElems.any fun x => C_B_1 x && ! C_A_0 x) = true := by decide
end SroiqModel_b_not_sub_a

-- 2. Verbatim output of `export_constructive_subsumption_lean4`
-- SROIQ Constructive Entailment Proof (Lean 4 Core / Init-only)
namespace SroiqConstructive_a_sub_c
theorem a_sub_c
    (Dom : Type)
    (C_A_0 : Dom → Prop)
    (C_B_1 : Dom → Prop)
    (C_C_2 : Dom → Prop)
    (ax_0 : ∀ x : Dom, C_A_0 x → C_B_1 x)
    (ax_1 : ∀ x : Dom, C_B_1 x ↔ C_C_2 x)
    : ∀ x : Dom, C_A_0 x → C_C_2 x := by
  intro x h0
  have h1 := ax_0 x h0
  have h2 := (ax_1 x).mp h1
  exact h2
end SroiqConstructive_a_sub_c

-- 3. End-to-end semantic refutation via `finite_countermodel_refutes_subsumption`:
-- proves `O ⊭ B ⊑ A` over ALL (finite and infinite) SROIQ interpretations!
namespace SroiqProofs

private def sampleOntology : Ontology :=
  [ .subClassOf (.named 0) (.named 1)
  , .subClassOf (.named 0) (.atLeast 1 (.atomic 0) (.named 1))
  , .functional (.atomic 0)
  , .transitive (.atomic 0)
  ]

private def sampleModel : FinInterpretation 2 (by decide) where
  interpC
    | 0, x => decide (x.val = 0)
    | 1, _ => true
    | _, _ => false
  interpR
    | 0, x, y => decide (x.val = 0 ∧ y.val = 1)
    | _, _, _ => false
  interpI _ := ⟨0, by decide⟩

theorem sample_b_not_sub_a_semantically_refuted :
    ¬ Entails sampleOntology (.subClassOf (.named 1) (.named 0)) :=
  finite_countermodel_refutes_subsumption sampleModel sampleOntology (.named 1) (.named 0)
    (by decide) (by decide)

end SroiqProofs

-- 4. Verbatim Track 5A kernel-replayed full hypertableau & concrete datatype certificates
-- emitted directly by `sroiq_tableau::certificates::{export_verified_subsumption_lean4,
-- export_verified_proof_lean4, export_verified_class_assertion_lean4,
-- export_verified_inconsistency_lean4}` (complete kernel-checked proofs, zero custom assumptions).

-- 4a. Disjunctive modal subsumption (`rcases` branching + existential Skolem witnesses)
namespace SroiqKernel_modal_disj_sub
theorem modal_disj_sub
    (Dom : Type)
    (C_A_0 : Dom → Prop)
    (C_B_1 : Dom → Prop)
    (C_C_2 : Dom → Prop)
    (C_D_3 : Dom → Prop)
    (C_E_4 : Dom → Prop)
    (R_r_0 : Dom → Dom → Prop)
    (R_s_1 : Dom → Dom → Prop)
    (R_t_2 : Dom → Dom → Prop)
    (ax_0 : ∀ x : Dom, (C_A_0 x) → ((∃ y1 : Dom, (R_r_0 x y1) ∧ (C_B_1 y1)) ∨ (∃ y1 : Dom, (R_s_1 x y1) ∧ (C_C_2 y1))))
    (ax_1 : ∀ x y : Dom, (R_r_0 x y) → (R_t_2 x y))
    (ax_2 : ∀ x y : Dom, (R_s_1 x y) → (R_t_2 x y))
    (ax_3 : ∀ x : Dom, (C_A_0 x) → (∀ y0 : Dom, (R_t_2 x y0) → (C_D_3 y0)))
    (ax_4 : ∀ x : Dom, (C_B_1 x) → (C_E_4 x))
    (ax_5 : ∀ x : Dom, (C_C_2 x) → (C_E_4 x))
    : ∀ x0 : Dom, (C_A_0 x0) → (∃ y0 : Dom, (R_t_2 x0 y0) ∧ ((C_D_3 y0) ∧ (C_E_4 y0))) := by
  intro x0 h_sub
  apply Classical.byContradiction
  intro h_not_sup
  have hall_0 : ∀ y : Dom, (R_t_2 x0 y) → ¬ ((C_D_3 y) ∧ (C_E_4 y)) := fun y hr hc => h_not_sup ⟨y, hr, hc⟩
  have h_1 := (ax_0) x0 (h_sub)
  have h_2 := (ax_3) x0 (h_sub)
  rcases h_1 with h_3 | h_4
  ·
    rcases h_3 with ⟨w_5, hr_6, hf_7⟩
    have hr_8 := (ax_1) x0 w_5 (hr_6)
    have h_9 := hall_0 w_5 (hr_8)
    have h_10 := h_2 w_5 (hr_8)
    have h_11 := (ax_4) w_5 (hf_7)
    exact (h_not_sup) (⟨w_5, hr_8, And.intro (h_10) (h_11)⟩)
  ·
    rcases h_4 with ⟨w_5, hr_6, hf_7⟩
    have hr_8 := (ax_2) x0 w_5 (hr_6)
    have h_9 := hall_0 w_5 (hr_8)
    have h_10 := h_2 w_5 (hr_8)
    have h_11 := (ax_5) w_5 (hf_7)
    exact (h_not_sup) (⟨w_5, hr_8, And.intro (h_10) (h_11)⟩)
end SroiqKernel_modal_disj_sub

-- 4b. Full RBox chain + functional + range + disjointness refutation (ZERO axioms!)
namespace SroiqKernel_chain_func_eq_clash
theorem chain_func_eq_clash
    (Dom : Type)
    (C_P_0 : Dom → Prop)
    (C_Q_1 : Dom → Prop)
    (R_r1_0 : Dom → Dom → Prop)
    (R_r2_1 : Dom → Dom → Prop)
    (R_chainRole_2 : Dom → Dom → Prop)
    (ind_alice_0 : Dom)
    (ind_bob1_1 : Dom)
    (ind_bob2_2 : Dom)
    (ind_carol_3 : Dom)
    (ax_0 : ∀ x y z : Dom, (R_r1_0 x y) → (R_r1_0 x z) → y = z)
    (ax_1 : ∀ x0 x1 x2 : Dom, (R_r1_0 x0 x1) → (R_r2_1 x1 x2) → (R_chainRole_2 x0 x2))
    (ax_2 : ∀ x y : Dom, (R_chainRole_2 x y) → (C_P_0 y))
    (ax_3 : (R_r1_0 ind_alice_0 ind_bob1_1))
    (ax_4 : (R_r1_0 ind_alice_0 ind_bob2_2))
    (ax_5 : (R_r2_1 ind_bob2_2 ind_carol_3))
    (ax_6 : (C_Q_1 ind_carol_3))
    (ax_7 : (∀ x : Dom, (C_P_0 x) → (C_Q_1 x) → False))
    : False := by
  have heq_0 : ind_bob1_1 = ind_bob2_2 := (ax_0) ind_alice_0 ind_bob1_1 ind_bob2_2 (ax_3) (ax_4)
  have hr_1 := (ax_1) ind_alice_0 ind_bob2_2 ind_carol_3 (ax_4) (ax_5)
  have h_2 := (ax_2) ind_alice_0 ind_carol_3 (hr_1)
  exact (ax_7) ind_carol_3 (h_2) (ax_6)
end SroiqKernel_chain_func_eq_clash

-- 4c. Qualified `AtMost(1)` cardinality + `Eq.subst` equality transport
namespace SroiqKernel_at_most_one_entails_z
theorem at_most_one_entails_z
    (Dom : Type)
    (C_X_0 : Dom → Prop)
    (C_Y_1 : Dom → Prop)
    (C_Z_2 : Dom → Prop)
    (R_rel_0 : Dom → Dom → Prop)
    (ind_u_0 : Dom)
    (ind_v1_1 : Dom)
    (ind_v2_2 : Dom)
    (ax_0 : (∀ y0 z0 : Dom, (R_rel_0 ind_u_0 y0) → (C_X_0 y0) → (R_rel_0 ind_u_0 z0) → (C_X_0 z0) → y0 = z0))
    (ax_1 : (R_rel_0 ind_u_0 ind_v1_1))
    (ax_2 : (R_rel_0 ind_u_0 ind_v2_2))
    (ax_3 : (C_X_0 ind_v1_1))
    (ax_4 : (C_X_0 ind_v2_2))
    (ax_5 : (C_Y_1 ind_v1_1))
    (ax_6 : ∀ x : Dom, (C_Y_1 x) → (C_Z_2 x))
    : (C_Z_2 ind_v2_2) := by
  apply Classical.byContradiction
  intro h_not_goal
  have heq_0 : ind_v1_1 = ind_v2_2 := ax_0 ind_v1_1 ind_v2_2 (ax_1) (ax_3) (ax_2) (ax_4)
  have h_1 := (ax_6) ind_v1_1 (ax_5)
  have h_2 : ¬ (C_Y_1 ind_v2_2) := fun hc => (h_not_goal) ((ax_6) ind_v2_2 hc)
  have h_3 := Eq.subst (motive := fun _t => (C_Y_1 _t)) (heq_0) (ax_5)
  exact (h_2) (h_3)
end SroiqKernel_at_most_one_entails_z

-- 4d. Concrete `xsd:integer` facet contradiction (`≥ 18 ∧ < 18` via `omega`)
namespace SroiqKernel_adult_minor_facet_clash
theorem adult_minor_facet_clash
    (Dom : Type)
    (C_Adult_0 : Dom → Prop)
    (C_Minor_1 : Dom → Prop)
    (D_age_0 : Dom → Int → Prop)
    (ind_bob_0 : Dom)
    (ax_0 : ∀ x : Dom, (C_Adult_0 x) → (∃ v0 : Int, (D_age_0 x v0) ∧ ((18 : Int) ≤ v0)))
    (ax_1 : ∀ x : Dom, (C_Minor_1 x) → (∀ v0 : Int, (D_age_0 x v0) → (v0 < (18 : Int))))
    (ax_2 : (C_Adult_0 ind_bob_0))
    (ax_3 : (C_Minor_1 ind_bob_0))
    : False := by
  have h_0 := (ax_0) ind_bob_0 (ax_2)
  rcases h_0 with ⟨dv_1, hd_2, hdr_3⟩
  have h_4 := (ax_1) ind_bob_0 (ax_3)
  have hdr_5 := h_4 dv_1 (hd_2)
  omega
end SroiqKernel_adult_minor_facet_clash

-- 4e. Functional data property concrete integer inequality clash (`42 = 99` via `omega`)
namespace SroiqKernel_func_data_int_clash
theorem func_data_int_clash
    (Dom : Type)
    (D_score_0 : Dom → Int → Prop)
    (ind_p5_0 : Dom)
    (ax_0 : ∀ (x : Dom) (v1 v2 : Int), (D_score_0 x v1) → (D_score_0 x v2) → v1 = v2)
    (ax_1 : (D_score_0 ind_p5_0 (42 : Int)))
    (ax_2 : (D_score_0 ind_p5_0 (99 : Int)))
    : False := by
  have hdeq_0 : (42 : Int) = (99 : Int) := (ax_0) ind_p5_0 (42 : Int) (99 : Int) (ax_1) (ax_2)
  omega
end SroiqKernel_func_data_int_clash
