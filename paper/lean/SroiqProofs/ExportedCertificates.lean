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


-- Track 6B Verbatim Exported Kernel-Replayed Certificates (`AtMost(k)`, `Rat`, `Bool`, `String`)

-- SROIQ Kernel-Replayed Proof Certificate (Lean 4 Core / Init-only)
namespace SroiqKernel_at_most_2_pigeonhole
theorem at_most_2_pigeonhole
    (Dom : Type)
    (C_Item_0 : Dom → Prop)
    (R_hasItem_0 : Dom → Dom → Prop)
    (ind_box_0 : Dom)
    (ax_0 : (∃ y0_0 y0_1 y0_2 : Dom, (R_hasItem_0 ind_box_0 y0_0) ∧ (C_Item_0 y0_0) ∧ (R_hasItem_0 ind_box_0 y0_1) ∧ (C_Item_0 y0_1) ∧ (R_hasItem_0 ind_box_0 y0_2) ∧ (C_Item_0 y0_2) ∧ (y0_0 ≠ y0_1) ∧ (y0_0 ≠ y0_2) ∧ (y0_1 ≠ y0_2)))
    (ax_1 : (∀ y0_0 y0_1 y0_2 : Dom, (R_hasItem_0 ind_box_0 y0_0) → (C_Item_0 y0_0) → (R_hasItem_0 ind_box_0 y0_1) → (C_Item_0 y0_1) → (R_hasItem_0 ind_box_0 y0_2) → (C_Item_0 y0_2) → ((y0_0 = y0_1) ∨ (y0_0 = y0_2) ∨ (y0_1 = y0_2))))
    : False := by
  rcases ax_0 with ⟨w_0, w_1, w_2, hr_3, hf_4, hr_5, hf_6, hr_7, hf_8, hne_9, hne_10, hne_11⟩
  have hpig_12 := ax_1 w_0 w_1 w_2 (hr_3) (hf_4) (hr_5) (hf_6) (hr_7) (hf_8)
  rcases hpig_12 with heq_13 | heq_14 | heq_15
  ·
    exact (hne_9) (heq_13)
  ·
    exact (hne_10) (heq_14)
  ·
    exact (hne_11) (heq_15)
end SroiqKernel_at_most_2_pigeonhole

-- SROIQ Kernel-Replayed Proof Certificate (Lean 4 Core / Init-only)
namespace SroiqKernel_at_most_2_forced_merge_z
theorem at_most_2_forced_merge_z
    (Dom : Type)
    (C_Slot_0 : Dom → Prop)
    (C_Gold_1 : Dom → Prop)
    (C_Valuable_2 : Dom → Prop)
    (R_holds_0 : Dom → Dom → Prop)
    (ind_bag_0 : Dom)
    (ind_s1_1 : Dom)
    (ind_s2_2 : Dom)
    (ind_s3_3 : Dom)
    (ax_0 : (∀ y0_0 y0_1 y0_2 : Dom, (R_holds_0 ind_bag_0 y0_0) → (C_Slot_0 y0_0) → (R_holds_0 ind_bag_0 y0_1) → (C_Slot_0 y0_1) → (R_holds_0 ind_bag_0 y0_2) → (C_Slot_0 y0_2) → ((y0_0 = y0_1) ∨ (y0_0 = y0_2) ∨ (y0_1 = y0_2))))
    (ax_1 : (R_holds_0 ind_bag_0 ind_s1_1))
    (ax_2 : (C_Slot_0 ind_s1_1))
    (ax_3 : (R_holds_0 ind_bag_0 ind_s2_2))
    (ax_4 : (C_Slot_0 ind_s2_2))
    (ax_5 : (R_holds_0 ind_bag_0 ind_s3_3))
    (ax_6 : (C_Slot_0 ind_s3_3))
    (ax_7 : (ind_s1_1 ≠ ind_s2_2))
    (ax_8 : (ind_s1_1 ≠ ind_s3_3))
    (ax_9 : (C_Gold_1 ind_s2_2))
    (ax_10 : ∀ x : Dom, (C_Gold_1 x) → (C_Valuable_2 x))
    : (C_Valuable_2 ind_s3_3) := by
  apply Classical.byContradiction
  intro h_not_goal
  have h_0 := (ax_10) ind_s2_2 (ax_9)
  have h_1 : ¬ (C_Gold_1 ind_s3_3) := fun hc => (h_not_goal) ((ax_10) ind_s3_3 hc)
  have hpig_2 := ax_0 ind_s1_1 ind_s2_2 ind_s3_3 (ax_1) (ax_2) (ax_3) (ax_4) (ax_5) (ax_6)
  rcases hpig_2 with heq_3 | heq_4 | heq_5
  ·
    exact (ax_7) (heq_3)
  ·
    exact (ax_8) (heq_4)
  ·
    have h_6 := Eq.subst (motive := fun _t => (C_Gold_1 _t)) (heq_5) (ax_9)
    exact (h_1) (h_6)
end SroiqKernel_at_most_2_forced_merge_z

-- SROIQ Kernel-Replayed Proof Certificate (Lean 4 Core / Init-only)
namespace SroiqKernel_decimal_facet_rat_clash
theorem decimal_facet_rat_clash
    (Dom : Type)
    (C_Premium_0 : Dom → Prop)
    (C_Budget_1 : Dom → Prop)
    (D_price_0 : Dom → Rat → Prop)
    (ind_sku1_0 : Dom)
    (ax_0 : ∀ x : Dom, (C_Premium_0 x) → (∃ v0 : Rat, (D_price_0 x v0) ∧ ((mkRat (11) (4)) ≤ v0)))
    (ax_1 : ∀ x : Dom, (C_Budget_1 x) → (∀ v0 : Rat, (D_price_0 x v0) → (v0 ≤ (mkRat (5) (2)))))
    (ax_2 : (C_Premium_0 ind_sku1_0))
    (ax_3 : (C_Budget_1 ind_sku1_0))
    : False := by
  have h_0 := (ax_0) ind_sku1_0 (ax_2)
  rcases h_0 with ⟨dv_1, hd_2, hdr_3⟩
  have h_4 := (ax_1) ind_sku1_0 (ax_3)
  have hdr_5 := h_4 dv_1 (hd_2)
  exact absurd (Rat.le_trans (hdr_3) (hdr_5)) (by decide)
end SroiqKernel_decimal_facet_rat_clash

-- SROIQ Kernel-Replayed Proof Certificate (Lean 4 Core / Init-only)
namespace SroiqKernel_decimal_strict_boundary_clash
theorem decimal_strict_boundary_clash
    (Dom : Type)
    (C_AtLeastHalf_0 : Dom → Prop)
    (C_BelowHalf_1 : Dom → Prop)
    (D_rate_0 : Dom → Rat → Prop)
    (ind_item_0 : Dom)
    (ax_0 : ∀ x : Dom, (C_AtLeastHalf_0 x) → (∃ v0 : Rat, (D_rate_0 x v0) ∧ ((mkRat (3) (2)) ≤ v0)))
    (ax_1 : ∀ x : Dom, (C_BelowHalf_1 x) → (∀ v0 : Rat, (D_rate_0 x v0) → (v0 < (mkRat (3) (2)))))
    (ax_2 : (C_AtLeastHalf_0 ind_item_0))
    (ax_3 : (C_BelowHalf_1 ind_item_0))
    : False := by
  have h_0 := (ax_0) ind_item_0 (ax_2)
  rcases h_0 with ⟨dv_1, hd_2, hdr_3⟩
  have h_4 := (ax_1) ind_item_0 (ax_3)
  have hdr_5 := h_4 dv_1 (hd_2)
  exact Rat.not_le.mpr (hdr_5) (hdr_3)
end SroiqKernel_decimal_strict_boundary_clash

-- SROIQ Kernel-Replayed Proof Certificate (Lean 4 Core / Init-only)
namespace SroiqKernel_func_data_decimal_clash
theorem func_data_decimal_clash
    (Dom : Type)
    (D_weight_0 : Dom → Rat → Prop)
    (ind_pkg_0 : Dom)
    (ax_0 : ∀ (x : Dom) (v1 v2 : Rat), (D_weight_0 x v1) → (D_weight_0 x v2) → v1 = v2)
    (ax_1 : (D_weight_0 ind_pkg_0 (mkRat (5) (4))))
    (ax_2 : (D_weight_0 ind_pkg_0 (mkRat (3) (2))))
    : False := by
  have hdeq_0 : (mkRat (5) (4)) = (mkRat (3) (2)) := (ax_0) ind_pkg_0 (mkRat (5) (4)) (mkRat (3) (2)) (ax_1) (ax_2)
  exact absurd (hdeq_0) (by decide)
end SroiqKernel_func_data_decimal_clash

-- SROIQ Kernel-Replayed Proof Certificate (Lean 4 Core / Init-only)
namespace SroiqKernel_boolean_complement_clash
theorem boolean_complement_clash
    (Dom : Type)
    (C_Enabled_0 : Dom → Prop)
    (C_Disabled_1 : Dom → Prop)
    (D_active_0 : Dom → Bool → Prop)
    (ind_dev1_0 : Dom)
    (ax_0 : ∀ x : Dom, (C_Enabled_0 x) → (∃ v0 : Bool, (D_active_0 x v0) ∧ (v0 = true)))
    (ax_1 : ∀ x : Dom, (C_Disabled_1 x) → (∀ v0 : Bool, (D_active_0 x v0) → (¬ (v0 = true))))
    (ax_2 : (C_Enabled_0 ind_dev1_0))
    (ax_3 : (C_Disabled_1 ind_dev1_0))
    : False := by
  have h_0 := (ax_0) ind_dev1_0 (ax_2)
  rcases h_0 with ⟨dv_1, hd_2, hdr_3⟩
  have h_4 := (ax_1) ind_dev1_0 (ax_3)
  have hdr_5 := h_4 dv_1 (hd_2)
  cases dv_1 with | false => exact absurd (hdr_3) (by decide) | true => exact absurd (hdr_5) (by decide)
end SroiqKernel_boolean_complement_clash

-- SROIQ Kernel-Replayed Proof Certificate (Lean 4 Core / Init-only)
namespace SroiqKernel_string_length_omega_clash
theorem string_length_omega_clash
    (Dom : Type)
    (C_LongCode_0 : Dom → Prop)
    (C_ShortCode_1 : Dom → Prop)
    (D_code_0 : Dom → String → Prop)
    (ind_rec1_0 : Dom)
    (ax_0 : ∀ x : Dom, (C_LongCode_0 x) → (∃ v0 : String, (D_code_0 x v0) ∧ ((5 : Nat) ≤ (v0).length)))
    (ax_1 : ∀ x : Dom, (C_ShortCode_1 x) → (∀ v0 : String, (D_code_0 x v0) → ((v0).length ≤ (3 : Nat))))
    (ax_2 : (C_LongCode_0 ind_rec1_0))
    (ax_3 : (C_ShortCode_1 ind_rec1_0))
    : False := by
  have h_0 := (ax_0) ind_rec1_0 (ax_2)
  rcases h_0 with ⟨dv_1, hd_2, hdr_3⟩
  have h_4 := (ax_1) ind_rec1_0 (ax_3)
  have hdr_5 := h_4 dv_1 (hd_2)
  omega
end SroiqKernel_string_length_omega_clash

-- SROIQ Kernel-Replayed Proof Certificate (Lean 4 Core / Init-only)
namespace SroiqKernel_string_oneof_length_clash
theorem string_oneof_length_clash
    (Dom : Type)
    (D_tag_0 : Dom → String → Prop)
    (ind_doc1_0 : Dom)
    (ax_0 : (∃ v0 : String, (D_tag_0 ind_doc1_0 v0) ∧ ((v0 = "ok") ∨ (v0 = "no"))))
    (ax_1 : (∀ v0 : String, (D_tag_0 ind_doc1_0 v0) → ((5 : Nat) ≤ (v0).length)))
    : False := by
  rcases ax_0 with ⟨dv_0, hd_1, hdr_2⟩
  have hdr_3 := ax_1 dv_0 (hd_1)
  rcases hdr_2 with hdeq_4 | hdeq_5
  ·
    rw [hdeq_4] at hdr_3; exact absurd (hdr_3) (by decide)
  ·
    rw [hdeq_5] at hdr_3; exact absurd (hdr_3) (by decide)
end SroiqKernel_string_oneof_length_clash

-- SROIQ Kernel-Replayed Proof Certificate (Lean 4 Core / Init-only)
namespace SroiqKernel_func_data_string_clash
theorem func_data_string_clash
    (Dom : Type)
    (D_sku_0 : Dom → String → Prop)
    (ind_e1_0 : Dom)
    (ax_0 : ∀ (x : Dom) (v1 v2 : String), (D_sku_0 x v1) → (D_sku_0 x v2) → v1 = v2)
    (ax_1 : (D_sku_0 ind_e1_0 "alpha"))
    (ax_2 : (D_sku_0 ind_e1_0 "beta"))
    : False := by
  have hdeq_0 : "alpha" = "beta" := (ax_0) ind_e1_0 "alpha" "beta" (ax_1) (ax_2)
  exact absurd (hdeq_0) (by decide)
end SroiqKernel_func_data_string_clash

-- Track 7B verbatim kernel-replayed certificates (arbitrary-k List.Nodup, DateTime, IEEE Double, & Regex DFA)
-- SROIQ Kernel-Replayed Proof Certificate (Lean 4 Core / Init-only)
namespace SroiqKernel_at_most_10_list_nodup
theorem at_most_10_list_nodup
    (Dom : Type)
    (C_Part_0 : Dom → Prop)
    (C_Overloaded_1 : Dom → Prop)
    (R_hasPart_0 : Dom → Dom → Prop)
    (ind_dev1_0 : Dom)
    (ax_0 : (C_Overloaded_1 ind_dev1_0))
    (ax_1 : ∀ x : Dom, (C_Overloaded_1 x) → (∃ ws0 : List Dom, ws0.length = 11 ∧ ws0.Nodup ∧ (∀ y0 ∈ ws0, (R_hasPart_0 x y0) ∧ (C_Part_0 y0))))
    (ax_2 : ∀ x : Dom, (C_Overloaded_1 x) → (∀ ws0 : List Dom, ws0.Nodup → (∀ y0 ∈ ws0, (R_hasPart_0 x y0) ∧ (C_Part_0 y0)) → ws0.length ≤ 10))
    : False := by
  have h_0 := (ax_1) ind_dev1_0 (ax_0)
  have h_1 := (ax_2) ind_dev1_0 (ax_0)
  rcases h_0 with ⟨ws, hlen, hnd, hmem⟩; have hle := h_1 ws hnd hmem; omega
end SroiqKernel_at_most_10_list_nodup


-- SROIQ Kernel-Replayed Proof Certificate (Lean 4 Core / Init-only)
namespace SroiqKernel_at_most_8_lifted_nodup
theorem at_most_8_lifted_nodup
    (Dom : Type)
    (C_Core_0 : Dom → Prop)
    (C_Unit_1 : Dom → Prop)
    (R_hasCore_0 : Dom → Dom → Prop)
    (R_hasUnit_1 : Dom → Dom → Prop)
    (ind_node1_0 : Dom)
    (ax_0 : ∀ x y : Dom, (R_hasCore_0 x y) → (R_hasUnit_1 x y))
    (ax_1 : ∀ x : Dom, (C_Core_0 x) → (C_Unit_1 x))
    (ax_2 : (∃ ws0 : List Dom, ws0.length = 12 ∧ ws0.Nodup ∧ (∀ y0 ∈ ws0, (R_hasCore_0 ind_node1_0 y0) ∧ (C_Core_0 y0))))
    (ax_3 : (∀ ws0 : List Dom, ws0.Nodup → (∀ y0 ∈ ws0, (R_hasUnit_1 ind_node1_0 y0) ∧ (C_Unit_1 y0)) → ws0.length ≤ 8))
    : False := by
  rcases ax_2 with ⟨ws, hlen, hnd, hmem⟩; have hle := ax_3 ws hnd (fun y hy => ⟨(ax_0) ind_node1_0 y (hmem y hy).1, (ax_1) y (hmem y hy).2⟩); omega
end SroiqKernel_at_most_8_lifted_nodup


-- SROIQ Kernel-Replayed Proof Certificate (Lean 4 Core / Init-only)
namespace SroiqKernel_at_most_7_explicit_clique
theorem at_most_7_explicit_clique
    (Dom : Type)
    (C_Item_0 : Dom → Prop)
    (R_links_0 : Dom → Dom → Prop)
    (ind_hub_0 : Dom)
    (ind_m0_1 : Dom)
    (ind_m1_2 : Dom)
    (ind_m2_3 : Dom)
    (ind_m3_4 : Dom)
    (ind_m4_5 : Dom)
    (ind_m5_6 : Dom)
    (ind_m6_7 : Dom)
    (ind_m7_8 : Dom)
    (ax_0 : (R_links_0 ind_hub_0 ind_m0_1))
    (ax_1 : (C_Item_0 ind_m0_1))
    (ax_2 : (R_links_0 ind_hub_0 ind_m1_2))
    (ax_3 : (C_Item_0 ind_m1_2))
    (ax_4 : (R_links_0 ind_hub_0 ind_m2_3))
    (ax_5 : (C_Item_0 ind_m2_3))
    (ax_6 : (R_links_0 ind_hub_0 ind_m3_4))
    (ax_7 : (C_Item_0 ind_m3_4))
    (ax_8 : (R_links_0 ind_hub_0 ind_m4_5))
    (ax_9 : (C_Item_0 ind_m4_5))
    (ax_10 : (R_links_0 ind_hub_0 ind_m5_6))
    (ax_11 : (C_Item_0 ind_m5_6))
    (ax_12 : (R_links_0 ind_hub_0 ind_m6_7))
    (ax_13 : (C_Item_0 ind_m6_7))
    (ax_14 : (R_links_0 ind_hub_0 ind_m7_8))
    (ax_15 : (C_Item_0 ind_m7_8))
    (ax_16 : (ind_m0_1 ≠ ind_m1_2) ∧ (ind_m0_1 ≠ ind_m2_3) ∧ (ind_m0_1 ≠ ind_m3_4) ∧ (ind_m0_1 ≠ ind_m4_5) ∧ (ind_m0_1 ≠ ind_m5_6) ∧ (ind_m0_1 ≠ ind_m6_7) ∧ (ind_m0_1 ≠ ind_m7_8) ∧ (ind_m1_2 ≠ ind_m2_3) ∧ (ind_m1_2 ≠ ind_m3_4) ∧ (ind_m1_2 ≠ ind_m4_5) ∧ (ind_m1_2 ≠ ind_m5_6) ∧ (ind_m1_2 ≠ ind_m6_7) ∧ (ind_m1_2 ≠ ind_m7_8) ∧ (ind_m2_3 ≠ ind_m3_4) ∧ (ind_m2_3 ≠ ind_m4_5) ∧ (ind_m2_3 ≠ ind_m5_6) ∧ (ind_m2_3 ≠ ind_m6_7) ∧ (ind_m2_3 ≠ ind_m7_8) ∧ (ind_m3_4 ≠ ind_m4_5) ∧ (ind_m3_4 ≠ ind_m5_6) ∧ (ind_m3_4 ≠ ind_m6_7) ∧ (ind_m3_4 ≠ ind_m7_8) ∧ (ind_m4_5 ≠ ind_m5_6) ∧ (ind_m4_5 ≠ ind_m6_7) ∧ (ind_m4_5 ≠ ind_m7_8) ∧ (ind_m5_6 ≠ ind_m6_7) ∧ (ind_m5_6 ≠ ind_m7_8) ∧ (ind_m6_7 ≠ ind_m7_8))
    (ax_17 : (∀ ws0 : List Dom, ws0.Nodup → (∀ y0 ∈ ws0, (R_links_0 ind_hub_0 y0) ∧ (C_Item_0 y0)) → ws0.length ≤ 7))
    : False := by
  have hnd : ([ind_m0_1, ind_m1_2, ind_m2_3, ind_m3_4, ind_m4_5, ind_m5_6, ind_m6_7, ind_m7_8]).Nodup := List.Pairwise.cons (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact ax_16.1; exact ax_16.2.1; exact ax_16.2.2.1; exact ax_16.2.2.2.1; exact ax_16.2.2.2.2.1; exact ax_16.2.2.2.2.2.1; exact ax_16.2.2.2.2.2.2.1) (List.Pairwise.cons (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl; exact ax_16.2.2.2.2.2.2.2.1; exact ax_16.2.2.2.2.2.2.2.2.1; exact ax_16.2.2.2.2.2.2.2.2.2.1; exact ax_16.2.2.2.2.2.2.2.2.2.2.1; exact ax_16.2.2.2.2.2.2.2.2.2.2.2.1; exact ax_16.2.2.2.2.2.2.2.2.2.2.2.2.1) (List.Pairwise.cons (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl; exact ax_16.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact ax_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact ax_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact ax_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact ax_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (List.Pairwise.cons (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl; exact ax_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact ax_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact ax_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact ax_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (List.Pairwise.cons (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl; exact ax_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact ax_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact ax_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (List.Pairwise.cons (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl; exact ax_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact ax_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (List.Pairwise.cons (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl; exact ax_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) (List.Pairwise.cons (by simp) List.Pairwise.nil))))))); have hmem : ∀ y ∈ [ind_m0_1, ind_m1_2, ind_m2_3, ind_m3_4, ind_m4_5, ind_m5_6, ind_m6_7, ind_m7_8], (R_links_0 ind_hub_0 y) ∧ (C_Item_0 y) := (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact ⟨ax_0, ax_1⟩; exact ⟨ax_2, ax_3⟩; exact ⟨ax_4, ax_5⟩; exact ⟨ax_6, ax_7⟩; exact ⟨ax_8, ax_9⟩; exact ⟨ax_10, ax_11⟩; exact ⟨ax_12, ax_13⟩; exact ⟨ax_14, ax_15⟩); have hle := ax_17 [ind_m0_1, ind_m1_2, ind_m2_3, ind_m3_4, ind_m4_5, ind_m5_6, ind_m6_7, ind_m7_8] hnd hmem; simp only [List.length_cons, List.length_nil] at hle; omega
end SroiqKernel_at_most_7_explicit_clique


-- SROIQ Kernel-Replayed Proof Certificate (Lean 4 Core / Init-only)
namespace SroiqKernel_datetime_tz_omega_clash
theorem datetime_tz_omega_clash
    (Dom : Type)
    (D_createdAt_0 : Dom → Int → Prop)
    (ind_ev1_0 : Dom)
    (ax_0 : ∀ (x : Dom) (v : Int), (D_createdAt_0 x v) → ((63947530800000000000 : Int) ≤ v))
    (ax_1 : (D_createdAt_0 ind_ev1_0 (63947527200000000000 : Int)))
    : False := by
  have hdr_0 := (ax_0) ind_ev1_0 (63947527200000000000 : Int) (ax_1)
  have hbot_1 : False := by omega
  exact hbot_1
end SroiqKernel_datetime_tz_omega_clash


-- SROIQ Kernel-Replayed Proof Certificate (Lean 4 Core / Init-only)
namespace SroiqKernel_double_discrete_gap_clash
theorem double_discrete_gap_clash
    (Dom : Type)
    (D_score_0 : Dom → Int → Prop)
    (ind_s1_0 : Dom)
    (ax_0 : (∃ v0 : Int, (D_score_0 ind_s1_0 v0) ∧ (((13830554455654793216 : Int) < v0) ∧ (v0 < (13830554455654793217 : Int)))))
    : False := by
  rcases ax_0 with ⟨dv_0, hd_1, hdr_2⟩
  omega
end SroiqKernel_double_discrete_gap_clash


-- SROIQ Kernel-Replayed Proof Certificate (Lean 4 Core / Init-only)
namespace SroiqKernel_string_pattern_oneof_clash
  -- Compiled XSD regex DFA #0 for pattern "[A-Z]{2}-[0-9]{3}"
  private def dfa_0_step (q : Nat) (c : Char) : Nat :=
    match q with
    | 1 => if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then 2 else 0
    | 2 => if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then 3 else 0
    | 3 => if c.toNat = 45 then 4 else 0
    | 4 => if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then 5 else 0
    | 5 => if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then 6 else 0
    | 6 => if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then 7 else 0
    | _ => 0
  private def dfa_0_accept (q : Nat) : Bool :=
    match q with
    | 7 => true
    | _ => false
  private def dfa_0_run : Nat → List Char → Nat
    | q, [] => q
    | q, c :: cs => dfa_0_run (dfa_0_step q c) cs
  private def dfa_0_match (s : String) : Bool := dfa_0_accept (dfa_0_run 1 s.toList)
theorem string_pattern_oneof_clash
    (Dom : Type)
    (D_code_0 : Dom → String → Prop)
    (ind_p1_0 : Dom)
    (ax_0 : (∃ v0 : String, (D_code_0 ind_p1_0 v0) ∧ ((dfa_0_match v0 = true) ∧ ((v0 = "ab-123") ∨ (v0 = "ZZ-99")))))
    : False := by
  rcases ax_0 with ⟨dv_0, hd_1, hdr_2⟩
  have hdr_3 := hdr_2.1
  have hdr_4 := hdr_2.2
  rcases hdr_4 with hdeq_5 | hdeq_6
  ·
    rw [hdeq_5] at hdr_2; exact absurd (hdr_2) (by decide)
  ·
    rw [hdeq_6] at hdr_2; exact absurd (hdr_2) (by decide)
end SroiqKernel_string_pattern_oneof_clash


-- SROIQ Kernel-Replayed Proof Certificate (Lean 4 Core / Init-only)
namespace SroiqKernel_string_pattern_disjoint_clash
  -- Compiled XSD regex DFA #0 for pattern "[a-z]+"
  private def dfa_0_step (q : Nat) (c : Char) : Nat :=
    match q with
    | 1 => if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then 2 else 0
    | 2 => if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then 2 else 0
    | _ => 0
  private def dfa_0_accept (q : Nat) : Bool :=
    match q with
    | 2 => true
    | _ => false
  private def dfa_0_run : Nat → List Char → Nat
    | q, [] => q
    | q, c :: cs => dfa_0_run (dfa_0_step q c) cs
  private def dfa_0_match (s : String) : Bool := dfa_0_accept (dfa_0_run 1 s.toList)
  -- Compiled XSD regex DFA #1 for pattern "[0-9]+"
  private def dfa_1_step (q : Nat) (c : Char) : Nat :=
    match q with
    | 1 => if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then 2 else 0
    | 2 => if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then 2 else 0
    | _ => 0
  private def dfa_1_accept (q : Nat) : Bool :=
    match q with
    | 2 => true
    | _ => false
  private def dfa_1_run : Nat → List Char → Nat
    | q, [] => q
    | q, c :: cs => dfa_1_run (dfa_1_step q c) cs
  private def dfa_1_match (s : String) : Bool := dfa_1_accept (dfa_1_run 1 s.toList)
  private def prod_inv_0_1 (q1 q2 : Nat) : Bool :=
    match q1, q2 with
    | 1, 1 => true
    | 0, 0 => true
    | 0, 2 => true
    | 2, 0 => true
    | _, _ => false
  private theorem prod_step_0_1 (q1 q2 : Nat) (c : Char) (h : prod_inv_0_1 q1 q2 = true) : prod_inv_0_1 (dfa_0_step q1 c) (dfa_1_step q2 c) = true := by
    unfold prod_inv_0_1 at h
    split at h
    · simp only [dfa_0_step, dfa_1_step]; (repeat (split <;> try (first | decide | rfl | omega))); try (first | decide | rfl | omega)
    · simp only [dfa_0_step, dfa_1_step]; decide
    · simp only [dfa_0_step, dfa_1_step]; (repeat (split <;> try (first | decide | rfl | omega))); try (first | decide | rfl | omega)
    · simp only [dfa_0_step, dfa_1_step]; (repeat (split <;> try (first | decide | rfl | omega))); try (first | decide | rfl | omega)
    · cases h
  private theorem prod_run_0_1 : ∀ (cs : List Char) (q1 q2 : Nat), prod_inv_0_1 q1 q2 = true → prod_inv_0_1 (dfa_0_run q1 cs) (dfa_1_run q2 cs) = true
    | [], _, _, h => h
    | c :: cs, q1, q2, h => prod_run_0_1 cs _ _ (prod_step_0_1 q1 q2 c h)
  private theorem prod_disjoint_0_1 (q1 q2 : Nat) (h : prod_inv_0_1 q1 q2 = true) (ha1 : dfa_0_accept q1 = true) (ha2 : dfa_1_accept q2 = true) : False := by
    unfold prod_inv_0_1 at h
    split at h
    · first | exact absurd ha1 (by decide) | exact absurd ha2 (by decide)
    · first | exact absurd ha1 (by decide) | exact absurd ha2 (by decide)
    · first | exact absurd ha1 (by decide) | exact absurd ha2 (by decide)
    · first | exact absurd ha1 (by decide) | exact absurd ha2 (by decide)
    · cases h
theorem string_pattern_disjoint_clash
    (Dom : Type)
    (D_token_0 : Dom → String → Prop)
    (ind_t1_0 : Dom)
    (ax_0 : (∃ v0 : String, (D_token_0 ind_t1_0 v0) ∧ (dfa_0_match v0 = true)))
    (ax_1 : ∀ (x : Dom) (v : String), (D_token_0 x v) → (dfa_1_match v = true))
    : False := by
  rcases ax_0 with ⟨dv_0, hd_1, hdr_2⟩
  have hdr_3 := (ax_1) ind_t1_0 dv_0 (hd_1)
  exact prod_disjoint_0_1 _ _ (prod_run_0_1 (dv_0).toList 1 1 rfl) (hdr_2) (hdr_3)
end SroiqKernel_string_pattern_disjoint_clash


-- SROIQ Kernel-Replayed Proof Certificate (Lean 4 Core / Init-only)
namespace SroiqKernel_string_pattern_minlen_clash
  -- Compiled XSD regex DFA #0 for pattern "[a-z]{1,3}"
  private def dfa_0_step (q : Nat) (c : Char) : Nat :=
    match q with
    | 1 => if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then 2 else 0
    | 2 => if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then 3 else 0
    | 3 => if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then 4 else 0
    | _ => 0
  private def dfa_0_accept (q : Nat) : Bool :=
    match q with
    | 2 => true
    | 3 => true
    | 4 => true
    | _ => false
  private def dfa_0_run : Nat → List Char → Nat
    | q, [] => q
    | q, c :: cs => dfa_0_run (dfa_0_step q c) cs
  private def dfa_0_match (s : String) : Bool := dfa_0_accept (dfa_0_run 1 s.toList)
  private def dfa_0_max_rem (q : Nat) : Int :=
    match q with
    | 1 => 3
    | 2 => 2
    | 3 => 1
    | 4 => 0
    | _ => -1
  private theorem dfa_0_len_bound : ∀ (cs : List Char) (q : Nat), dfa_0_accept (dfa_0_run q cs) = true → (cs.length : Int) ≤ dfa_0_max_rem q
    | [], q, ha => by
      unfold dfa_0_run dfa_0_accept at ha
      split at ha
      · decide
      · decide
      · decide
      · cases ha
    | c :: cs, q, ha => by
      have ih := dfa_0_len_bound cs (dfa_0_step q c) ha
      have hstep : dfa_0_max_rem (dfa_0_step q c) + 1 ≤ dfa_0_max_rem q ∨ dfa_0_max_rem (dfa_0_step q c) < 0 := by
        match q with
        | 0 => simp only [dfa_0_step, dfa_0_max_rem]; omega
        | 1 => simp only [dfa_0_step]; (repeat (split <;> try (simp only [dfa_0_max_rem]; omega))); try (simp only [dfa_0_max_rem]; omega)
        | 2 => simp only [dfa_0_step]; (repeat (split <;> try (simp only [dfa_0_max_rem]; omega))); try (simp only [dfa_0_max_rem]; omega)
        | 3 => simp only [dfa_0_step]; (repeat (split <;> try (simp only [dfa_0_max_rem]; omega))); try (simp only [dfa_0_max_rem]; omega)
        | 4 => simp only [dfa_0_step, dfa_0_max_rem]; omega
        | _ + 5 => right; simp [dfa_0_step, dfa_0_max_rem]
      simp only [List.length_cons]; omega
theorem string_pattern_minlen_clash
    (Dom : Type)
    (D_tag_0 : Dom → String → Prop)
    (ind_g1_0 : Dom)
    (ax_0 : (∃ v0 : String, (D_tag_0 ind_g1_0 v0) ∧ (dfa_0_match v0 = true)))
    (ax_1 : ∀ (x : Dom) (v : String), (D_tag_0 x v) → ((4 : Nat) ≤ (v).length))
    : False := by
  rcases ax_0 with ⟨dv_0, hd_1, hdr_2⟩
  have hdr_3 := (ax_1) ind_g1_0 dv_0 (hd_1)
  have h_len : ((dv_0).toList.length : Int) ≤ (3 : Int) := dfa_0_len_bound (dv_0).toList 1 (hdr_2); have h_eq : (dv_0).toList.length = (dv_0).length := String.length_toList; have _ := hdr_3; omega
end SroiqKernel_string_pattern_minlen_clash

-- ============================================================================
-- Track 12 Verbatim Kernel-Replayed Certificates (Unzoned DateTime ±14h,
-- xsd:hexBinary, xsd:base64Binary, Cyclic Multi-Pattern + Length DP,
-- Finite-Population Cancellation, & Functional Fibre Divisibility)
-- ============================================================================

-- === CERT 1: UNZONED DATETIME ===
-- SROIQ Kernel-Replayed Proof Certificate (Lean 4 Core / Init-only)
namespace SroiqKernel_datetime_unzoned_partial_clash
theorem datetime_unzoned_partial_clash
    (Dom : Type)
    (C_A_0 : Dom → Prop)
    (D_ts_0 : Dom → (Int × Bool) → Prop)
    (ind_x_0 : Dom)
    (ax_0 : ∀ x : Dom, (C_A_0 x) → (∃ v0 : (Int × Bool), (D_ts_0 x v0) ∧ (if (v0).2 = true then (63902944800000000000 : Int) ≤ (v0).1 else (63902995200000000000 : Int) < (v0).1)))
    (ax_1 : ∀ x : Dom, (C_A_0 x) → (∀ v0 : (Int × Bool), (D_ts_0 x v0) → (if (v0).2 = false then (v0).1 ≤ (63902980800000000000 : Int) else (v0).1 < (63902930400000000000 : Int))))
    (ax_2 : (C_A_0 ind_x_0))
    : False := by
  have h_0 := (ax_0) ind_x_0 (ax_2)
  rcases h_0 with ⟨dv_1, hd_2, hdr_3⟩
  have h_4 := (ax_1) ind_x_0 (ax_2)
  have hdr_5 := h_4 dv_1 (hd_2)
  cases htz : (dv_1).2 <;> simp only [htz, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at * <;> first | omega | (exfalso; decide)
end SroiqKernel_datetime_unzoned_partial_clash

-- === CERT 2: HEX BINARY ===
-- SROIQ Kernel-Replayed Proof Certificate (Lean 4 Core / Init-only)
namespace SroiqKernel_hex_binary_oneof_len_clash
theorem hex_binary_oneof_len_clash
    (Dom : Type)
    (C_HexItem_0 : Dom → Prop)
    (D_digest_0 : Dom → (List Nat) → Prop)
    (ind_item1_0 : Dom)
    (ax_0 : ∀ x : Dom, (C_HexItem_0 x) → (∃ v0 : (List Nat), (D_digest_0 x v0) ∧ ((v0 = ([10, 255] : List Nat)) ∨ (v0 = ([222, 173, 190, 239] : List Nat)))))
    (ax_1 : ∀ x : Dom, (C_HexItem_0 x) → (∀ v0 : (List Nat), (D_digest_0 x v0) → ((5 : Nat) ≤ (v0).length)))
    (ax_2 : (C_HexItem_0 ind_item1_0))
    : False := by
  have h_0 := (ax_0) ind_item1_0 (ax_2)
  rcases h_0 with ⟨dv_1, hd_2, hdr_3⟩
  have h_4 := (ax_1) ind_item1_0 (ax_2)
  have hdr_5 := h_4 dv_1 (hd_2)
  rcases hdr_3 with hdeq_6 | hdeq_7
  ·
    rw [hdeq_6] at hdr_5; exact absurd (hdr_5) (by decide)
  ·
    rw [hdeq_7] at hdr_5; exact absurd (hdr_5) (by decide)
end SroiqKernel_hex_binary_oneof_len_clash

-- === CERT 3: BASE64 BINARY ===
-- SROIQ Kernel-Replayed Proof Certificate (Lean 4 Core / Init-only)
namespace SroiqKernel_base64_binary_func_clash
theorem base64_binary_func_clash
    (Dom : Type)
    (D_token_0 : Dom → (List Nat) → Prop)
    (ind_tok1_0 : Dom)
    (ax_0 : ∀ (x : Dom) (v1 v2 : (List Nat)), (D_token_0 x v1) → (D_token_0 x v2) → v1 = v2)
    (ax_1 : (D_token_0 ind_tok1_0 ([1, 2] : List Nat)))
    (ax_2 : (D_token_0 ind_tok1_0 ([1, 3] : List Nat)))
    : False := by
  have hdeq_0 : ([1, 2] : List Nat) = ([1, 3] : List Nat) := (ax_0) ind_tok1_0 ([1, 2] : List Nat) ([1, 3] : List Nat) (ax_1) (ax_2)
  exact absurd (hdeq_0) (by decide)
end SroiqKernel_base64_binary_func_clash

-- === CERT 4: CYCLIC MULTI PATTERN ===
-- SROIQ Kernel-Replayed Proof Certificate (Lean 4 Core / Init-only)
namespace SroiqKernel_cyclic_multi_pattern_len_clash
  -- Compiled XSD regex DFA #0 for pattern "(ab)*"
  private def dfa_0_step (q : Nat) (c : Char) : Nat :=
    match q with
    | 1 => if c.toNat = 97 then 2 else 0
    | 2 => if c.toNat = 98 then 1 else 0
    | _ => 0
  private def dfa_0_accept (q : Nat) : Bool :=
    match q with
    | 1 => true
    | _ => false
  private def dfa_0_run : Nat → List Char → Nat
    | q, [] => q
    | q, c :: cs => dfa_0_run (dfa_0_step q c) cs
  private def dfa_0_match (s : String) : Bool := dfa_0_accept (dfa_0_run 1 s.toList)
  -- Compiled XSD regex DFA #1 for pattern "(abc)*"
  private def dfa_1_step (q : Nat) (c : Char) : Nat :=
    match q with
    | 1 => if c.toNat = 97 then 2 else 0
    | 2 => if c.toNat = 98 then 3 else 0
    | 3 => if c.toNat = 99 then 1 else 0
    | _ => 0
  private def dfa_1_accept (q : Nat) : Bool :=
    match q with
    | 1 => true
    | _ => false
  private def dfa_1_run : Nat → List Char → Nat
    | q, [] => q
    | q, c :: cs => dfa_1_run (dfa_1_step q c) cs
  private def dfa_1_match (s : String) : Bool := dfa_1_accept (dfa_1_run 1 s.toList)
  private def dp_p0_1_1_5_reach (q1 q2 : Nat) : Bool :=
    match q1, q2 with
    | 1, 1 => true
    | 0, 0 => true
    | 2, 2 => true
    | 1, 3 => true
    | 2, 0 => true
    | 0, 1 => true
    | 1, 0 => true
    | 0, 2 => true
    | 0, 3 => true
    | _, _ => false
  private def dp_p0_1_1_5_ok (q1 q2 r : Nat) : Bool :=
    match q1, q2, r with
    | 1, 1, 0 => true
    | _, _, _ => false
  private theorem dp_p0_1_1_5_rstep (q1 q2 : Nat) (c : Char) (h : dp_p0_1_1_5_reach q1 q2 = true) : dp_p0_1_1_5_reach (dfa_0_step q1 c) (dfa_1_step q2 c) = true := by
    unfold dp_p0_1_1_5_reach at h
    split at h
    · simp only [dfa_0_step, dfa_1_step]; (repeat (split <;> try (first | decide | rfl | omega))); try (first | decide | rfl | omega)
    · simp only [dfa_0_step, dfa_1_step]; decide
    · simp only [dfa_0_step, dfa_1_step]; (repeat (split <;> try (first | decide | rfl | omega))); try (first | decide | rfl | omega)
    · simp only [dfa_0_step, dfa_1_step]; (repeat (split <;> try (first | decide | rfl | omega))); try (first | decide | rfl | omega)
    · simp only [dfa_0_step, dfa_1_step]; (repeat (split <;> try (first | decide | rfl | omega))); try (first | decide | rfl | omega)
    · simp only [dfa_0_step, dfa_1_step]; (repeat (split <;> try (first | decide | rfl | omega))); try (first | decide | rfl | omega)
    · simp only [dfa_0_step, dfa_1_step]; (repeat (split <;> try (first | decide | rfl | omega))); try (first | decide | rfl | omega)
    · simp only [dfa_0_step, dfa_1_step]; (repeat (split <;> try (first | decide | rfl | omega))); try (first | decide | rfl | omega)
    · simp only [dfa_0_step, dfa_1_step]; (repeat (split <;> try (first | decide | rfl | omega))); try (first | decide | rfl | omega)
    · cases h
  private theorem dp_p0_1_1_5_step (q1 q2 r : Nat) (c : Char) (hreach : dp_p0_1_1_5_reach q1 q2 = true) (hr : r < 5) (h : dp_p0_1_1_5_ok (dfa_0_step q1 c) (dfa_1_step q2 c) r = true) : dp_p0_1_1_5_ok q1 q2 (r + 1) = true := by
    unfold dp_p0_1_1_5_reach at hreach
    split at hreach
    · match r, hr, h with
      | 0, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 1, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 2, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 3, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 4, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | _ + 5, hr, _ => omega
    · match r, hr, h with
      | 0, _, h => simp only [dfa_0_step, dfa_1_step] at h; exact absurd h (by decide)
      | 1, _, h => simp only [dfa_0_step, dfa_1_step] at h; exact absurd h (by decide)
      | 2, _, h => simp only [dfa_0_step, dfa_1_step] at h; exact absurd h (by decide)
      | 3, _, h => simp only [dfa_0_step, dfa_1_step] at h; exact absurd h (by decide)
      | 4, _, h => simp only [dfa_0_step, dfa_1_step] at h; exact absurd h (by decide)
      | _ + 5, hr, _ => omega
    · match r, hr, h with
      | 0, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 1, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 2, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 3, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 4, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | _ + 5, hr, _ => omega
    · match r, hr, h with
      | 0, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 1, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 2, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 3, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 4, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | _ + 5, hr, _ => omega
    · match r, hr, h with
      | 0, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 1, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 2, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 3, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 4, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | _ + 5, hr, _ => omega
    · match r, hr, h with
      | 0, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 1, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 2, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 3, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 4, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | _ + 5, hr, _ => omega
    · match r, hr, h with
      | 0, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 1, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 2, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 3, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 4, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | _ + 5, hr, _ => omega
    · match r, hr, h with
      | 0, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 1, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 2, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 3, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 4, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | _ + 5, hr, _ => omega
    · match r, hr, h with
      | 0, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 1, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 2, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 3, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | 4, _, h => simp only [dfa_0_step, dfa_1_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))
      | _ + 5, hr, _ => omega
    · cases hreach
  private theorem dp_p0_1_1_5_run : ∀ (cs : List Char) (q1 q2 : Nat), dp_p0_1_1_5_reach q1 q2 = true → cs.length ≤ 5 → dfa_0_accept (dfa_0_run q1 cs) = true → dfa_1_accept (dfa_1_run q2 cs) = true → dp_p0_1_1_5_ok q1 q2 cs.length = true
    | [], q1, q2, hreach, _, ha1, ha2 => by
      unfold dp_p0_1_1_5_reach at hreach
      split at hreach
      · rfl
      · first | exact absurd ha1 (by decide) | exact absurd ha2 (by decide)
      · first | exact absurd ha1 (by decide) | exact absurd ha2 (by decide)
      · first | exact absurd ha1 (by decide) | exact absurd ha2 (by decide)
      · first | exact absurd ha1 (by decide) | exact absurd ha2 (by decide)
      · first | exact absurd ha1 (by decide) | exact absurd ha2 (by decide)
      · first | exact absurd ha1 (by decide) | exact absurd ha2 (by decide)
      · first | exact absurd ha1 (by decide) | exact absurd ha2 (by decide)
      · first | exact absurd ha1 (by decide) | exact absurd ha2 (by decide)
      · cases hreach
    | c :: cs, q1, q2, hreach, hle, ha1, ha2 => by
      have ih := dp_p0_1_1_5_run cs (dfa_0_step q1 c) (dfa_1_step q2 c) (dp_p0_1_1_5_rstep q1 q2 c hreach) (by simp only [List.length_cons] at hle; omega) ha1 ha2
      exact dp_p0_1_1_5_step q1 q2 cs.length c hreach (by simp only [List.length_cons] at hle; omega) ih
  private theorem dp_p0_1_1_5_unsat : ∀ k : Fin 6, (1 : Nat) ≤ k.val → dp_p0_1_1_5_ok 1 1 k.val = false := by decide
theorem cyclic_multi_pattern_len_clash
    (Dom : Type)
    (C_Code_0 : Dom → Prop)
    (D_code_0 : Dom → String → Prop)
    (ind_c1_0 : Dom)
    (ax_0 : ∀ x : Dom, (C_Code_0 x) → (∃ v0 : String, (D_code_0 x v0) ∧ ((dfa_0_match v0 = true) ∧ ((1 : Nat) ≤ (v0).length))))
    (ax_1 : ∀ x : Dom, (C_Code_0 x) → (∀ v0 : String, (D_code_0 x v0) → ((dfa_1_match v0 = true) ∧ ((v0).length ≤ (5 : Nat)))))
    (ax_2 : (C_Code_0 ind_c1_0))
    : False := by
  have h_0 := (ax_0) ind_c1_0 (ax_2)
  rcases h_0 with ⟨dv_1, hd_2, hdr_3⟩
  have h_4 := (ax_1) ind_c1_0 (ax_2)
  have hdr_5 := h_4 dv_1 (hd_2)
  have h_eq : (dv_1).toList.length = (dv_1).length := String.length_toList; have h_max_len := hdr_5.2; have h_min_len := hdr_3.2; have h_can := dp_p0_1_1_5_run (dv_1).toList 1 1 rfl (by omega) (hdr_3.1) (hdr_5.1); have h_no := dp_p0_1_1_5_unsat ⟨(dv_1).toList.length, by omega⟩ (by dsimp; omega); exact absurd h_can (by rw [h_no]; decide)
end SroiqKernel_cyclic_multi_pattern_len_clash

-- === CERT 5: POPULATION CANCELLATION ===
-- Auto-generated by SROIQ kernel_cert (Track 12: Population Cancellation)
-- Target: Lean 4 (core Init only, zero Mathlib, zero gaps, zero custom assumptions)
namespace SroiqKernel_population_cancellation_empty_e
  private theorem fin_pigeonhole :
      ∀ (n : Nat) (f : Fin (n + 1) → Fin n),
        ∃ i j : Fin (n + 1), i.val < j.val ∧ f i = f j
    | 0, f => Fin.elim0 (f ⟨0, by omega⟩)
    | n + 1, f => by
        by_cases hlast : ∃ i : Fin (n + 1), f ⟨i.val, by omega⟩ = f ⟨n + 1, by omega⟩
        · rcases hlast with ⟨i, hi⟩
          exact ⟨⟨i.val, by omega⟩, ⟨n + 1, by omega⟩, i.isLt, hi⟩
        · have hne_last : ∀ i : Fin (n + 1), f ⟨i.val, by omega⟩ ≠ f ⟨n + 1, by omega⟩ :=
            fun i heq => hlast ⟨i, heq⟩
          let val0 := (f ⟨n + 1, by omega⟩).val
          let punch : Fin (n + 1) → Fin n := fun i =>
            let v := (f ⟨i.val, by omega⟩).val
            if hlt : v < val0 then
              ⟨v, by have hv0 : val0 ≤ n := Nat.lt_succ_iff.mp (f ⟨n + 1, by omega⟩).isLt; omega⟩
            else
              ⟨v - 1, by have hne : v ≠ val0 := fun heq => hne_last i (Fin.ext heq); have hv : v < n + 1 := (f ⟨i.val, by omega⟩).isLt; omega⟩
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

  private theorem pop_cancel_empty {Dom : Type} {W S E : Dom → Prop}
      (hS : ∀ x, S x → W x) (hE : ∀ x, E x → W x) (hDisj : ∀ x, S x → E x → False)
      {n : Nat} (e : {x // W x} → Fin n) (he : Function.Injective e)
      (g : {x // W x} → {x // S x}) (hg : Function.Injective g) : ∀ x, ¬ E x := by
    intro x hxE
    let h : {y // W y} → {y // W y} := fun y => ⟨(g y).val, hS _ (g y).property⟩
    have hh : Function.Injective h := fun a b hab =>
      hg (Subtype.ext (congrArg (Subtype.val : {y // W y} → Dom) hab))
    rcases fin_pigeonhole n (fun k : Fin (n + 1) => e (iterFn h k.val ⟨x, hE x hxE⟩)) with ⟨i, j, hij, heq⟩
    have hiter : iterFn h i.val ⟨x, hE x hxE⟩ = iterFn h j.val ⟨x, hE x hxE⟩ := he heq
    have hsplit : j.val = i.val + (j.val - i.val) := by omega
    rw [hsplit, iterFn_add] at hiter
    have hfix := iterFn_cancel hh i.val hiter
    have hpos : ∃ d, j.val - i.val = d + 1 := ⟨j.val - i.val - 1, by omega⟩
    rcases hpos with ⟨d, hd⟩
    rw [hd] at hfix
    have hval : (g (iterFn h d ⟨x, hE x hxE⟩)).val = x :=
      (congrArg (Subtype.val : {y // W y} → Dom) hfix).symm
    exact hDisj x (hval ▸ (g (iterFn h d ⟨x, hE x hxE⟩)).property) hxE

  private theorem inj_of_inc {Dom : Type} {A B : Dom → Prop} (hsub : ∀ x, A x → B x) :
      ∃ f : {x // A x} → {x // B x}, Function.Injective f :=
    ⟨fun x => ⟨x.val, hsub x.val x.property⟩, fun _ _ h =>
      Subtype.ext (congrArg (Subtype.val : {x // B x} → Dom) h)⟩

  private theorem inj_of_rel {Dom : Type} {A B : Dom → Prop} {R : Dom → Dom → Prop}
      (htot : ∀ x, A x → ∃ y, R x y ∧ B y)
      (hinvf : ∀ x₁ x₂ y, R x₁ y → R x₂ y → x₁ = x₂) :
      ∃ f : {x // A x} → {x // B x}, Function.Injective f := by
    classical
    refine ⟨fun x => ⟨Classical.choose (htot x.val x.property), (Classical.choose_spec (htot x.val x.property)).2⟩, ?_⟩
    intro x₁ x₂ heq
    have hy : Classical.choose (htot x₁.val x₁.property) = Classical.choose (htot x₂.val x₂.property) :=
      congrArg (Subtype.val : {x // B x} → Dom) heq
    have hr₁ := (Classical.choose_spec (htot x₁.val x₁.property)).1
    have hr₂ := (Classical.choose_spec (htot x₂.val x₂.property)).1
    rw [← hy] at hr₂
    exact Subtype.ext (hinvf x₁.val x₂.val _ hr₁ hr₂)

  private theorem embed_of_noms {Dom : Type} {B : Dom → Prop} {n : Nat}
      (noms : Fin n → Dom) (hcov : ∀ x, B x → ∃ i : Fin n, x = noms i) :
      ∃ e : {x // B x} → Fin n, Function.Injective e := by
    classical
    refine ⟨fun x => Classical.choose (hcov x.val x.property), ?_⟩
    intro x₁ x₂ heq
    dsimp only at heq
    have h₁ := Classical.choose_spec (hcov x₁.val x₁.property)
    have h₂ := Classical.choose_spec (hcov x₂.val x₂.property)
    exact Subtype.ext (by rw [h₁, h₂, heq])
  theorem population_cancellation_empty_e
      (Dom : Type)
      (C_W_0 : Dom → Prop)
      (C_S_1 : Dom → Prop)
      (C_E_2 : Dom → Prop)
      (R_r_0 : Dom → Dom → Prop)
      (ind_o1_0 : Dom)
      (ind_o2_1 : Dom)
      (ax_0 : (∀ x : Dom, (C_W_0 x) ↔ ((C_S_1 x) ∨ (C_E_2 x))))
      (ax_1 : (∀ x : Dom, (C_S_1 x) → (C_E_2 x) → False))
      (ax_2 : ∀ x : Dom, (C_W_0 x) → ((x = ind_o1_0) ∨ (x = ind_o2_1)))
      (ax_3 : ∀ x : Dom, (C_W_0 x) → (∃ y0 : Dom, (R_r_0 x y0) ∧ (C_S_1 y0)))
      (ax_4 : ∀ x y z : Dom, (R_r_0 x z) → (R_r_0 y z) → x = y)
      : ∀ x : Dom, ¬ C_E_2 x := by
    have hS : ∀ x : Dom, C_S_1 x → C_W_0 x := fun x hx => (ax_0 x).mpr (Or.inl (hx))
    have hE : ∀ x : Dom, C_E_2 x → C_W_0 x := fun x hx => (ax_0 x).mpr (Or.inr (hx))
    have hDisj : ∀ x : Dom, C_S_1 x → C_E_2 x → False := ax_1
    let fin_path := (id : {x // C_W_0 x} → {x // C_W_0 x})
    have fin_hpath : Function.Injective fin_path := (@Function.injective_id _)
    let noms : Fin 2 → Dom := fun i => match i.val with
      | 0 => ind_o1_0
      | 1 => ind_o2_1
      | _ => ind_o1_0
    rcases embed_of_noms (B := C_W_0) noms (fun x hx => let hcov_raw := (ax_2 x hx); (Or.elim (hcov_raw) (fun hl_0 => ⟨⟨0, by omega⟩, by simpa [noms] using hl_0⟩) (fun hr_0 => ⟨⟨1, by omega⟩, by simpa [noms] using hr_0⟩))) with ⟨e_nom, he_nom⟩
    let e_all := fun x => e_nom (fin_path x)
    have he_all : Function.Injective e_all := fun a b hab => fin_hpath (he_nom hab)
    rcases inj_of_rel (R := fun x y => (R_r_0 x y)) (B := C_S_1) (fun x (hx : C_W_0 x) => (ax_3 x hx)) (fun x₁ x₂ y hr₁ hr₂ => ax_4 x₁ x₂ y (hr₁) (hr₂)) with ⟨can_f_0, can_hf_0⟩
    let can_comp_0 := fun x => can_f_0 ((id : {x // C_W_0 x} → {x // C_W_0 x}) x)
    have can_hcomp_0 : Function.Injective can_comp_0 := fun a b hab => (@Function.injective_id _) (can_hf_0 hab)
    let can_path := can_comp_0
    have can_hpath : Function.Injective can_path := can_hcomp_0
    have h_empty_0 : ∀ x : Dom, ¬ C_E_2 x := pop_cancel_empty hS hE hDisj e_all he_all can_path can_hpath
    exact h_empty_0
end SroiqKernel_population_cancellation_empty_e

-- === CERT 6: FIBRE DIVISIBILITY ===
-- Auto-generated by SROIQ kernel_cert (Track 12: Functional Fibre Divisibility)
-- Target: Lean 4 (core Init only, zero Mathlib, zero gaps, zero custom assumptions)
namespace SroiqKernel_fibre_divisibility_5_mod_2
  private theorem nodup_le_of_sub {α : Type} [DecidableEq α] :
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
        have ih := nodup_le_of_sub hnd_xs hsub_erase
        have herase_len : (ys.erase a).length + 1 = ys.length := by
          have hlen := List.length_erase_of_mem ha
          have hpos : 0 < ys.length := List.length_pos_of_mem ha
          omega
        simp only [List.length_cons]
        omega

  private theorem len_filter_add {α : Type} (p : α → Bool) :
      ∀ (xs : List α), (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length
    | [] => rfl
    | a :: xs => by
        have ih := len_filter_add p xs
        cases hp : p a <;> simp [List.filter, hp] <;> omega

  private theorem filter_len_exact {Dom : Type} [DecidableEq Dom]
      {L : List Dom} (hnd : L.Nodup) (P : Dom → Prop) [DecidablePred P] {n : Nat}
      (hcov : ∀ x, P x → x ∈ L)
      (hmin : ∃ ys : List Dom, ys.Nodup ∧ ys.length ≥ n ∧ ∀ y ∈ ys, P y)
      (hmax : ∀ ys : List Dom, ys.Nodup → (∀ y ∈ ys, P y) → ys.length ≤ n) :
      (L.filter (fun x => decide (P x))).length = n := by
    let F := L.filter (fun x => decide (P x))
    have hle : F.length ≤ n := hmax F (hnd.filter _) (fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2)
    rcases hmin with ⟨ys, hys_nd, hys_ge, hys_P⟩
    have hsub : ∀ y ∈ ys, y ∈ F := fun y hy => List.mem_filter.mpr ⟨hcov y (hys_P y hy), decide_eq_true (hys_P y hy)⟩
    exact Nat.le_antisymm hle (Nat.le_trans hys_ge (nodup_le_of_sub hys_nd hsub))

  private theorem fibre_dvd_aux {Dom : Type} (n : Nat) (hn : 0 < n) (q : Dom → Dom → Prop)
      (hfunc : ∀ x g₁ g₂, q x g₁ → q x g₂ → g₁ = g₂) :
      ∀ (k : Nat) (L : List Dom) (G : Dom → Prop),
        L.length ≤ k → L.Nodup →
        (∀ x ∈ L, ∃ g, G g ∧ q x g) →
        (∀ x g, G g → q x g → x ∈ L) →
        (∀ g, G g →
          (∃ ys : List Dom, ys.Nodup ∧ ys.length ≥ n ∧ ∀ y ∈ ys, q y g) ∧
          (∀ ys : List Dom, ys.Nodup → (∀ y ∈ ys, q y g) → ys.length ≤ n)) →
        n ∣ L.length
    | 0, L, _, hlen, _, _, _, _ => by rw [Nat.eq_zero_of_le_zero hlen]; exact ⟨0, by simp⟩
    | k + 1, L, G, hlen, hnd, htot, hcov, hdeg => by
        classical
        cases L with
        | nil => exact ⟨0, by simp⟩
        | cons a rest =>
            rcases htot a (by simp) with ⟨g₀, hGg₀, _⟩
            let p : Dom → Bool := fun x => decide (q x g₀)
            let F := (a :: rest).filter p
            let L' := (a :: rest).filter (fun x => !p x)
            have hsplit : F.length + L'.length = (a :: rest).length := len_filter_add p (a :: rest)
            have hF_len : F.length = n := by
              rcases hdeg g₀ hGg₀ with ⟨hmin, hmax⟩
              exact filter_len_exact hnd (fun x => q x g₀) (fun x hx => hcov x g₀ hGg₀ hx) hmin hmax
            have hL'_len : L'.length ≤ k := by omega
            let G' : Dom → Prop := fun g => G g ∧ g ≠ g₀
            have htot' : ∀ x ∈ L', ∃ g, G' g ∧ q x g := by
              intro x hx
              have hx0 := (List.mem_filter.mp hx).1
              have hnotg₀ : ¬ q x g₀ := by
                have hbf := (List.mem_filter.mp hx).2
                simp only [p, Bool.not_eq_true', decide_eq_false_iff_not] at hbf
                exact hbf
              rcases htot x hx0 with ⟨g, hGg, hqxg⟩
              exact ⟨g, ⟨hGg, fun heq => hnotg₀ (heq ▸ hqxg)⟩, hqxg⟩
            have hcov' : ∀ x g, G' g → q x g → x ∈ L' := by
              intro x g ⟨hGg, hne⟩ hqxg
              have hnotg₀ : ¬ q x g₀ := fun hq0 => hne (hfunc x g g₀ hqxg hq0)
              exact List.mem_filter.mpr ⟨hcov x g hGg hqxg, by simp [p, hnotg₀]⟩
            rcases fibre_dvd_aux n hn q hfunc k L' G' hL'_len (hnd.filter _) htot' hcov' (fun g ⟨hGg, _⟩ => hdeg g hGg) with ⟨qc, hqc⟩
            refine ⟨qc + 1, ?_⟩
            rw [Nat.mul_add, Nat.mul_one]
            omega

  private theorem fibre_div_contra {Dom : Type} {m n : Nat} (hn : 0 < n) (hrem : m % n ≠ 0)
      (p₀ : Dom) (G : Dom → Prop) (r q : Dom → Dom → Prop)
      (hfunc : ∀ x g₁ g₂, q x g₁ → q x g₂ → g₁ = g₂)
      (hpt_min : ∃ L : List Dom, L.Nodup ∧ L.length ≥ m ∧ ∀ x ∈ L, r x p₀)
      (hpt_max : ∀ L : List Dom, L.Nodup → (∀ x ∈ L, r x p₀) → L.length ≤ m)
      (hpart : ∀ x, r x p₀ ↔ ∃ g, G g ∧ q x g)
      (hgrp_deg : ∀ g, G g →
        (∃ ys : List Dom, ys.Nodup ∧ ys.length ≥ n ∧ ∀ y ∈ ys, q y g) ∧
        (∀ ys : List Dom, ys.Nodup → (∀ y ∈ ys, q y g) → ys.length ≤ n)) : False := by
    rcases hpt_min with ⟨L, hnd, hge, hL_r⟩
    have hlen : L.length = m := Nat.le_antisymm (hpt_max L hnd hL_r) hge
    have hL_all : ∀ x, r x p₀ → x ∈ L := fun x hrx => Classical.byContradiction fun hnot => by
      have hsub' : ∀ y ∈ (x :: L), r y p₀ := fun y hy =>
        (List.mem_cons.mp hy).elim (fun h => h ▸ hrx) (hL_r y)
      have := hpt_max (x :: L) (List.nodup_cons.mpr ⟨hnot, hnd⟩) hsub'
      simp only [List.length_cons] at this
      omega
    have hdvd := fibre_dvd_aux n hn q hfunc L.length L G (Nat.le_refl _) hnd
      (fun x hx => (hpart x).mp (hL_r x hx))
      (fun x g hGg hqxg => hL_all x ((hpart x).mpr ⟨g, hGg, hqxg⟩)) hgrp_deg
    rw [hlen] at hdvd
    exact hrem (Nat.mod_eq_zero_of_dvd hdvd)
  theorem fibre_divisibility_5_mod_2
      (Dom : Type)
      (C_Point_0 : Dom → Prop)
      (C_Group_1 : Dom → Prop)
      (R_inPoint_0 : Dom → Dom → Prop)
      (R_inGroup_1 : Dom → Dom → Prop)
      (ind_p0_0 : Dom)
      (ax_0 : (∀ x : Dom, (C_Point_0 x) ↔ (x = ind_p0_0)))
      (ax_1 : ((∃ ws0 : List Dom, ws0.Nodup ∧ ws0.length ≥ 5 ∧ ∀ y0 ∈ ws0, (R_inPoint_0 y0 ind_p0_0) ∧ True) ∧ (∀ ws0 : List Dom, ws0.Nodup → (∀ y0 ∈ ws0, (R_inPoint_0 y0 ind_p0_0) ∧ True) → ws0.length ≤ 5)))
      (ax_2 : (∀ x : Dom, (∃ y0 : Dom, (R_inPoint_0 x y0) ∧ (C_Point_0 y0)) ↔ (∃ y0 : Dom, (R_inGroup_1 x y0) ∧ (C_Group_1 y0))))
      (ax_3 : ∀ x y z : Dom, (R_inGroup_1 x y) → (R_inGroup_1 x z) → y = z)
      (ax_4 : ∀ x : Dom, (C_Group_1 x) → ((∃ ws0 : List Dom, ws0.Nodup ∧ ws0.length ≥ 2 ∧ ∀ y0 ∈ ws0, (R_inGroup_1 y0 x) ∧ True) ∧ (∀ ws0 : List Dom, ws0.Nodup → (∀ y0 ∈ ws0, (R_inGroup_1 y0 x) ∧ True) → ws0.length ≤ 2)))
      : False := by
    have heq_pt : ∀ x : Dom, (x = ind_p0_0) ↔ (x = ind_p0_0) := by
      intro x
      exact Iff.rfl
    have heq_part : ∀ x : Dom, (∃ y0 : Dom, (R_inPoint_0 x y0) ∧ (C_Point_0 y0)) ↔ (∃ y0 : Dom, (R_inGroup_1 x y0) ∧ (C_Group_1 y0)) := by
      intro x
      have hs_0 : (∃ y0 : Dom, (R_inPoint_0 x y0) ∧ (C_Point_0 y0)) ↔ (∃ y0 : Dom, (R_inGroup_1 x y0) ∧ (C_Group_1 y0)) := (ax_2) x
      exact hs_0
    have heq_ff : ∀ x : Dom, (C_Point_0 x) ↔ (x = ind_p0_0) := by
      intro x
      have hs_0 : (C_Point_0 x) ↔ (x = ind_p0_0) := (ax_0) x
      exact hs_0
    have heq_grp : ∀ x : Dom, (C_Group_1 x) ↔ (C_Group_1 x) := by
      intro x
      exact Iff.rfl
    have hreq_fib : ∀ x y : Dom, (R_inPoint_0 x y) ↔ (R_inPoint_0 x y) := fun _ _ => Iff.rfl
    have hreq_grp : ∀ x y : Dom, (R_inGroup_1 x y) ↔ (R_inGroup_1 x y) := fun _ _ => Iff.rfl
    have hreq_func : ∀ x y : Dom, (R_inGroup_1 x y) ↔ (R_inGroup_1 x y) := fun _ _ => Iff.rfl
    have hpt_min : ∃ L : List Dom, L.Nodup ∧ L.length ≥ 5 ∧ ∀ x ∈ L, (R_inPoint_0 x ind_p0_0) := by
      rcases (ax_1.1) with ⟨L, hnd, hge, hmem⟩
      exact ⟨L, hnd, hge, fun x hx => (hreq_fib x ind_p0_0).mp (hmem x hx).1⟩
    have hpt_max : ∀ L : List Dom, L.Nodup → (∀ x ∈ L, (R_inPoint_0 x ind_p0_0)) → L.length ≤ 5 := fun L hnd hmem => (ax_1.2) L hnd (fun x hx => ⟨(hreq_fib x ind_p0_0).mpr (hmem x hx), trivial⟩)
    have hpart : ∀ x : Dom, (R_inPoint_0 x ind_p0_0) ↔ ∃ g : Dom, ((C_Group_1 g)) ∧ (R_inGroup_1 x g) := by
      intro x
      constructor
      · intro hrx
        rcases (heq_part x).mp ⟨ind_p0_0, hrx, (heq_ff ind_p0_0).mpr rfl⟩ with ⟨g, hq, hg⟩
        exact ⟨g, hg, hq⟩
      · rintro ⟨g, hg, hq⟩
        rcases (heq_part x).mpr ⟨g, hq, hg⟩ with ⟨y, hry, hy⟩
        have hyeq : y = ind_p0_0 := (heq_ff y).mp hy
        exact hyeq ▸ hry
    have hfunc : ∀ x g₁ g₂ : Dom, (R_inGroup_1 x g₁) → (R_inGroup_1 x g₂) → g₁ = g₂ := fun x g₁ g₂ h1 h2 => ax_3 x g₁ g₂ ((hreq_func x g₁).mp h1) ((hreq_func x g₂).mp h2)
    have hgrp_deg : ∀ g : Dom, ((C_Group_1 g)) → (∃ ys : List Dom, ys.Nodup ∧ ys.length ≥ 2 ∧ ∀ y ∈ ys, (R_inGroup_1 y g)) ∧ (∀ ys : List Dom, ys.Nodup → (∀ y ∈ ys, (R_inGroup_1 y g)) → ys.length ≤ 2) := by
      intro g hg
      constructor
      · rcases ((ax_4 g ((heq_grp g).mp hg)).1) with ⟨ys, hnd, hge, hmem⟩
        exact ⟨ys, hnd, hge, fun y hy => (hreq_grp y g).mp (hmem y hy).1⟩
      · exact fun ys hnd hmem => ((ax_4 g ((heq_grp g).mp hg)).2) ys hnd (fun y hy => ⟨(hreq_grp y g).mpr (hmem y hy), trivial⟩)
    exact fibre_div_contra (m := 5) (n := 2) (by omega) (by omega) ind_p0_0 (fun g => (C_Group_1 g)) (fun x y => (R_inPoint_0 x y)) (fun x y => (R_inGroup_1 x y)) hfunc hpt_min hpt_max hpart hgrp_deg
end SroiqKernel_fibre_divisibility_5_mod_2
