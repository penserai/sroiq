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
