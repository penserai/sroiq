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
