/-!
# Formal Model-Theoretic Semantics of SROIQ (Core `Init`-Only)

Defines the syntax and standard Tarskian model-theoretic semantics of the
object-level Description Logic SROIQ (`Concept`, `RoleExpr`, `Axiom`,
`Interpretation`, `Satisfies`, `Models`, `Consistent`, `Entails`), with
zero external dependencies (pure Lean 4 core `Init`).

Qualified cardinality restrictions (`atLeast n r c`, `atMost n r c`) are
defined over arbitrary (finite or infinite) domains via duplicate-free
witness lists (`List.Nodup`), avoiding any Mathlib dependency while remaining
exact over both finite and infinite interpretations.
-/

namespace SroiqProofs

abbrev ConceptName := Nat
abbrev RoleName := Nat
abbrev IndName := Nat

inductive RoleExpr where
  | atomic (r : RoleName)
  | inv (r : RoleName)
  | top
  deriving DecidableEq, Repr

def RoleExpr.invert : RoleExpr → RoleExpr
  | .atomic r => .inv r
  | .inv r => .atomic r
  | .top => .top

inductive Concept where
  | top
  | bot
  | named (c : ConceptName)
  | nominal (a : IndName)
  | not (c : Concept)
  | and (c₁ c₂ : Concept)
  | or (c₁ c₂ : Concept)
  | existsR (r : RoleExpr) (c : Concept)
  | forallR (r : RoleExpr) (c : Concept)
  | hasSelf (r : RoleExpr)
  | atLeast (n : Nat) (r : RoleExpr) (c : Concept)
  | atMost (n : Nat) (r : RoleExpr) (c : Concept)
  deriving DecidableEq, Repr

inductive Axiom where
  | subClassOf (c d : Concept)
  | equivClasses (c d : Concept)
  | disjointClasses (c d : Concept)
  | subRole (r s : RoleExpr)
  | roleChain (rs : List RoleExpr) (s : RoleExpr)
  | equivRoles (r s : RoleExpr)
  | disjointRoles (r s : RoleExpr)
  | inverseRoles (r s : RoleExpr)
  | domain (r : RoleExpr) (c : Concept)
  | range (r : RoleExpr) (c : Concept)
  | functional (r : RoleExpr)
  | inverseFunctional (r : RoleExpr)
  | reflexive (r : RoleExpr)
  | irreflexive (r : RoleExpr)
  | symmetric (r : RoleExpr)
  | asymmetric (r : RoleExpr)
  | transitive (r : RoleExpr)
  | classAssertion (c : Concept) (a : IndName)
  | roleAssertion (r : RoleExpr) (a b : IndName)
  | negRoleAssertion (r : RoleExpr) (a b : IndName)
  | sameIndividual (a b : IndName)
  | differentIndividuals (a b : IndName)
  deriving DecidableEq, Repr

abbrev Ontology := List Axiom

structure Interpretation where
  Dom : Type
  nonempty : Nonempty Dom
  interpC : ConceptName → Dom → Prop
  interpR : RoleName → Dom → Dom → Prop
  interpI : IndName → Dom

def Interpretation.evalRole (I : Interpretation) : RoleExpr → I.Dom → I.Dom → Prop
  | .atomic r, x, y => I.interpR r x y
  | .inv r, x, y => I.interpR r y x
  | .top, _, _ => True

def Interpretation.evalRoleChain (I : Interpretation) :
    List RoleExpr → I.Dom → I.Dom → Prop
  | [], x, y => x = y
  | [r], x, y => I.evalRole r x y
  | r :: rs, x, z => ∃ y : I.Dom, I.evalRole r x y ∧ I.evalRoleChain rs y z

def Interpretation.evalConcept (I : Interpretation) : Concept → I.Dom → Prop
  | .top, _ => True
  | .bot, _ => False
  | .named c, x => I.interpC c x
  | .nominal a, x => x = I.interpI a
  | .not c, x => ¬ I.evalConcept c x
  | .and c₁ c₂, x => I.evalConcept c₁ x ∧ I.evalConcept c₂ x
  | .or c₁ c₂, x => I.evalConcept c₁ x ∨ I.evalConcept c₂ x
  | .existsR r c, x => ∃ y : I.Dom, I.evalRole r x y ∧ I.evalConcept c y
  | .forallR r c, x => ∀ y : I.Dom, I.evalRole r x y → I.evalConcept c y
  | .hasSelf r, x => I.evalRole r x x
  | .atLeast n r c, x =>
      ∃ ys : List I.Dom, ys.Nodup ∧ ys.length ≥ n ∧
        ∀ y ∈ ys, I.evalRole r x y ∧ I.evalConcept c y
  | .atMost n r c, x =>
      ∀ ys : List I.Dom, ys.Nodup →
        (∀ y ∈ ys, I.evalRole r x y ∧ I.evalConcept c y) → ys.length ≤ n

def Satisfies (I : Interpretation) : Axiom → Prop
  | .subClassOf c d => ∀ x, I.evalConcept c x → I.evalConcept d x
  | .equivClasses c d => ∀ x, I.evalConcept c x ↔ I.evalConcept d x
  | .disjointClasses c d => ∀ x, I.evalConcept c x → I.evalConcept d x → False
  | .subRole r s => ∀ x y, I.evalRole r x y → I.evalRole s x y
  | .roleChain rs s => ∀ x y, I.evalRoleChain rs x y → I.evalRole s x y
  | .equivRoles r s => ∀ x y, I.evalRole r x y ↔ I.evalRole s x y
  | .disjointRoles r s => ∀ x y, I.evalRole r x y → I.evalRole s x y → False
  | .inverseRoles r s => ∀ x y, I.evalRole r x y ↔ I.evalRole s y x
  | .domain r c => ∀ x y, I.evalRole r x y → I.evalConcept c x
  | .range r c => ∀ x y, I.evalRole r x y → I.evalConcept c y
  | .functional r => ∀ x y z, I.evalRole r x y → I.evalRole r x z → y = z
  | .inverseFunctional r => ∀ x y z, I.evalRole r x z → I.evalRole r y z → x = y
  | .reflexive r => ∀ x, I.evalRole r x x
  | .irreflexive r => ∀ x, ¬ I.evalRole r x x
  | .symmetric r => ∀ x y, I.evalRole r x y → I.evalRole r y x
  | .asymmetric r => ∀ x y, I.evalRole r x y → ¬ I.evalRole r y x
  | .transitive r => ∀ x y z, I.evalRole r x y → I.evalRole r y z → I.evalRole r x z
  | .classAssertion c a => I.evalConcept c (I.interpI a)
  | .roleAssertion r a b => I.evalRole r (I.interpI a) (I.interpI b)
  | .negRoleAssertion r a b => ¬ I.evalRole r (I.interpI a) (I.interpI b)
  | .sameIndividual a b => I.interpI a = I.interpI b
  | .differentIndividuals a b => I.interpI a ≠ I.interpI b

def Models (I : Interpretation) (O : Ontology) : Prop :=
  ∀ ax ∈ O, Satisfies I ax

def Consistent (O : Ontology) : Prop :=
  ∃ I : Interpretation, Models I O

def Entails (O : Ontology) (ax : Axiom) : Prop :=
  ∀ I : Interpretation, Models I O → Satisfies I ax

theorem models_append {I : Interpretation} {O₁ O₂ : Ontology} :
    Models I (O₁ ++ O₂) ↔ Models I O₁ ∧ Models I O₂ := by
  constructor
  · intro h
    exact ⟨fun ax hax => h ax (List.mem_append_left O₂ hax),
           fun ax hax => h ax (List.mem_append_right O₁ hax)⟩
  · rintro ⟨h₁, h₂⟩ ax hax
    rcases List.mem_append.mp hax with h | h
    · exact h₁ ax h
    · exact h₂ ax h

theorem entails_mono {O₁ O₂ : Ontology} {ax : Axiom}
    (hsub : ∀ a ∈ O₁, a ∈ O₂) (h : Entails O₁ ax) : Entails O₂ ax :=
  fun I hI => h I (fun a ha => hI a (hsub a ha))

end SroiqProofs
