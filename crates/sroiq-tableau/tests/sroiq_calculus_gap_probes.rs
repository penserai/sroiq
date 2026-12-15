//! Regression tests for the SROIQ-calculus gaps confirmed by the
//! 2026-06 evaluation (EVALUATION_2026-06.md §2). Each was a missed
//! inconsistency (unsound `Consistent` verdict) on a minimal SROIQ
//! pattern before the fixes: inverse-role atom normalisation (§2.1),
//! reactive ≤k + post-merge matcher refresh (§2.2/§2.4), and ≥-rule
//! pairwise distinctness (§2.3).

use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::{AlchReasoner, Consistency};

#[test]
fn forall_inverse_over_asserted_edge_detects_clash() {
    // R(a,b), b: ∀R⁻.B, a: ¬B  →  must be Inconsistent.
    let mut o = Ontology::new();
    let r = o.interner_mut().intern_role("R");
    let b_c = o.interner_mut().intern_concept("B");
    let a = o.interner_mut().intern_individual("a");
    let b = o.interner_mut().intern_individual("b");
    o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), a, b));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::Forall(Role::Inverse(r), Box::new(Concept::Named(b_c))),
        b,
    ));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::Not(Box::new(Concept::Named(b_c))),
        a,
    ));
    let mut reasoner = AlchReasoner::new(o).unwrap();
    let verdict = reasoner.check_consistency();
    assert_eq!(
        verdict,
        Consistency::Inconsistent,
        "∀R⁻ must reach a via R(a,b)"
    );
}

#[test]
fn qualified_at_most_one_merge_of_complementary_successors_clashes() {
    // a: ≤1 R.C, R(a,b), R(a,c), b:{C,A}, c:{C,¬A} → merge forced → clash.
    let mut o = Ontology::new();
    let r = o.interner_mut().intern_role("R");
    let c_c = o.interner_mut().intern_concept("C");
    let a_c = o.interner_mut().intern_concept("A");
    let a = o.interner_mut().intern_individual("a");
    let b = o.interner_mut().intern_individual("b");
    let c = o.interner_mut().intern_individual("c");
    o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), a, b));
    o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), a, c));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::AtMost(1, Role::Atomic(r), Box::new(Concept::Named(c_c))),
        a,
    ));
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(c_c), b));
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(a_c), b));
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(c_c), c));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::Not(Box::new(Concept::Named(a_c))),
        c,
    ));
    let mut reasoner = AlchReasoner::new(o).unwrap();
    let verdict = reasoner.check_consistency();
    assert_eq!(
        verdict,
        Consistency::Inconsistent,
        "≤1 R.C forces b=c, A ⊓ ¬A must clash"
    );
}

#[test]
fn at_least_two_distinct_meets_at_most_one() {
    // C ⊑ D, a: ≥2 R.C ⊓ ≤1 R.D → Inconsistent (≥-successors must be distinct).
    let mut o = Ontology::new();
    let r = o.interner_mut().intern_role("R");
    let c_c = o.interner_mut().intern_concept("C");
    let d_c = o.interner_mut().intern_concept("D");
    let a = o.interner_mut().intern_individual("a");
    o.add_axiom(Axiom::SubClassOf(Concept::Named(c_c), Concept::Named(d_c)));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::AtLeast(2, Role::Atomic(r), Box::new(Concept::Named(c_c))),
        a,
    ));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::AtMost(1, Role::Atomic(r), Box::new(Concept::Named(d_c))),
        a,
    ));
    let mut reasoner = AlchReasoner::new(o).unwrap();
    let verdict = reasoner.check_consistency();
    assert_eq!(
        verdict,
        Consistency::Inconsistent,
        "two distinct C-successors cannot satisfy ≤1 R.D with C ⊑ D"
    );
}

#[test]
fn at_most_one_merge_of_complementary_successors_clashes() {
    // a: ≤1 R.⊤, R(a,b), R(a,c), b:A, c:¬A → merge forced → clash.
    let mut o = Ontology::new();
    let r = o.interner_mut().intern_role("R");
    let a_c = o.interner_mut().intern_concept("A");
    let a = o.interner_mut().intern_individual("a");
    let b = o.interner_mut().intern_individual("b");
    let c = o.interner_mut().intern_individual("c");
    o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), a, b));
    o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), a, c));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::AtMost(1, Role::Atomic(r), Box::new(Concept::Top)),
        a,
    ));
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(a_c), b));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::Not(Box::new(Concept::Named(a_c))),
        c,
    ));
    let mut reasoner = AlchReasoner::new(o).unwrap();
    let verdict = reasoner.check_consistency();
    assert_eq!(
        verdict,
        Consistency::Inconsistent,
        "≤1 R.⊤ forces b=c, A ⊓ ¬A must clash"
    );
}
