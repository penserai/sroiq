//! O+I+Q probes (EVALUATION_2026-06.md §2.6 + the inverse-≤ counting
//! adjunct). Each pins a verdict the pre-fix engine got wrong (or only
//! reached via resource guards).

use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::{Consistency, compute_reasoning_summary};

/// `≤1 R⁻.⊤` at a nominal must count the ORDINARY forward R-edges
/// pointing at it: x and y both R-point at o, so they merge, and their
/// complementary B labels clash. Pre-fix: the ≤-rule counted only
/// stored-orientation successors of o (none under the `R⁻` key) and
/// reported Consistent.
#[test]
fn inverse_at_most_counts_forward_edges() {
    let mut o = Ontology::new();
    let b = o.interner_mut().intern_concept("B");
    let r = o.interner_mut().intern_role("R");
    let o_i = o.interner_mut().intern_individual("o");
    let x = o.interner_mut().intern_individual("x");
    let y = o.interner_mut().intern_individual("y");
    o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), x, o_i));
    o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), y, o_i));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::AtMost(1, Role::Inverse(r), Box::new(Concept::Top)),
        o_i,
    ));
    o.add_axiom(Axiom::ClassAssertion(Concept::named(b), x));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::Not(Box::new(Concept::named(b))),
        y,
    ));
    let summary = compute_reasoning_summary(&o).expect("summary");
    assert_eq!(
        summary.consistency,
        Consistency::Inconsistent,
        "≤1 R⁻.⊤ at o forces x = y, clashing B with ¬B"
    );
}

/// The complementary SAT case: same shape but compatible labels — the
/// forced merge must succeed and the ontology stay Consistent.
#[test]
fn inverse_at_most_merge_consistent() {
    let mut o = Ontology::new();
    let b = o.interner_mut().intern_concept("B");
    let r = o.interner_mut().intern_role("R");
    let o_i = o.interner_mut().intern_individual("o");
    let x = o.interner_mut().intern_individual("x");
    let y = o.interner_mut().intern_individual("y");
    o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), x, o_i));
    o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), y, o_i));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::AtMost(1, Role::Inverse(r), Box::new(Concept::Top)),
        o_i,
    ));
    o.add_axiom(Axiom::ClassAssertion(Concept::named(b), x));
    o.add_axiom(Axiom::ClassAssertion(Concept::named(b), y));
    let summary = compute_reasoning_summary(&o).expect("summary");
    assert_eq!(summary.consistency, Consistency::Consistent);
}

/// NI-rule termination probe: an infinite `S`-chain of `A`-nodes, each
/// pointing at the nominal `o`, under `≤2 R⁻.⊤` at `o`. Without the
/// NI conversion the blockable chain nodes can never be bounded by the
/// ≤-rule (merging blockable siblings from different subtrees breaks
/// the forest shape) and the nominal-pointing blocking guard alone
/// would expand forever. With it, every chain node collapses into one
/// of the two persistent fresh nominals and the tableau closes finitely.
#[test]
fn ni_conversion_terminates_nominal_chain() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("A");
    let s = o.interner_mut().intern_role("S");
    let r = o.interner_mut().intern_role("R");
    let o_i = o.interner_mut().intern_individual("o");
    let a_i = o.interner_mut().intern_individual("a");
    // A ⊑ ∃S.A — unbounded blockable chain.
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(a),
        Concept::Exists(Role::Atomic(s), Box::new(Concept::named(a))),
    ));
    // A ⊑ ∃R.{o} — every chain node points at the nominal.
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(a),
        Concept::Exists(Role::Atomic(r), Box::new(Concept::Nominal(o_i))),
    ));
    // ≤2 R⁻.⊤ at o — at most two things R-point at o.
    o.add_axiom(Axiom::ClassAssertion(
        Concept::AtMost(2, Role::Inverse(r), Box::new(Concept::Top)),
        o_i,
    ));
    o.add_axiom(Axiom::ClassAssertion(Concept::named(a), a_i));
    let summary = compute_reasoning_summary(&o).expect("summary");
    assert_eq!(
        summary.consistency,
        Consistency::Consistent,
        "the chain folds into ≤2 fresh root nodes; a finite model exists"
    );
}

/// NI branching probe (k = 2): three named individuals R-point at the
/// nominal with pairwise-incompatible labels, so no assignment into two
/// neighbours works — every branch of the conversion/merge space must
/// clash.
#[test]
fn inverse_at_most_two_with_three_incompatible_pointers() {
    let mut o = Ontology::new();
    let c1 = o.interner_mut().intern_concept("C1");
    let c2 = o.interner_mut().intern_concept("C2");
    let c3 = o.interner_mut().intern_concept("C3");
    let r = o.interner_mut().intern_role("R");
    let o_i = o.interner_mut().intern_individual("o");
    let x = o.interner_mut().intern_individual("x");
    let y = o.interner_mut().intern_individual("y");
    let z = o.interner_mut().intern_individual("z");
    for (ca, cb) in [(c1, c2), (c1, c3), (c2, c3)] {
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(ca),
            Concept::named(cb),
        ]));
    }
    o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), x, o_i));
    o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), y, o_i));
    o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), z, o_i));
    o.add_axiom(Axiom::ClassAssertion(Concept::named(c1), x));
    o.add_axiom(Axiom::ClassAssertion(Concept::named(c2), y));
    o.add_axiom(Axiom::ClassAssertion(Concept::named(c3), z));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::AtMost(2, Role::Inverse(r), Box::new(Concept::Top)),
        o_i,
    ));
    let summary = compute_reasoning_summary(&o).expect("summary");
    assert_eq!(
        summary.consistency,
        Consistency::Inconsistent,
        "three pairwise-disjoint pointers cannot fit into two R⁻-neighbours"
    );
}

/// And its SAT twin: with only two incompatible pointers plus one
/// compatible duplicate, an assignment exists and every NI branch that
/// CDBJ explores must be retryable without corrupting state.
#[test]
fn inverse_at_most_two_with_compatible_pointers() {
    let mut o = Ontology::new();
    let c1 = o.interner_mut().intern_concept("C1");
    let c2 = o.interner_mut().intern_concept("C2");
    let r = o.interner_mut().intern_role("R");
    let o_i = o.interner_mut().intern_individual("o");
    let x = o.interner_mut().intern_individual("x");
    let y = o.interner_mut().intern_individual("y");
    let z = o.interner_mut().intern_individual("z");
    o.add_axiom(Axiom::DisjointClasses(vec![
        Concept::named(c1),
        Concept::named(c2),
    ]));
    o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), x, o_i));
    o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), y, o_i));
    o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), z, o_i));
    o.add_axiom(Axiom::ClassAssertion(Concept::named(c1), x));
    o.add_axiom(Axiom::ClassAssertion(Concept::named(c2), y));
    o.add_axiom(Axiom::ClassAssertion(Concept::named(c1), z));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::AtMost(2, Role::Inverse(r), Box::new(Concept::Top)),
        o_i,
    ));
    let summary = compute_reasoning_summary(&o).expect("summary");
    assert_eq!(
        summary.consistency,
        Consistency::Consistent,
        "x and z share C1 and can be the same R⁻-neighbour"
    );
}
