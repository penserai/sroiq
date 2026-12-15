//! Pseudo-model merge parity differential — the gate that earns the
//! fast-path its trust (EVALUATION_2026-06.md §4.1 #2 / pseudo-merge
//! hardening round). Classification with the merge fast-path ENABLED
//! must be byte-identical to the plain run; in debug builds every
//! `Mergable` verdict is additionally cross-checked against a real
//! probe inside `try_pseudo_merge`.

use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::{ClassifyAlgo, ForallMode};

fn assert_merge_parity(o: &Ontology, label: &str) {
    let plain = sroiq_tableau::classify_with_algo_forall_merge(
        o,
        ClassifyAlgo::EnhancedTraversal,
        ForallMode::Incremental,
        false,
    )
    .expect("plain classify");
    let merged = sroiq_tableau::classify_with_algo_forall_merge(
        o,
        ClassifyAlgo::EnhancedTraversal,
        ForallMode::Incremental,
        true,
    )
    .expect("merge classify");
    assert_eq!(
        plain.direct_subsumptions, merged.direct_subsumptions,
        "{label}: pseudo-merge changed the hierarchy"
    );
    assert_eq!(
        plain.unsatisfiable, merged.unsatisfiable,
        "{label}: pseudo-merge changed the unsat set"
    );
    assert_eq!(
        plain.equivalence_classes, merged.equivalence_classes,
        "{label}: pseudo-merge changed the equivalences"
    );
}

/// A fixture engineered to hit every hardened gate: disjointness in the
/// `And ⊑ ⊥` spelling (gate 4 empty-head), a binary GCI whose
/// consequence cascades to a clash (gate 4 head check), a functional
/// role with one-sided and two-sided ∃ (gate 3 vs the relaxed
/// extraction), an inverse-∀ (gate 2), and a cardinality-defined
/// concept (gate 1c).
#[test]
fn merge_parity_on_adversarial_fixture() {
    let mut o = Ontology::new();
    let i = |o: &mut Ontology, n: &str| o.interner_mut().intern_concept(n);
    let a = i(&mut o, "A");
    let b = i(&mut o, "B");
    let c = i(&mut o, "C");
    let d = i(&mut o, "D");
    let e = i(&mut o, "E");
    let p = i(&mut o, "P");
    let q = i(&mut o, "Q");
    let r = o.interner_mut().intern_role("r");
    let f = o.interner_mut().intern_role("f");

    // Disjointness in the And ⊑ ⊥ spelling (the gate-1b hole).
    o.add_axiom(Axiom::SubClassOf(
        Concept::and([Concept::named(a), Concept::named(b)]),
        Concept::Bottom,
    ));
    // Binary GCI cascading to a clash: C ⊓ D ⊑ E, E ⊑ ¬C-ish via
    // disjointness with C.
    o.add_axiom(Axiom::SubClassOf(
        Concept::and([Concept::named(c), Concept::named(d)]),
        Concept::named(e),
    ));
    o.add_axiom(Axiom::DisjointClasses(vec![
        Concept::named(e),
        Concept::named(p),
    ]));
    o.add_axiom(Axiom::SubClassOf(Concept::named(c), Concept::named(p)));
    // Functional role, one ∃ on each of two concepts.
    o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(f)));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(a),
        Concept::exists(Role::Atomic(f), Concept::named(c)),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(b),
        Concept::exists(Role::Atomic(f), Concept::named(d)),
    ));
    // Inverse-∀ + ∃ interaction.
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(d),
        Concept::Forall(Role::Inverse(r), Box::new(Concept::named(q))),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(p),
        Concept::exists(Role::Atomic(r), Concept::named(d)),
    ));
    // Cardinality-defined concept (gate 1c).
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(q),
        Concept::AtMost(1, Role::Atomic(r), Box::new(Concept::named(d))),
    ));
    assert_merge_parity(&o, "adversarial fixture");
}

/// Plain Horn shape — the merge path should fire often here (high
/// Mergable rate) and stay byte-identical.
#[test]
fn merge_parity_on_horn_chain() {
    let mut o = Ontology::new();
    let names: Vec<_> = (0..12)
        .map(|k| o.interner_mut().intern_concept(&format!("N{k}")))
        .collect();
    let r = o.interner_mut().intern_role("r");
    for w in names.windows(2) {
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(w[0]),
            Concept::exists(Role::Atomic(r), Concept::named(w[1])),
        ));
    }
    // A couple of real subsumptions so both verdict kinds occur.
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(names[3]),
        Concept::named(names[7]),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(names[5]),
        Concept::named(names[9]),
    ));
    assert_merge_parity(&o, "horn chain");
}
