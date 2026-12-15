//! Regression test for the `Margherita ⊑ VegetarianPizza` completeness bug the
//! majority-vote oracle surfaced: the SROIQ clausifier emitted only the FORWARD
//! direction of a `∀`-bodied class definition (`X(x) ∧ R(x,y) → inner(y)`) and
//! never the backward *recognition* (`∀R.inner ⊑ X`), so a node that
//! semantically satisfies `∀R.C` was never labelled with the defined class.
//! The fix (clausify.rs `emit_equivalence_edge`) emits the sound contrapositive
//! `¬rhs ⊑ ¬lhs` for complex equivalence sides, supplying `¬Sup ⊑ ∃R.¬C`.
//!
//! These graduated cases bisected the bug (which is why several look redundant);
//! they now all pass and stand as regression coverage. Fixture shape:
//!   VegetarianPizza ≡ Pizza ⊓ ∀hasTopping.(Veg ⊔ Cheese)
//!   Margherita      ≡ NamedPizza ⊓ ∃hasTopping.Mozz ⊓ ∃hasTopping.Tom
//!                                 ⊓ ∀hasTopping.(Mozz ⊔ Tom)
//!   with Mozz ⊑ Cheese, Tom ⊑ Veg.

use sroiq_syntax::{Axiom, Concept, ConceptName, Ontology, Role};
use sroiq_tableau::ReasonerSession;
use sroiq_tableau::services::SatisfiabilityResult;

fn holds(build: impl FnOnce(&mut Ontology) -> (ConceptName, ConceptName)) -> bool {
    let mut o = Ontology::new();
    let (sub, sup) = build(&mut o);
    let session = ReasonerSession::from_ontology(o).expect("compile");
    session
        .is_named_subsumed_by(sub, sup)
        .expect("subsumption query")
        .holds()
}

/// Full pizza analog: A⊑C, B⊑D; Sub ≡ ∃R.A ⊓ ∃R.B ⊓ ∀R.(A⊔B); Sup ≡ ∀R.(C⊔D).
/// This is the exact shape of `Margherita ⊑ VegetarianPizza`.
#[test]
fn case_a_full_pizza_analog() {
    assert!(
        holds(|o| {
            let a = o.interner_mut().intern_concept("A");
            let b = o.interner_mut().intern_concept("B");
            let c = o.interner_mut().intern_concept("C");
            let d = o.interner_mut().intern_concept("D");
            let sub = o.interner_mut().intern_concept("Sub");
            let sup = o.interner_mut().intern_concept("Sup");
            let r = Role::Atomic(o.interner_mut().intern_role("R"));
            o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(c)));
            o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(d)));
            o.add_axiom(Axiom::EquivalentClasses(vec![
                Concept::named(sub),
                Concept::and([
                    Concept::exists(r, Concept::named(a)),
                    Concept::exists(r, Concept::named(b)),
                    Concept::forall(r, Concept::or([Concept::named(a), Concept::named(b)])),
                ]),
            ]));
            o.add_axiom(Axiom::EquivalentClasses(vec![
                Concept::named(sup),
                Concept::forall(r, Concept::or([Concept::named(c), Concept::named(d)])),
            ]));
            (sub, sup)
        }),
        "A: Sub ⊑ Sup must hold (full pizza analog)"
    );
}

/// No disjunction. A⊑C; Sub ≡ ∃R.A ⊓ ∀R.A; Sup ≡ ∀R.C. The minimal failing case:
/// distinct ∀-fillers (A vs C, bridged by A⊑C) force backward ∀-recognition.
#[test]
fn case_b_no_disjunction() {
    assert!(
        holds(|o| {
            let a = o.interner_mut().intern_concept("A");
            let c = o.interner_mut().intern_concept("C");
            let sub = o.interner_mut().intern_concept("Sub");
            let sup = o.interner_mut().intern_concept("Sup");
            let r = Role::Atomic(o.interner_mut().intern_role("R"));
            o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(c)));
            o.add_axiom(Axiom::EquivalentClasses(vec![
                Concept::named(sub),
                Concept::and([
                    Concept::exists(r, Concept::named(a)),
                    Concept::forall(r, Concept::named(a)),
                ]),
            ]));
            o.add_axiom(Axiom::EquivalentClasses(vec![
                Concept::named(sup),
                Concept::forall(r, Concept::named(c)),
            ]));
            (sub, sup)
        }),
        "B: Sub ⊑ Sup must hold (∀-recognition with distinct fillers, no ⊔)"
    );
}

/// ⊔ on the RHS filler. Sub ≡ ∃R.A ⊓ ∀R.A; Sup ≡ ∀R.(A⊔B). Sub ⊑ Sup (A ⊑ A⊔B).
#[test]
fn case_c_disjunction_rhs_only() {
    assert!(
        holds(|o| {
            let a = o.interner_mut().intern_concept("A");
            let b = o.interner_mut().intern_concept("B");
            let sub = o.interner_mut().intern_concept("Sub");
            let sup = o.interner_mut().intern_concept("Sup");
            let r = Role::Atomic(o.interner_mut().intern_role("R"));
            o.add_axiom(Axiom::EquivalentClasses(vec![
                Concept::named(sub),
                Concept::and([
                    Concept::exists(r, Concept::named(a)),
                    Concept::forall(r, Concept::named(a)),
                ]),
            ]));
            o.add_axiom(Axiom::EquivalentClasses(vec![
                Concept::named(sup),
                Concept::forall(r, Concept::or([Concept::named(a), Concept::named(b)])),
            ]));
            (sub, sup)
        }),
        "C: Sub ⊑ Sup must hold (∀ over disjunctive filler)"
    );
}

/// Told subsumption INTO a disjunct. A⊑C; Sub ≡ ∃R.A ⊓ ∀R.A; Sup ≡ ∀R.(C⊔D).
#[test]
fn case_d_told_into_disjunct() {
    assert!(
        holds(|o| {
            let a = o.interner_mut().intern_concept("A");
            let c = o.interner_mut().intern_concept("C");
            let d = o.interner_mut().intern_concept("D");
            let sub = o.interner_mut().intern_concept("Sub");
            let sup = o.interner_mut().intern_concept("Sup");
            let r = Role::Atomic(o.interner_mut().intern_role("R"));
            o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(c)));
            o.add_axiom(Axiom::EquivalentClasses(vec![
                Concept::named(sub),
                Concept::and([
                    Concept::exists(r, Concept::named(a)),
                    Concept::forall(r, Concept::named(a)),
                ]),
            ]));
            o.add_axiom(Axiom::EquivalentClasses(vec![
                Concept::named(sup),
                Concept::forall(r, Concept::or([Concept::named(c), Concept::named(d)])),
            ]));
            (sub, sup)
        }),
        "D: Sub ⊑ Sup must hold (told subsumption into a disjunct under ∀)"
    );
}

/// RAW concept subsumption (no named/defined classes). `is_subsumed_by` NNF-negates
/// the superclass at query time, so this path always worked — it proves the core
/// ∀/sat reasoning is correct and isolates the bug to the named-definition path.
#[test]
fn case_e_raw_concept_subsumption() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("A");
    let b = o.interner_mut().intern_concept("B");
    let r = Role::Atomic(o.interner_mut().intern_role("R"));
    let sub = Concept::and([
        Concept::exists(r, Concept::named(a)),
        Concept::forall(r, Concept::named(a)),
    ]);
    let sup = Concept::forall(r, Concept::or([Concept::named(a), Concept::named(b)]));
    let session = ReasonerSession::from_ontology(o).expect("compile");
    assert!(
        session
            .is_subsumed_by(&sub, &sup)
            .expect("subsumption")
            .holds(),
        "E: (∃R.A ⊓ ∀R.A) ⊑ ∀R.(A⊔B) must hold (raw concepts, no named defs)"
    );
}

/// BARE ∀-rule clash: `∃R.A ⊓ ∀R.¬A` must be unsatisfiable. Proves the ∀-rule
/// fires on the ∃'s successor — always worked.
#[test]
fn case_g2_bare_forall_clash() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("A");
    let r = Role::Atomic(o.interner_mut().intern_role("R"));
    let probe = Concept::and([
        Concept::exists(r, Concept::named(a)),
        Concept::forall(r, Concept::not(Concept::named(a))),
    ]);
    let session = ReasonerSession::from_ontology(o).expect("compile");
    assert_eq!(
        session.is_satisfiable(&probe).expect("sat"),
        SatisfiabilityResult::Unsatisfiable,
        "G2: ∃R.A ⊓ ∀R.¬A must be unsatisfiable (bare ∀-rule)"
    );
}

/// Explicit `SubClassOf(∀R.A, Sup)` GCI with Sub carrying the SAME filler ∀R.A.
/// Worked pre-fix because content-addressed naming collapses both ∀R.A to one
/// name, giving a positive forward chain Sub → X → Sup (no recognition needed).
#[test]
fn case_f_explicit_gci_forall_lhs() {
    assert!(
        holds(|o| {
            let a = o.interner_mut().intern_concept("A");
            let sub = o.interner_mut().intern_concept("Sub");
            let sup = o.interner_mut().intern_concept("Sup");
            let r = Role::Atomic(o.interner_mut().intern_role("R"));
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(sub),
                Concept::and([
                    Concept::exists(r, Concept::named(a)),
                    Concept::forall(r, Concept::named(a)),
                ]),
            ));
            o.add_axiom(Axiom::SubClassOf(
                Concept::forall(r, Concept::named(a)),
                Concept::named(sup),
            ));
            (sub, sup)
        }),
        "F: Sub ⊑ Sup must hold (∀-LHS GCI, matching filler)"
    );
}

/// `Sup ≡ ∀R.A` via two explicit SubClassOf, Sub carrying the same ∀R.A. Also a
/// matching-filler case → positive forward chain → worked pre-fix.
#[test]
fn case_f2_both_directions_explicit() {
    assert!(
        holds(|o| {
            let a = o.interner_mut().intern_concept("A");
            let sub = o.interner_mut().intern_concept("Sub");
            let sup = o.interner_mut().intern_concept("Sup");
            let r = Role::Atomic(o.interner_mut().intern_role("R"));
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(sub),
                Concept::and([
                    Concept::exists(r, Concept::named(a)),
                    Concept::forall(r, Concept::named(a)),
                ]),
            ));
            o.add_axiom(Axiom::SubClassOf(
                Concept::forall(r, Concept::named(a)),
                Concept::named(sup),
            ));
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(sup),
                Concept::forall(r, Concept::named(a)),
            ));
            (sub, sup)
        }),
        "F2: Sub ⊑ Sup must hold (both ∀R.A directions, matching filler)"
    );
}

/// Case G — EXPLICIT-GCI recognition with mismatched fillers (the gap the
/// EquivalentClasses-only fix left open; closed by routing top-level SubClassOf
/// through `emit_inclusion`). A⊑C; `SubClassOf(Sub, ∃R.A ⊓ ∀R.A)` and
/// `SubClassOf(∀R.C, Sup)` — NO EquivalentClasses. The complex LHS `∀R.C` must
/// be recognised from `¬Sup`, i.e. needs the contrapositive `¬Sup ⊑ ∃R.¬C`.
#[test]
fn case_g_explicit_gci_recognition_mismatched_filler() {
    assert!(
        holds(|o| {
            let a = o.interner_mut().intern_concept("A");
            let c = o.interner_mut().intern_concept("C");
            let sub = o.interner_mut().intern_concept("Sub");
            let sup = o.interner_mut().intern_concept("Sup");
            let r = Role::Atomic(o.interner_mut().intern_role("R"));
            o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(c)));
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(sub),
                Concept::and([
                    Concept::exists(r, Concept::named(a)),
                    Concept::forall(r, Concept::named(a)),
                ]),
            ));
            o.add_axiom(Axiom::SubClassOf(
                Concept::forall(r, Concept::named(c)),
                Concept::named(sup),
            ));
            (sub, sup)
        }),
        "G: Sub ⊑ Sup must hold (explicit ∀R.C ⊑ Sup GCI recognition, distinct filler)"
    );
}

/// Case H — both-complex top-level GCI. Compiling this must TERMINATE (the
/// contrapositive is emitted once at top level and re-clausified through the
/// recursive path, which does not re-contrapose). A⊑C; `Sub ⊑ ∃R.A ⊓ ∀R.A`;
/// `SubClassOf(∀R.C, ∃S.Top-ish)` would force a witness — here we keep it a
/// clean termination + recognition check: `∀R.C ⊑ ∀S.D` with Sub also ⊑ ∀S-free.
/// The assertion is simply that compilation + a query return without hanging.
#[test]
fn case_h_both_complex_gci_terminates() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("A");
    let c = o.interner_mut().intern_concept("C");
    let d = o.interner_mut().intern_concept("D");
    let sub = o.interner_mut().intern_concept("Sub");
    let r = Role::Atomic(o.interner_mut().intern_role("R"));
    let s = Role::Atomic(o.interner_mut().intern_role("S"));
    o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(c)));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(sub),
        Concept::and([
            Concept::exists(r, Concept::named(a)),
            Concept::forall(r, Concept::named(a)),
        ]),
    ));
    // Both sides complex → exercises the one-shot contrapositive (must not loop).
    o.add_axiom(Axiom::SubClassOf(
        Concept::forall(r, Concept::named(c)),
        Concept::forall(s, Concept::named(d)),
    ));
    let session = ReasonerSession::from_ontology(o).expect("compile must terminate");
    // Any query suffices — we're asserting compile + reason don't hang/panic.
    assert!(
        session
            .is_named_subsumed_by(sub, sub)
            .expect("query")
            .holds()
    );
}
