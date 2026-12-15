//! Regression tests for the chain-RIA recursion leak
//! (EVALUATION_2026-06.md §3.1).
//!
//! The old shared-state-pool construction spliced chain RIAs into the
//! shared NFA without the per-role scoping that `trans_loops` gave
//! `TransitiveObjectProperty` (the 8c08e13 GALEN fix), so any RIA whose
//! head recurred in its body created an unscoped ε-cycle that sibling /
//! constituent roles could traverse — unsound chain acceptance feeding
//! the ∀-rule. Fixed by the per-role unfolding construction (each role
//! gets its own automaton; embeddings are fresh copies); these tests
//! pin the contract.

use sroiq_rbox::compile_rbox;
use sroiq_syntax::{Axiom, Ontology, Role, RoleName, SubRoleExpression};

fn r(name: RoleName) -> Role {
    Role::Atomic(name)
}

/// `Cons∘Cons ⊑ Cons` (transitivity in chain form) with `hSD ⊑ Cons`,
/// `bs ⊑ Cons`: hSD's automaton must NOT accept a chain that entails
/// only a Cons-edge. This is the InterCondylar⊑MirrorImaged GALEN bug
/// class, reachable through the chain spelling the 8c08e13 fix does
/// not cover.
#[test]
fn chain_encoded_transitivity_leaks_to_sibling_subroles() {
    let mut o = Ontology::new();
    let hsd = o.interner_mut().intern_role("hSD");
    let bs = o.interner_mut().intern_role("bs");
    let cons = o.interner_mut().intern_role("Cons");
    o.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Chain(vec![r(cons), r(cons)]),
        r(cons),
    ));
    o.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Role(r(hsd)),
        r(cons),
    ));
    o.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Role(r(bs)),
        r(cons),
    ));
    let c = compile_rbox(&o).unwrap();

    // Sound: Cons accepts the mixed sub-role chain.
    assert!(
        c.automata
            .accepts(r(cons), &[r(hsd), r(bs), r(hsd)], &c.equivalence),
        "Cons should accept the mixed sub-role chain"
    );

    let nfa_leak = c
        .automata
        .accepts(r(hsd), &[r(hsd), r(bs), r(hsd)], &c.equivalence);
    let dfa_leak = c
        .dfas
        .accepts(r(hsd), &[r(hsd), r(bs), r(hsd)], &c.equivalence);
    assert!(
        !nfa_leak && !dfa_leak,
        "UNSOUND: hSD automaton accepts [hSD, bs, hSD] (nfa={nfa_leak}, dfa={dfa_leak})"
    );
}

/// Chain-form transitivity must still mark the role non-simple. Passes
/// on HEAD; kept as the sound half of the chain-form contract.
#[test]
fn chain_encoded_transitivity_marks_non_simple() {
    let mut o = Ontology::new();
    let cons = o.interner_mut().intern_role("Cons");
    o.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Chain(vec![r(cons), r(cons)]),
        r(cons),
    ));
    let c = compile_rbox(&o).unwrap();
    assert!(!c.is_simple(r(cons)), "Cons must be non-simple");
}

/// `R∘S ⊑ R` (head-recursive, regular per HKS). The shared NFA gains
/// the cycle a_R→s_S, a_S→a_R, reachable from S's own start state, so
/// S's automaton accepts [S,S] — but S∘S ⊑ S is NOT entailed.
#[test]
fn head_recursive_chain_leaks_into_tail_role() {
    let mut o = Ontology::new();
    let rr = o.interner_mut().intern_role("R");
    let ss = o.interner_mut().intern_role("S");
    o.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Chain(vec![r(rr), r(ss)]),
        r(rr),
    ));
    let c = compile_rbox(&o).unwrap();
    let nfa_leak = c.automata.accepts(r(ss), &[r(ss), r(ss)], &c.equivalence);
    let dfa_leak = c.dfas.accepts(r(ss), &[r(ss), r(ss)], &c.equivalence);
    assert!(
        !nfa_leak && !dfa_leak,
        "UNSOUND: S automaton accepts [S,S] under R∘S⊑R (nfa={nfa_leak}, dfa={dfa_leak})"
    );
}

/// `S∘R ⊑ R` (tail-recursive, the SNOMED `directSubstance` shape).
/// S must not accept [S,S]; R must accept [S,R] and [S,S,R] but not
/// [S] alone. On HEAD the S∘S leak fires here too.
#[test]
fn tail_recursive_chain_leaks_into_prefix_role() {
    let mut o = Ontology::new();
    let rr = o.interner_mut().intern_role("R");
    let ss = o.interner_mut().intern_role("S");
    o.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Chain(vec![r(ss), r(rr)]),
        r(rr),
    ));
    let c = compile_rbox(&o).unwrap();
    let s_leak = c.automata.accepts(r(ss), &[r(ss), r(ss)], &c.equivalence);
    let r_ok1 = c.automata.accepts(r(rr), &[r(ss), r(rr)], &c.equivalence);
    let r_ok2 = c
        .automata
        .accepts(r(rr), &[r(ss), r(ss), r(rr)], &c.equivalence);
    let r_bad = c.automata.accepts(r(rr), &[r(ss)], &c.equivalence);
    assert!(
        !s_leak && r_ok1 && r_ok2 && !r_bad,
        "tail-recursive chain contract violated \
         (S[S,S]={s_leak} R[S,R]={r_ok1} R[S,S,R]={r_ok2} R[S]={r_bad})"
    );
}

/// Mixed flatten/embed correctness: a transitive role above a deep
/// inclusion hierarchy must accept arbitrary mixed sub-role repetitions
/// (the non-complex subs are FLATTENED into direct symbol transitions —
/// the fix for the unfolding's multiplicative copy blowup, GALEN DFA
/// construction 21 s → 0.7 s), while the flattened subs themselves stay
/// singleton-only.
#[test]
fn flattened_hierarchy_under_transitive_super() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_role("A");
    let b = o.interner_mut().intern_role("B");
    let c = o.interner_mut().intern_role("C");
    let t = o.interner_mut().intern_role("T");
    // A ⊑ B ⊑ C ⊑ T, Trans(T).
    o.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Role(r(a)),
        r(b),
    ));
    o.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Role(r(b)),
        r(c),
    ));
    o.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Role(r(c)),
        r(t),
    ));
    o.add_axiom(Axiom::TransitiveObjectProperty(r(t)));
    let comp = compile_rbox(&o).unwrap();
    // T accepts every mixed sub-role chain.
    assert!(
        comp.dfas
            .accepts(r(t), &[r(a), r(c), r(b), r(t)], &comp.equivalence)
    );
    assert!(
        comp.automata
            .accepts(r(t), &[r(a), r(c), r(b), r(t)], &comp.equivalence)
    );
    // C (non-complex, flattened) accepts exactly its singleton subs.
    assert!(comp.dfas.accepts(r(c), &[r(a)], &comp.equivalence));
    assert!(comp.dfas.accepts(r(c), &[r(b)], &comp.equivalence));
    assert!(!comp.dfas.accepts(r(c), &[r(t)], &comp.equivalence));
    assert!(!comp.dfas.accepts(r(c), &[r(a), r(b)], &comp.equivalence));
    // B must not accept repetitions (transitivity is T's, not B's).
    assert!(!comp.dfas.accepts(r(b), &[r(a), r(a)], &comp.equivalence));
}
