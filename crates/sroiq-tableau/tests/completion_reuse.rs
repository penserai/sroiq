//! Completion-reuse correctness: `begin_concept_completion` + repeated
//! `probe_against_completion` must yield the IDENTICAL subsumption verdict as a
//! from-seed probe, for every `sup` probed against one reused completion. This
//! is the safety contract for the GALEN ET-step-2 perf work (reuse a concept's
//! branch-free completion across its top-search probes instead of rebuilding).
//!
//! The from-seed control uses a SEPARATE reasoner per probe (no shared session
//! cache), so each assertion is a genuine reuse-vs-from-seed differential — not
//! a tautological cache read. Both paths run under the SAME [`ForallMode`], and
//! the suite sweeps `FullBfs`, `Incremental`, and `CrossCheck`: GALEN classifies
//! under `Incremental`, where the ∀-token store (`forall_tokens` /
//! `forall_target`) is the one piece of completion state that delta probes
//! mutate and `reset_to_mark` must cleanly restore. The transitive-role +
//! `∃R.D`-recognizer shape below forces `step_tokens_on_edge` to fire and read
//! `forall_target` across a reset boundary — the exact path that would expose a
//! token leak if one existed.

use std::sync::Arc;

use sroiq_syntax::{Axiom, Concept, ConceptName, Ontology, Role};
use sroiq_tableau::{AlchReasoner, CompiledOntology, Consistency, ForallMode};

fn compile(o: Ontology) -> Arc<CompiledOntology> {
    // This gate exercises raw-label completion reuse. Reduced snapshots decline
    // that optimization; definition_elimination.rs tests their query fallback.
    Arc::new(CompiledOntology::compile_with_definition_elimination(o, false).expect("compile"))
}

/// From-seed verdict for `sub ⊑ sup` under `mode` (Inconsistent = subsumed), on
/// a FRESH reasoner — the independent control the reuse path must match.
fn from_seed(
    c: &Arc<CompiledOntology>,
    sub: ConceptName,
    sup: ConceptName,
    mode: ForallMode,
) -> Consistency {
    let mut r = AlchReasoner::empty_seeded(c.clone()).with_forall_mode(mode);
    r.reset_to_seed_state();
    r.probe_named_subsumed_by_reusable(sub, sup, None).unwrap()
}

/// Reuse `sub`'s completion across `sups` under `mode`, asserting each verdict
/// matches a from-seed probe. Returns the verdicts so callers can also sanity-
/// check specific subsumptions. Panics if `sub`'s completion is not reusable
/// (the caller is expected to pick a branch-free `sub`).
fn reuse_must_match_from_seed(
    compiled: &Arc<CompiledOntology>,
    sub: ConceptName,
    sups: &[ConceptName],
    mode: ForallMode,
) -> Vec<Consistency> {
    let mut reasoner = AlchReasoner::empty_seeded(compiled.clone()).with_forall_mode(mode);
    let (mark, proof_checkpoint, ni_checkpoint, node) = reasoner
        .begin_concept_completion(sub, None)
        .unwrap()
        .expect("sub's completion should be clash-free + branch-free");
    sups.iter()
        .map(|&sup| {
            let reuse = reasoner
                .probe_against_completion(mark, proof_checkpoint, ni_checkpoint, node, sup, None)
                .unwrap();
            let seed = from_seed(compiled, sub, sup, mode);
            assert_eq!(
                reuse, seed,
                "{mode:?}: {sub:?} ⊑ {sup:?}: reuse {reuse:?} vs from-seed {seed:?}"
            );
            reuse
        })
        .collect()
}

/// `X ≡ C ⊓ ∃R.D ; Sub ⊑ C ; Sub ⊑ ∃R.D ; E unrelated.` Recognition gap shape.
fn conjunctive_exists_ontology() -> (Ontology, [ConceptName; 5]) {
    let mut o = Ontology::new();
    let x = o.interner_mut().intern_concept("X");
    let c = o.interner_mut().intern_concept("C");
    let d = o.interner_mut().intern_concept("D");
    let sub = o.interner_mut().intern_concept("Sub");
    let e = o.interner_mut().intern_concept("E");
    let r = Role::Atomic(o.interner_mut().intern_role("R"));
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(x),
        Concept::and([Concept::named(c), Concept::exists(r, Concept::named(d))]),
    ]));
    o.add_axiom(Axiom::SubClassOf(Concept::named(sub), Concept::named(c)));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(sub),
        Concept::exists(r, Concept::named(d)),
    ));
    (o, [x, c, d, sub, e])
}

/// Transitive `R`, `C ⊑ ∃R.Filler`, `Filler ⊑ ∃R.G` (a 2-hop R-chain),
/// `C ⊑ ∀R.D`, `D ⊑ E`, `∃R.D ⊑ Y`. Under transitivity the ∀-token started at
/// `C` must STEP across both R-edges (`step_tokens_on_edge` reads
/// `forall_target` at the second edge), planting `D` on every R-successor — so
/// `C ⊑ Y` holds ONLY because the ∀ fired. Reusing `C`'s completion across many
/// sups, then re-probing under `Incremental`, exercises token build → delta
/// token (from `¬Y = ∀R.¬D`) → `reset_to_mark` → next probe. If `reset_to_mark`
/// failed to unwind the delta tokens, a later probe would diverge from-seed.
fn forall_chain_ontology() -> (Ontology, ConceptName, [ConceptName; 7]) {
    let mut o = Ontology::new();
    let c = o.interner_mut().intern_concept("C");
    let d = o.interner_mut().intern_concept("D");
    let e = o.interner_mut().intern_concept("E");
    let filler = o.interner_mut().intern_concept("Filler");
    let g = o.interner_mut().intern_concept("G");
    let y = o.interner_mut().intern_concept("Y");
    let xx = o.interner_mut().intern_concept("Xx");
    let r = Role::Atomic(o.interner_mut().intern_role("R"));
    o.add_axiom(Axiom::TransitiveObjectProperty(r));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(c),
        Concept::exists(r, Concept::named(filler)),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(filler),
        Concept::exists(r, Concept::named(g)),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(c),
        Concept::forall(r, Concept::named(d)),
    ));
    o.add_axiom(Axiom::SubClassOf(Concept::named(d), Concept::named(e)));
    // Only the recognizer direction is needed here. Full equivalence also
    // entails the clausal contrapositive Top ⊑ Y ⊔ ∃R.¬D, which correctly
    // opens a branch and therefore makes the completion ineligible for this
    // explicitly branch-free reuse test.
    o.add_axiom(Axiom::SubClassOf(
        Concept::exists(r, Concept::named(d)),
        Concept::named(y),
    ));
    (o, c, [c, y, d, e, filler, g, xx])
}

const MODES: [ForallMode; 3] = [
    ForallMode::FullBfs,
    ForallMode::Incremental,
    ForallMode::CrossCheck,
];

#[test]
fn completion_reuse_matches_from_seed_across_many_sups() {
    let (o, [x, c, d, sub, e]) = conjunctive_exists_ontology();
    let compiled = compile(o);
    for mode in MODES {
        let verdicts = reuse_must_match_from_seed(&compiled, sub, &[x, c, d, e, sub], mode);
        // Sanity: Sub ⊑ {X, C, Sub} hold (Inconsistent), Sub ⊑ {D, E} do not.
        let subsumed = verdicts
            .iter()
            .filter(|v| **v == Consistency::Inconsistent)
            .count();
        assert_eq!(subsumed, 3, "{mode:?}: expected Sub ⊑ X, C, Sub");
    }
}

#[test]
fn completion_reuse_matches_from_seed_with_forall_token_chain() {
    let (o, c, [c2, y, d, e, filler, g, xx]) = forall_chain_ontology();
    let compiled = compile(o);
    for mode in MODES {
        // Probe order deliberately interleaves the ∀-dependent recognizer `Y`
        // with cheap NotSubsumed sups, so a leaked delta token from the `¬Y`
        // probe would corrupt a SUBSEQUENT probe and surface as a mismatch.
        let verdicts =
            reuse_must_match_from_seed(&compiled, c, &[xx, y, d, c2, g, y, e, filler], mode);
        // `C ⊑ Y` (positions 1 and 5) must hold — and ONLY because the ∀-token
        // planted `D` on C's R-successor. `C ⊑ C` holds; the rest do not.
        assert_eq!(
            verdicts[1],
            Consistency::Inconsistent,
            "{mode:?}: C ⊑ Y (via ∀R.D)"
        );
        assert_eq!(
            verdicts[5],
            Consistency::Inconsistent,
            "{mode:?}: C ⊑ Y on re-probe"
        );
        assert_eq!(verdicts[3], Consistency::Inconsistent, "{mode:?}: C ⊑ C");
        assert_eq!(verdicts[0], Consistency::Consistent, "{mode:?}: C ⋢ Xx");
        assert_eq!(verdicts[2], Consistency::Consistent, "{mode:?}: C ⋢ D");
    }
}

#[test]
fn branched_completion_is_not_reused() {
    // Sub ⊑ (A ⊔ B): asserting Sub opens a disjunctive branch, so Sub's
    // completion is NOT branch-free → begin_concept_completion returns None and
    // the caller must fall back to a from-seed probe (which still works).
    let mut o = Ontology::new();
    let sub = o.interner_mut().intern_concept("Sub");
    let a = o.interner_mut().intern_concept("A");
    let b = o.interner_mut().intern_concept("B");
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(sub),
        Concept::or([Concept::named(a), Concept::named(b)]),
    ));
    let compiled = compile(o);
    for mode in MODES {
        let mut reasoner = AlchReasoner::empty_seeded(compiled.clone()).with_forall_mode(mode);
        assert!(
            reasoner
                .begin_concept_completion(sub, None)
                .unwrap()
                .is_none(),
            "{mode:?}: a branched (Sub ⊑ A⊔B) completion must not be offered for reuse"
        );
        // From-seed still answers correctly: Sub ⊑ Sub holds.
        assert_eq!(
            from_seed(&compiled, sub, sub, mode),
            Consistency::Inconsistent
        );
    }
}
