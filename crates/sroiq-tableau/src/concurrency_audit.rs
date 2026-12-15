//! Phase 14 chunk 1 — compile-time assertions that
//! [`ReasonerSession`](crate::services::ReasonerSession) and the
//! transitive set of types it owns satisfy `Send + Sync`.
//!
//! The next chunk will lift `classify`'s per-concept sat queries onto a
//! [`rayon`](https://crates.io/crates/rayon) thread pool. That requires
//! the session to be cheaply cloneable across thread boundaries —
//! `Arc<CompiledOntology>` is, but only if every field of
//! `CompiledOntology` (transitively) is `Send + Sync`. The assertions
//! below are a typesystem gate: introduce a future field that doesn't
//! satisfy the contract (e.g. a `Cell`, a `Rc`, a raw pointer) and the
//! workspace stops compiling at this module rather than at a confusing
//! call site in chunk 2.
//!
//! These assertions are zero runtime cost — all work happens during
//! `cargo build`. They produce no symbols, no test binaries, and no
//! linker output. The only side effect is a build error if the
//! contract drifts.
//!
//! # Audit scope
//!
//! Each call inside `_ASSERT_*` constants below witnesses one concrete
//! type's `Send + Sync` impl. The list mirrors the Phase 14 chunk-1
//! audit checklist:
//!
//! | Type                          | Module                             | Notes                       |
//! |-------------------------------|------------------------------------|-----------------------------|
//! | `ReasonerSession`             | [`crate::services`]                | wraps `Arc<CompiledOntology>` |
//! | `CompiledOntology`            | [`crate::reasoner`]                | shared compile-once state    |
//! | `AlchReasoner`                | [`crate::reasoner`]                | per-run, owns `Tableau`      |
//! | `Tableau`                     | [`crate::engine`]                  | per-run mutable state        |
//! | `WorkingAbox`                 | [`crate::abox`]                    | slotmap nodes + edge index   |
//! | `GroundIndex`                 | [`crate::ground`]                  | concept/role/self/nominal labels |
//! | `ProofGraph`                  | [`crate::proof`]                   | append-only proof DAG        |
//! | `Trail`                       | [`crate::trail`]                   | backjump trail               |
//! | `InterestIndex`               | [`crate::matcher`]                 | inverted clause-shape lookup |
//! | `ClausePlan`                  | [`crate::matcher`]                 | per-clause join plan         |
//! | `Substitution`                | [`crate::matcher`]                 | small Copy struct            |
//! | `Ontology`                    | [`sroiq_syntax::ontology`]         | interner + axioms            |
//! | `Interner`                    | [`sroiq_syntax::intern`]           | concept/role/individual pools |
//! | `Concept`, `Axiom`, `DlClause`| [`sroiq_syntax`]                   | input + clausified shapes    |
//! | `ClausifierState`             | [`sroiq_normalize::clausify`]      | interner + transformer snapshot |
//! | `StructuralTransformer`       | [`sroiq_normalize::structural`]    | cache + definitions          |
//! | `CompiledRBox`                | [`sroiq_rbox`]                     | role hierarchy + automata    |
//!
//! All of these are built from `Vec`, `Box`, `SmallVec`, `BTreeSet`,
//! `BTreeMap`, `IndexMap` (`FxMap`), `IndexSet` (`FxSet`),
//! `slotmap::SlotMap` (Send + Sync per upstream docs as of v1), and
//! plain copy types. Nothing reaches `Rc`, `Cell`, `RefCell`,
//! thread-locals, or raw pointers — the audit found no shims required.

use crate::abox::WorkingAbox;
use crate::admission::{MemoryReservation, ProcessAdmission};
use crate::engine::Tableau;
use crate::ground::GroundIndex;
use crate::matcher::{ClausePlan, InterestIndex, Substitution};
use crate::proof::ProofGraph;
use crate::reasoner::{AlchReasoner, CompiledOntology};
use crate::services::ReasonerSession;
use crate::trail::Trail;
use sroiq_normalize::{ClausifierState, structural::StructuralTransformer};
use sroiq_rbox::CompiledRBox;
use sroiq_syntax::{Axiom, Concept, DlClause, Interner, Ontology};

/// Witness `Send + Sync` for every type the audit covers. Missing impls
/// fail the workspace build at this module.
const _ASSERT_REASONER_SESSION_SEND_SYNC: fn() = || {
    fn assert_send_sync<T: Send + Sync + ?Sized>() {}

    // The session itself — gates the rayon-parallel classify in
    // chunk 2.
    assert_send_sync::<ReasonerSession>();

    // Compiled state shared via Arc — this is the only field of
    // ReasonerSession.
    assert_send_sync::<CompiledOntology>();

    // Per-run reasoner. Built per-thread by the parallel classify, so
    // its mutable state doesn't need to be Send+Sync directly — but we
    // assert it anyway so that nothing thread-affine sneaks into the
    // type. (`Arc<CompiledOntology>` field is the bridge.)
    assert_send_sync::<AlchReasoner>();

    // Tableau and its sub-fields. Rule firings construct AlchReasoners
    // freshly per-call, but parallel realize might want to send a
    // Tableau to a worker thread (chunk 5).
    assert_send_sync::<Tableau>();
    assert_send_sync::<WorkingAbox>();
    assert_send_sync::<GroundIndex>();
    assert_send_sync::<ProofGraph>();
    assert_send_sync::<Trail>();

    // Matcher state structures. ClausePlan + InterestIndex live inside
    // CompiledOntology; Substitution is per-firing (Copy).
    assert_send_sync::<InterestIndex>();
    assert_send_sync::<ClausePlan>();
    assert_send_sync::<Substitution>();

    // sroiq-syntax core types — Ontology + interner + concept AST + clauses.
    assert_send_sync::<Ontology>();
    assert_send_sync::<Interner>();
    assert_send_sync::<Concept>();
    assert_send_sync::<Axiom>();
    assert_send_sync::<DlClause>();

    // sroiq-normalize state — feeds the augmentation path in
    // CompiledOntology::extend_with_augmentation.
    assert_send_sync::<ClausifierState>();
    assert_send_sync::<StructuralTransformer>();

    // sroiq-rbox compiled state.
    assert_send_sync::<CompiledRBox>();

    // Process-wide CPU/memory admission authority and byte reservations.
    assert_send_sync::<ProcessAdmission>();
    assert_send_sync::<MemoryReservation>();
};

#[cfg(test)]
mod tests {
    //! Cross-thread invariants for [`ReasonerSession`].
    //!
    //! These exercise the actual `Send`-across-thread-boundary at
    //! runtime — distinct from the compile-time `_ASSERT_*` constants
    //! above. Each test seeds a small ontology, compiles a session,
    //! moves clones to additional threads, and checks the verdicts
    //! match.
    //!
    //! These are NOT marked `#[ignore]`: each thread allocates its own
    //! `AlchReasoner` via `for_compiled`, so the Phase 12 process-wide
    //! `compile_count` is bumped at most once (at session construction)
    //! regardless of thread count. Other process-wide counters
    //! (`el_classify_count`, `rl_classify_count`, …) are also unaffected
    //! because every thread runs an independent saturation.
    //!
    //! Phase 14 chunk 1 deliverable.
    use super::*;
    use crate::reasoner::Consistency;
    use crate::services::{ReasonerSession, SubsumptionResult};
    use sroiq_syntax::{Axiom, Concept, Ontology};
    use std::sync::Arc;
    use std::thread;

    /// Build the small "A ⊑ B, B ⊑ C" ontology used by every test in
    /// this module. Returns `(ontology, [a, b, c])`.
    fn three_chain_ontology() -> (Ontology, [sroiq_syntax::ConceptName; 3]) {
        let mut ontology = Ontology::new();
        let a = ontology.interner_mut().intern_concept("A");
        let b = ontology.interner_mut().intern_concept("B");
        let c = ontology.interner_mut().intern_concept("C");
        ontology.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        ontology.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        (ontology, [a, b, c])
    }

    /// `compiled_ontology_arc_can_cross_thread_boundary`: build a
    /// `CompiledOntology`, clone its `Arc`, classify on another
    /// thread, join.
    #[test]
    fn compiled_ontology_arc_can_cross_thread_boundary() {
        let (ontology, _names) = three_chain_ontology();
        let session = ReasonerSession::from_ontology(ontology).expect("compile");
        let arc: Arc<CompiledOntology> = session.compiled().clone();
        let handle = thread::spawn(move || {
            let session = ReasonerSession::from_compiled(arc);
            session.check_consistency()
        });
        let verdict = handle.join().expect("worker thread panicked");
        assert_eq!(verdict, Consistency::Consistent);
    }

    /// `session_clone_can_cross_thread_boundary`: cloning a
    /// `ReasonerSession` (which is `Arc`-bumping internally) and
    /// classifying on another thread works end-to-end.
    #[test]
    fn session_clone_can_cross_thread_boundary() {
        let (ontology, names) = three_chain_ontology();
        let [a, _b, c] = names;
        let session = ReasonerSession::from_ontology(ontology).expect("compile");
        let worker = session.clone();
        let handle = thread::spawn(move || worker.is_named_subsumed_by(a, c));
        let result = handle.join().expect("worker panicked").expect("ok");
        assert_eq!(result, SubsumptionResult::Subsumed);
    }

    /// `session_check_consistency_concurrent`: 4 threads each call
    /// `session.check_consistency()` against the same compiled state.
    /// All 4 must agree on the verdict.
    #[test]
    fn session_check_consistency_concurrent() {
        let (ontology, _names) = three_chain_ontology();
        let session = ReasonerSession::from_ontology(ontology).expect("compile");
        let handles: Vec<_> = (0..4)
            .map(|_| {
                let worker = session.clone();
                thread::spawn(move || worker.check_consistency())
            })
            .collect();
        let verdicts: Vec<Consistency> = handles
            .into_iter()
            .map(|h| h.join().expect("worker panicked"))
            .collect();
        assert_eq!(verdicts.len(), 4);
        for v in &verdicts {
            assert_eq!(*v, Consistency::Consistent);
        }
    }

    /// `concurrent_classify_via_session_returns_same_hierarchy`: two
    /// independent threads both call `session.classify()`. Their
    /// outputs must be component-wise equal.
    ///
    /// `ClassHierarchy` doesn't derive `PartialEq`, so we compare the
    /// fields directly: concept list, direct subsumptions, unsat set,
    /// equivalence classes.
    #[test]
    fn concurrent_classify_via_session_returns_same_hierarchy() {
        let (ontology, _names) = three_chain_ontology();
        let session = ReasonerSession::from_ontology(ontology).expect("compile");

        let worker_a = session.clone();
        let worker_b = session.clone();
        let h_a = thread::spawn(move || worker_a.classify().expect("classify"));
        let h_b = thread::spawn(move || worker_b.classify().expect("classify"));
        let class_a = h_a.join().expect("worker a panicked");
        let class_b = h_b.join().expect("worker b panicked");

        assert_eq!(class_a.concepts, class_b.concepts);
        assert_eq!(class_a.direct_subsumptions, class_b.direct_subsumptions);
        assert_eq!(class_a.unsatisfiable, class_b.unsatisfiable);
        assert_eq!(class_a.equivalence_classes, class_b.equivalence_classes);
        // Sanity: the chain `A ⊑ B ⊑ C` should produce {A->B, B->C} as
        // direct subsumptions on top of the `Top` and `Bottom`
        // bookkeeping. We don't enumerate the exact pair set here
        // because the bookkeeping varies by EL/RL/QL/SROIQ path; the
        // determinism check above is what matters.
        assert!(
            !class_a.concepts.is_empty(),
            "classification produced no named concepts"
        );
    }
}
