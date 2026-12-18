//! Integration & differential tests for multi-threaded non-deterministic
//! tableau branch search (`AlchReasoner::with_parallel_branch_depth` and
//! `ReasonerSession::with_parallel_tableau`).

use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::cancel::CancellationToken;
use sroiq_tableau::reasoner::{AlchReasoner, Consistency, ReasoningLimits};
use sroiq_tableau::services::{ReasonerSession, SatisfiabilityResult};

/// Build a hard non-Horn disjunctive branching tree of depth `d` anchored at
/// `root`: each level `l` branches `L_l ⊑ Left_l ⊔ Right_l`, where `Left_l`
/// expands into a chain of `branch_work` concepts before forcing a clash at
/// leaf depth `d` (unless `make_rightmost_sat` leaves the rightmost leaf open).
fn build_branching_ontology(
    depth: usize,
    chain_len: usize,
    make_rightmost_sat: bool,
) -> (Ontology, sroiq_syntax::ConceptName) {
    let mut o = Ontology::new();
    let interner = o.interner_mut();
    let r = interner.intern_role("step");
    let root = interner.intern_concept("Root");
    let ind = interner.intern_individual("a0");

    // Create a binary tree of concepts `N_{level}_{idx}` for level in 0..=depth.
    let mut nodes: Vec<Vec<sroiq_syntax::ConceptName>> = Vec::new();
    for lvl in 0..=depth {
        let count = 1usize << lvl;
        let mut row = Vec::with_capacity(count);
        for idx in 0..count {
            row.push(interner.intern_concept(&format!("N_{lvl}_{idx}")));
        }
        nodes.push(row);
    }

    // Create filler chains at each internal choice so sequential warmup is exceeded
    // and parallel branch splitting triggers cleanly.
    let mut chains: Vec<Vec<sroiq_syntax::ConceptName>> = Vec::new();
    let mut total_chains = 0usize;
    for lvl in 0..depth {
        total_chains += 1usize << (lvl + 1);
    }
    for c_idx in 0..total_chains {
        let mut chain = Vec::with_capacity(chain_len);
        for k in 0..chain_len {
            chain.push(interner.intern_concept(&format!("Work_{c_idx}_{k}")));
        }
        chains.push(chain);
    }

    let clash_a = interner.intern_concept("ClashA");
    let clash_b = interner.intern_concept("ClashB");
    let ok_leaf = interner.intern_concept("OkLeaf");

    o.add_axiom(Axiom::ClassAssertion(Concept::named(root), ind));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(root),
        Concept::named(nodes[0][0]),
    ));
    o.add_axiom(Axiom::DisjointClasses(vec![
        Concept::named(clash_a),
        Concept::named(clash_b),
    ]));

    let mut c_cursor = 0usize;
    for lvl in 0..depth {
        let count = 1usize << lvl;
        for idx in 0..count {
            let parent = nodes[lvl][idx];
            let left_child = nodes[lvl + 1][idx * 2];
            let right_child = nodes[lvl + 1][idx * 2 + 1];

            let left_chain = &chains[c_cursor];
            c_cursor += 1;
            let right_chain = &chains[c_cursor];
            c_cursor += 1;

            // `parent ⊑ left_chain[0] ⊔ right_chain[0]`
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(parent),
                Concept::or([Concept::named(left_chain[0]), Concept::named(right_chain[0])]),
            ));

            // Chain propagation `Work_0 ⊑ Work_1 ⊑ ... ⊑ child`
            for w in left_chain.windows(2) {
                o.add_axiom(Axiom::SubClassOf(Concept::named(w[0]), Concept::named(w[1])));
            }
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(*left_chain.last().unwrap()),
                Concept::exists(Role::Atomic(r), Concept::named(left_child)),
            ));

            for w in right_chain.windows(2) {
                o.add_axiom(Axiom::SubClassOf(Concept::named(w[0]), Concept::named(w[1])));
            }
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(*right_chain.last().unwrap()),
                Concept::exists(Role::Atomic(r), Concept::named(right_child)),
            ));
        }
    }

    // Leaf axioms: every leaf clashes except optionally the rightmost leaf!
    let leaf_count = 1usize << depth;
    for (idx, &leaf) in nodes[depth].iter().enumerate() {
        if make_rightmost_sat && idx + 1 == leaf_count {
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(leaf),
                Concept::named(ok_leaf),
            ));
        } else {
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(leaf),
                Concept::and([Concept::named(clash_a), Concept::named(clash_b)]),
            ));
        }
    }

    (o, root)
}

#[test]
fn parallel_tableau_branch_search_sat_and_unsat_match_sequential_and_split() {
    // 1. SAT case: leftmost subtree clashes after deep work, rightmost leaf is open!
    let (sat_ont, sat_root) = build_branching_ontology(4, 10, true);
    let mut seq_sat = AlchReasoner::new(sat_ont.clone()).unwrap();
    assert_eq!(seq_sat.check_consistency(), Consistency::Consistent);

    let mut par_sat = AlchReasoner::new(sat_ont.clone())
        .unwrap()
        .with_parallel_branch_depth(2)
        .with_parallel_branch_warmup(4);
    let par_sat_report = par_sat.check_consistency_report();
    assert_eq!(par_sat_report.verdict, Consistency::Consistent);
    if rayon::current_num_threads() > 1 {
        assert!(
            par_sat_report.search_profile.parallel_branch_splits > 0,
            "expected at least one parallel branch split on SAT branching tree"
        );
    }

    // Verify ReasonerSession::with_parallel_tableau(true) parity!
    let sess_sat = ReasonerSession::from_ontology(sat_ont)
        .unwrap()
        .with_finite_models(false)
        .with_parallel_tableau(true);
    assert_eq!(sess_sat.check_consistency(), Consistency::Consistent);
    assert_eq!(
        sess_sat.is_satisfiable(&Concept::named(sat_root)).unwrap(),
        SatisfiabilityResult::Satisfiable
    );

    // 2. UNSAT case: ALL 16 leaves refute — multi-level parallel split refutes cleanly!
    let (unsat_ont, unsat_root) = build_branching_ontology(4, 10, false);
    let mut seq_unsat = AlchReasoner::new(unsat_ont.clone()).unwrap();
    assert_eq!(seq_unsat.check_consistency(), Consistency::Inconsistent);

    let mut par_unsat = AlchReasoner::new(unsat_ont.clone())
        .unwrap()
        .with_parallel_branch_depth(2)
        .with_parallel_branch_warmup(4);
    let par_unsat_report = par_unsat.check_consistency_report();
    assert_eq!(par_unsat_report.verdict, Consistency::Inconsistent);
    if rayon::current_num_threads() > 1 {
        assert!(
            par_unsat_report.search_profile.parallel_branch_splits > 0,
            "expected at least one parallel branch split on UNSAT branching tree"
        );
    }

    let sess_unsat = ReasonerSession::from_ontology(unsat_ont)
        .unwrap()
        .with_finite_models(false)
        .with_parallel_tableau(true);
    assert_eq!(sess_unsat.check_consistency(), Consistency::Inconsistent);
    assert_eq!(
        sess_unsat
            .is_satisfiable(&Concept::named(unsat_root))
            .unwrap(),
        SatisfiabilityResult::Unsatisfiable
    );
}

#[test]
fn parallel_tableau_propagates_parent_cancellation_and_unknown_soundly() {
    let (unsat_ont, _) = build_branching_ontology(4, 10, false);

    // 1. Pre-cancelled caller token returns Cancelled immediately.
    let token = CancellationToken::new();
    token.cancel();
    let mut par_cancel = AlchReasoner::new(unsat_ont.clone())
        .unwrap()
        .with_parallel_branch_depth(2)
        .with_parallel_branch_warmup(2);
    assert!(par_cancel.check_consistency_with_cancel(&token).is_err());

    // 2. Tight iteration limit causing a sibling to halt -> conservative Unknown
    //    (NEVER a false Inconsistent or false Consistent!).
    let d = ReasoningLimits::default();
    let limits = ReasoningLimits::new(
        d.max_tableau_nodes(),
        30,
        d.max_proof_nodes(),
        d.max_open_branches(),
        d.max_retained_firings(),
        d.max_forall_tokens(),
    );
    let mut par_limited = AlchReasoner::new(unsat_ont)
        .unwrap()
        .with_parallel_branch_depth(2)
        .with_parallel_branch_warmup(2)
        .with_reasoning_limits(limits);
    assert_eq!(par_limited.check_consistency(), Consistency::Unknown);
}

#[test]
fn parallel_tableau_handles_unconditional_root_contradiction_with_early_exit() {
    // Disjunctive branch on `a0` alongside a separate unconditional contradiction
    // on `b0` discovered after a short chain (deps == ∅).
    let mut o = Ontology::new();
    let interner = o.interner_mut();
    let a0 = interner.intern_individual("a0");
    let b0 = interner.intern_individual("b0");
    let p = interner.intern_concept("P");
    let q = interner.intern_concept("Q");
    let u0 = interner.intern_concept("U0");
    let u1 = interner.intern_concept("U1");
    let u2 = interner.intern_concept("U2");
    let ca = interner.intern_concept("CA");
    let cb = interner.intern_concept("CB");

    // Branch on a0: (P ⊔ Q)(a0) with chains on P and Q.
    let mut p_chain = Vec::new();
    let mut q_chain = Vec::new();
    for k in 0..12 {
        p_chain.push(interner.intern_concept(&format!("P_{k}")));
        q_chain.push(interner.intern_concept(&format!("Q_{k}")));
    }

    o.add_axiom(Axiom::ClassAssertion(
        Concept::or([Concept::named(p), Concept::named(q)]),
        a0,
    ));
    o.add_axiom(Axiom::SubClassOf(Concept::named(p), Concept::named(p_chain[0])));
    o.add_axiom(Axiom::SubClassOf(Concept::named(q), Concept::named(q_chain[0])));
    for w in p_chain.windows(2) {
        o.add_axiom(Axiom::SubClassOf(Concept::named(w[0]), Concept::named(w[1])));
    }
    for w in q_chain.windows(2) {
        o.add_axiom(Axiom::SubClassOf(Concept::named(w[0]), Concept::named(w[1])));
    }

    // Separate unconditional contradiction on b0.
    o.add_axiom(Axiom::ClassAssertion(Concept::named(u0), b0));
    o.add_axiom(Axiom::SubClassOf(Concept::named(u0), Concept::named(u1)));
    o.add_axiom(Axiom::SubClassOf(Concept::named(u1), Concept::named(u2)));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(u2),
        Concept::and([Concept::named(ca), Concept::named(cb)]),
    ));
    o.add_axiom(Axiom::DisjointClasses(vec![
        Concept::named(ca),
        Concept::named(cb),
    ]));

    let mut par = AlchReasoner::new(o)
        .unwrap()
        .with_parallel_branch_depth(2)
        .with_parallel_branch_warmup(1);
    assert_eq!(par.check_consistency(), Consistency::Inconsistent);
}
