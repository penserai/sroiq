//! Release benchmark suite for Track 4 core engine frontiers:
//! 1. Incremental OWL 2 RL TBox/RBox updates (`RlProgram::apply_tbox_delta`) vs full rebuild
//! 2. Zero-copy acyclic CSR SPARQL joins, bidirectional CSR property paths, and
//!    O(|L| + |R|) hash join / hash anti-join (`MINUS`) + `FILTER EXISTS` + `CONSTRUCT`
//! 3. Multi-threaded non-deterministic tableau branch search (`with_parallel_branch_depth`)
//!    on hard non-Horn SAT (early model exit) and UNSAT (parallel refutation) branching trees.

use std::time::Instant;

use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::reasoner::{AlchReasoner, Consistency};
use sroiq_tableau::rl::RlProgram;
use sroiq_tableau::services::{ReasonerSession, SparqlResult};

fn bench_4a_incremental_tbox() {
    println!("=== 4A: Incremental OWL 2 RL TBox/RBox Delta (100,000-individual graph) ===");
    let n_inds = 100_000usize;
    let mut ont = Ontology::new();
    let interner = ont.interner_mut();
    let student = interner.intern_concept("http://example.org/Student");
    let grad = interner.intern_concept("http://example.org/GraduateStudent");
    let person = interner.intern_concept("http://example.org/Person");
    let researcher = interner.intern_concept("http://example.org/Researcher");
    let dept = interner.intern_concept("http://example.org/Department");
    let org = interner.intern_concept("http://example.org/Organization");
    let member_of = interner.intern_role("http://example.org/memberOf");
    let advisor = interner.intern_role("http://example.org/advisor");
    let works_with = interner.intern_role("http://example.org/worksWith");

    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(grad),
        Concept::named(student),
    ));
    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(student),
        Concept::named(person),
    ));
    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(dept),
        Concept::named(org),
    ));
    ont.add_axiom(Axiom::ObjectPropertyDomain(
        Role::Atomic(member_of),
        Concept::named(person),
    ));
    ont.add_axiom(Axiom::ObjectPropertyRange(
        Role::Atomic(member_of),
        Concept::named(dept),
    ));

    let depts: Vec<_> = (0..50)
        .map(|i| ont.interner_mut().intern_individual(&format!("http://example.org/d{i}")))
        .collect();
    for &d in &depts {
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(dept), d));
    }
    for i in 0..n_inds {
        let ind = ont
            .interner_mut()
            .intern_individual(&format!("http://example.org/u{i}"));
        if i % 20 == 0 {
            ont.add_axiom(Axiom::ClassAssertion(Concept::named(grad), ind));
        } else {
            ont.add_axiom(Axiom::ClassAssertion(Concept::named(student), ind));
        }
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(member_of),
            ind,
            depts[i % depts.len()],
        ));
        if i % 50 == 0 && i + 1 < n_inds {
            let other = depts[i % depts.len()];
            ont.add_axiom(Axiom::ObjectPropertyAssertion(
                Role::Atomic(advisor),
                ind,
                other,
            ));
        }
    }

    let t0 = Instant::now();
    let mut prog = RlProgram::from_ontology(&ont).unwrap();
    prog.saturate();
    let cold_ms = t0.elapsed().as_secs_f64() * 1e3;

    // 1. Add TBox rule `GraduateStudent ⊑ Researcher` (5,000 affected out of 100,000 individuals).
    let ax_grad_res = Axiom::SubClassOf(Concept::named(grad), Concept::named(researcher));
    let t1 = Instant::now();
    let out_add = prog
        .apply_tbox_delta(std::slice::from_ref(&ax_grad_res), &[])
        .unwrap();
    let add_ms = t1.elapsed().as_secs_f64() * 1e3;

    // 2. Remove TBox rule `GraduateStudent ⊑ Researcher` via Rule-DRed.
    let t2 = Instant::now();
    let out_rem = prog
        .apply_tbox_delta(&[], std::slice::from_ref(&ax_grad_res))
        .unwrap();
    let rem_ms = t2.elapsed().as_secs_f64() * 1e3;

    // 3. Add RBox rule `advisor ⊑ worksWith` (2,000 affected edges out of 102,000).
    let ax_subprop = Axiom::SubObjectPropertyOf(
        sroiq_syntax::SubRoleExpression::Role(Role::Atomic(advisor)),
        Role::Atomic(works_with),
    );
    let t3 = Instant::now();
    let out_rbox = prog
        .apply_tbox_delta(std::slice::from_ref(&ax_subprop), &[])
        .unwrap();
    let rbox_add_ms = t3.elapsed().as_secs_f64() * 1e3;

    println!(
        "  Cold build + saturate (100k inds): {cold_ms:.2} ms\n  Incremental TBox ADD (+{} facts):  {add_ms:.3} ms ({:.1}x vs cold)\n  Incremental TBox DEL (-{} facts):  {rem_ms:.3} ms ({:.1}x vs cold)\n  Incremental RBox ADD (+{} edges):  {rbox_add_ms:.3} ms ({:.1}x vs cold)",
        out_add.net_added_class.len(),
        cold_ms / add_ms.max(1e-6),
        out_rem.net_removed_class.len(),
        cold_ms / rem_ms.max(1e-6),
        out_rbox.net_added_role.len(),
        cold_ms / rbox_add_ms.max(1e-6),
    );
}

fn bench_4b_csr_sparql_and_hash_joins() {
    println!("\n=== 4B: Zero-Copy CSR SPARQL, Bidirectional Paths & O(|L|+|R|) Hash Joins ===");
    let n = 5_000usize;
    let mut ont = Ontology::new();
    let interner = ont.interner_mut();
    let node = interner.intern_concept("http://example.org/Node");
    let active = interner.intern_concept("http://example.org/Active");
    let blocked = interner.intern_concept("http://example.org/Blocked");
    let next_r = interner.intern_role("http://example.org/next");
    let tag_r = interner.intern_role("http://example.org/tag");

    let inds: Vec<_> = (0..n)
        .map(|i| ont.interner_mut().intern_individual(&format!("http://example.org/n{i}")))
        .collect();
    let tags: Vec<_> = (0..20)
        .map(|i| ont.interner_mut().intern_individual(&format!("http://example.org/t{i}")))
        .collect();

    for i in 0..n {
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(node), inds[i]));
        if i % 2 == 0 {
            ont.add_axiom(Axiom::ClassAssertion(Concept::named(active), inds[i]));
        }
        if i % 4 == 0 {
            ont.add_axiom(Axiom::ClassAssertion(Concept::named(blocked), inds[i]));
        }
        if i + 1 < n {
            ont.add_axiom(Axiom::ObjectPropertyAssertion(
                Role::Atomic(next_r),
                inds[i],
                inds[i + 1],
            ));
        }
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(tag_r),
            inds[i],
            tags[i % tags.len()],
        ));
    }

    let session = ReasonerSession::from_ontology(ont).unwrap();
    // Warm RL program once.
    let _ = session.check_consistency();

    // 1. Acyclic CSR star/chain BGP (5,000 nodes).
    let t0 = Instant::now();
    let res_acyclic = session
        .query_sparql(
            r#"
            PREFIX ex: <http://example.org/>
            SELECT ?x ?y ?t WHERE {
                ?x a ex:Active ;
                   ex:next ?y ;
                   ex:tag ?t .
            }
            "#,
        )
        .unwrap();
    let acyclic_ms = t0.elapsed().as_secs_f64() * 1e3;
    let acyclic_rows = match res_acyclic {
        SparqlResult::Solutions { rows, .. } => rows.len(),
        _ => 0,
    };

    // 2. Bidirectional CSR property path reachability over 5,000-hop chain.
    let t1 = Instant::now();
    let reach_yes = session
        .query_sparql("PREFIX ex: <http://example.org/> ASK { ex:n0 ex:next+ ex:n4999 }")
        .unwrap();
    let path_ms = t1.elapsed().as_secs_f64() * 1e3;

    // 3. 5,000 x 1,250 Hash Anti-Join (`MINUS`) + Hash LeftJoin (`OPTIONAL`).
    let t2 = Instant::now();
    let res_minus = session
        .query_sparql(
            r#"
            PREFIX ex: <http://example.org/>
            SELECT ?x ?t WHERE {
                { ?x a ex:Node }
                OPTIONAL { ?x ex:tag ?t }
                MINUS { ?x a ex:Blocked }
            }
            "#,
        )
        .unwrap();
    let minus_ms = t2.elapsed().as_secs_f64() * 1e3;
    let minus_rows = match res_minus {
        SparqlResult::Solutions { rows, .. } => rows.len(),
        _ => 0,
    };

    // 4. Correlated FILTER EXISTS + CONSTRUCT.
    let t3 = Instant::now();
    let constructed = session
        .query_sparql_construct(
            r#"
            PREFIX ex: <http://example.org/>
            CONSTRUCT { ?x ex:activeNext ?y }
            WHERE {
                ?x a ex:Active ; ex:next ?y .
                FILTER NOT EXISTS { ?x a ex:Blocked }
            }
            "#,
        )
        .unwrap();
    let construct_ms = t3.elapsed().as_secs_f64() * 1e3;

    println!(
        "  Acyclic CSR BGP ({acyclic_rows} rows):                  {acyclic_ms:.2} ms\n  Bidirectional CSR path 5,000-hop ({reach_yes:?}):     {path_ms:.2} ms\n  Hash OPTIONAL + Hash MINUS ({minus_rows} surviving rows): {minus_ms:.2} ms\n  FILTER NOT EXISTS + CONSTRUCT ({} triples):       {construct_ms:.2} ms",
        constructed.len()
    );
}

fn build_hard_nonhorn_tree(depth: usize, chain_len: usize, rightmost_sat: bool) -> Ontology {
    let mut o = Ontology::new();
    let interner = o.interner_mut();
    let r = interner.intern_role("step");
    let root = interner.intern_concept("Root");
    let ind = interner.intern_individual("a0");

    let mut nodes: Vec<Vec<_>> = Vec::new();
    for lvl in 0..=depth {
        let count = 1usize << lvl;
        nodes.push(
            (0..count)
                .map(|idx| interner.intern_concept(&format!("N_{lvl}_{idx}")))
                .collect(),
        );
    }

    let mut total_chains = 0usize;
    for lvl in 0..depth {
        total_chains += 1usize << (lvl + 1);
    }
    let mut chains: Vec<Vec<_>> = Vec::with_capacity(total_chains);
    for c_idx in 0..total_chains {
        chains.push(
            (0..chain_len)
                .map(|k| interner.intern_concept(&format!("W_{c_idx}_{k}")))
                .collect(),
        );
    }

    let ca = interner.intern_concept("CA");
    let cb = interner.intern_concept("CB");
    let ok = interner.intern_concept("OK");

    o.add_axiom(Axiom::ClassAssertion(Concept::named(root), ind));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(root),
        Concept::named(nodes[0][0]),
    ));
    o.add_axiom(Axiom::DisjointClasses(vec![
        Concept::named(ca),
        Concept::named(cb),
    ]));

    let mut cur = 0usize;
    for lvl in 0..depth {
        for idx in 0..(1usize << lvl) {
            let parent = nodes[lvl][idx];
            let lchild = nodes[lvl + 1][idx * 2];
            let rchild = nodes[lvl + 1][idx * 2 + 1];
            let lchain = &chains[cur];
            cur += 1;
            let rchain = &chains[cur];
            cur += 1;

            o.add_axiom(Axiom::SubClassOf(
                Concept::named(parent),
                Concept::or([Concept::named(lchain[0]), Concept::named(rchain[0])]),
            ));
            for w in lchain.windows(2) {
                o.add_axiom(Axiom::SubClassOf(Concept::named(w[0]), Concept::named(w[1])));
            }
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(*lchain.last().unwrap()),
                Concept::exists(Role::Atomic(r), Concept::named(lchild)),
            ));
            for w in rchain.windows(2) {
                o.add_axiom(Axiom::SubClassOf(Concept::named(w[0]), Concept::named(w[1])));
            }
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(*rchain.last().unwrap()),
                Concept::exists(Role::Atomic(r), Concept::named(rchild)),
            ));
        }
    }

    let leaves = 1usize << depth;
    for (idx, &leaf) in nodes[depth].iter().enumerate() {
        if rightmost_sat && idx + 1 == leaves {
            o.add_axiom(Axiom::SubClassOf(Concept::named(leaf), Concept::named(ok)));
        } else {
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(leaf),
                Concept::and([Concept::named(ca), Concept::named(cb)]),
            ));
        }
    }
    o
}

fn bench_4c_parallel_tableau() {
    println!("\n=== 4C: Multi-Threaded Non-Deterministic Tableau Search ===");
    for &(depth, chain_len) in &[(10usize, 8usize), (11usize, 8usize), (12usize, 6usize)] {
        let sat_ont = build_hard_nonhorn_tree(depth, chain_len, true);
        let unsat_ont = build_hard_nonhorn_tree(depth, chain_len, false);
        let leaves = 1usize << depth;

        // Pre-compile once so we measure pure tableau search time (not ontology parsing/clausification).
        let sat_compiled = std::sync::Arc::new(
            sroiq_tableau::reasoner::CompiledOntology::compile(sat_ont).unwrap(),
        );
        let unsat_compiled = std::sync::Arc::new(
            sroiq_tableau::reasoner::CompiledOntology::compile(unsat_ont).unwrap(),
        );

        let t0 = Instant::now();
        let mut seq_sat = AlchReasoner::for_compiled(sat_compiled.clone());
        assert_eq!(seq_sat.check_consistency(), Consistency::Consistent);
        let seq_sat_ms = t0.elapsed().as_secs_f64() * 1e3;

        let t1 = Instant::now();
        let mut par_sat = AlchReasoner::for_compiled(sat_compiled)
            .with_parallel_branch_depth(3)
            .with_parallel_branch_warmup(16);
        let rep_sat = par_sat.check_consistency_report();
        assert_eq!(rep_sat.verdict, Consistency::Consistent);
        let par_sat_ms = t1.elapsed().as_secs_f64() * 1e3;

        let t2 = Instant::now();
        let mut seq_unsat = AlchReasoner::for_compiled(unsat_compiled.clone());
        assert_eq!(seq_unsat.check_consistency(), Consistency::Inconsistent);
        let seq_unsat_ms = t2.elapsed().as_secs_f64() * 1e3;

        let t3 = Instant::now();
        let mut par_unsat = AlchReasoner::for_compiled(unsat_compiled)
            .with_parallel_branch_depth(3)
            .with_parallel_branch_warmup(16);
        let rep_unsat = par_unsat.check_consistency_report();
        assert_eq!(rep_unsat.verdict, Consistency::Inconsistent);
        let par_unsat_ms = t3.elapsed().as_secs_f64() * 1e3;

        println!(
            "  Hard Non-Horn SAT   ({leaves} leaves): seq {seq_sat_ms:.2} ms -> par {par_sat_ms:.2} ms ({:.2}x speedup, {} splits)\n  Hard Non-Horn UNSAT ({leaves} leaves): seq {seq_unsat_ms:.2} ms -> par {par_unsat_ms:.2} ms ({:.2}x speedup, {} splits)",
            seq_sat_ms / par_sat_ms.max(1e-6),
            rep_sat.search_profile.parallel_branch_splits,
            seq_unsat_ms / par_unsat_ms.max(1e-6),
            rep_unsat.search_profile.parallel_branch_splits,
        );
    }
}

fn main() {
    bench_4a_incremental_tbox();
    bench_4b_csr_sparql_and_hash_joins();
    bench_4c_parallel_tableau();
}
