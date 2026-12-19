//! Release benchmark suite for Track 5 core engine frontiers:
//! - 5A: Kernel-replayed zero-`sorry`, zero-custom-axiom Lean 4 proof export
//!   (disjunctive modal subsumption, RBox chain+functional+range refutation,
//!   qualified `≤1` cardinality transport, and concrete `xsd:integer` facet
//!   `omega` clash) + typed LFSC export.
//! - 5B: Demand-driven lock-free `OnceLock` RBox Brzozowski DFAs + batched
//!   witness-local SHIF completion (real GALEN) + shared deterministic
//!   pre-branch ABox seed caching (`UOBM-DL-1`).
//! - 5C: Equality-rule-aware component-local `owl:sameAs` split (`Functional` +
//!   `HasKey` active) on a 100,000-individual graph vs cold re-saturation, plus
//!   SPARQL 1.1 `DESCRIBE`, multi-graph `NamedGraphDataset` (`GRAPH ?g`), and
//!   live incremental SPARQL 1.1 Update (`INSERT DATA` / `DELETE DATA`).

use std::path::Path;
use std::time::{Duration, Instant};

use sroiq_io::ofn;
use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology, Role, SubRoleExpression};
use sroiq_tableau::certificates::{
    export_proof_lfsc, export_verified_class_assertion_lean4,
    export_verified_inconsistency_lean4, export_verified_proof_lean4,
    export_verified_subsumption_lean4,
};
use sroiq_tableau::rl::RlProgram;
use sroiq_tableau::services::{
    DatasetSparqlResult, NamedGraphDataset, ReasonerSession, explain_inconsistency,
};

fn median_us(mut samples: Vec<Duration>) -> f64 {
    samples.sort();
    samples[samples.len() / 2].as_secs_f64() * 1_000_000.0
}

fn bench_5a_kernel_lean4_certs() {
    println!("=== 5A: Kernel-Replayed Lean 4 Proof Certificate Export ===");

    // 1. Disjunctive modal subsumption (`rcases` + existential Skolem witness)
    let mut ont_modal = Ontology::new();
    let a = ont_modal.interner_mut().intern_concept("urn:b5:A");
    let b = ont_modal.interner_mut().intern_concept("urn:b5:B");
    let c = ont_modal.interner_mut().intern_concept("urn:b5:C");
    let d = ont_modal.interner_mut().intern_concept("urn:b5:D");
    let r = ont_modal.interner_mut().intern_role("urn:b5:r");
    ont_modal.extend_axioms([
        Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(
                Role::Atomic(r),
                Concept::or([Concept::named(b), Concept::named(c)]),
            ),
        ),
        Axiom::SubClassOf(Concept::named(b), Concept::named(d)),
        Axiom::SubClassOf(Concept::named(c), Concept::named(d)),
    ]);
    let mut t_modal = Vec::new();
    let mut modal_len = 0usize;
    for _ in 0..5 {
        let t0 = Instant::now();
        let lean = export_verified_subsumption_lean4(
            &ont_modal,
            &Concept::named(a),
            &Concept::exists(Role::Atomic(r), Concept::named(d)),
            None,
            "modal_disj_sub",
        )
        .expect("modal cert");
        t_modal.push(t0.elapsed());
        modal_len = lean.len();
    }

    // 2. RBox chain + functional + range + disjointness via `export_verified_proof_lean4` + LFSC
    let mut ont_rbox = Ontology::new();
    let p = ont_rbox.interner_mut().intern_concept("urn:b5:P");
    let q = ont_rbox.interner_mut().intern_concept("urn:b5:Q");
    let r1 = ont_rbox.interner_mut().intern_role("urn:b5:r1");
    let r2 = ont_rbox.interner_mut().intern_role("urn:b5:r2");
    let ch = ont_rbox.interner_mut().intern_role("urn:b5:ch");
    let x = ont_rbox.interner_mut().intern_individual("urn:b5:x");
    let y1 = ont_rbox.interner_mut().intern_individual("urn:b5:y1");
    let y2 = ont_rbox.interner_mut().intern_individual("urn:b5:y2");
    let z = ont_rbox.interner_mut().intern_individual("urn:b5:z");
    ont_rbox.extend_axioms([
        Axiom::FunctionalObjectProperty(Role::Atomic(r1)),
        Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![Role::Atomic(r1), Role::Atomic(r2)]),
            Role::Atomic(ch),
        ),
        Axiom::ObjectPropertyRange(Role::Atomic(ch), Concept::named(p)),
        Axiom::DisjointClasses(vec![Concept::named(p), Concept::named(q)]),
        Axiom::ObjectPropertyAssertion(Role::Atomic(r1), x, y1),
        Axiom::ObjectPropertyAssertion(Role::Atomic(r1), x, y2),
        Axiom::ObjectPropertyAssertion(Role::Atomic(r2), y2, z),
        Axiom::ClassAssertion(Concept::named(q), z),
    ]);
    let proof = explain_inconsistency(&ont_rbox)
        .expect("explain")
        .expect("inconsistent proof");
    let mut t_rbox = Vec::new();
    let mut t_lfsc = Vec::new();
    let mut rbox_len = 0usize;
    let mut lfsc_len = 0usize;
    for _ in 0..5 {
        let t0 = Instant::now();
        let lean = export_verified_proof_lean4(&proof, "chain_func_eq_clash").expect("rbox cert");
        t_rbox.push(t0.elapsed());
        rbox_len = lean.len();

        let t1 = Instant::now();
        let lfsc = export_proof_lfsc(&proof, "chain_func_eq_clash");
        t_lfsc.push(t1.elapsed());
        lfsc_len = lfsc.len();
    }

    // 3. Qualified `AtMost(1)` class assertion
    let mut ont_card = Ontology::new();
    let c_p = ont_card.interner_mut().intern_concept("urn:b5:Parent");
    let c_ch = ont_card.interner_mut().intern_concept("urn:b5:Child");
    let c_z = ont_card.interner_mut().intern_concept("urn:b5:Target");
    let r_has = ont_card.interner_mut().intern_role("urn:b5:hasChild");
    let a0 = ont_card.interner_mut().intern_individual("urn:b5:a");
    let b1 = ont_card.interner_mut().intern_individual("urn:b5:b1");
    let b2 = ont_card.interner_mut().intern_individual("urn:b5:b2");
    ont_card.extend_axioms([
        Axiom::SubClassOf(
            Concept::named(c_p),
            Concept::at_most(1, Role::Atomic(r_has), Concept::named(c_ch)),
        ),
        Axiom::ClassAssertion(Concept::named(c_p), a0),
        Axiom::ObjectPropertyAssertion(Role::Atomic(r_has), a0, b1),
        Axiom::ObjectPropertyAssertion(Role::Atomic(r_has), a0, b2),
        Axiom::ClassAssertion(Concept::named(c_ch), b1),
        Axiom::ClassAssertion(Concept::named(c_ch), b2),
        Axiom::ClassAssertion(Concept::named(c_z), b1),
    ]);
    let mut t_card = Vec::new();
    let mut card_len = 0usize;
    for _ in 0..5 {
        let t0 = Instant::now();
        let lean = export_verified_class_assertion_lean4(
            &ont_card,
            b2,
            &Concept::named(c_z),
            None,
            "at_most_one_entails_z",
        )
        .expect("card cert");
        t_card.push(t0.elapsed());
        card_len = lean.len();
    }

    // 4. Concrete `xsd:integer` facet contradiction (`omega`)
    let mut ont_int = Ontology::new();
    let dp_age = ont_int.interner_mut().intern_data_property("urn:b5:age");
    let adult = ont_int.interner_mut().intern_concept("urn:b5:Adult");
    let minor = ont_int.interner_mut().intern_concept("urn:b5:Minor");
    let pat = ont_int.interner_mut().intern_individual("urn:b5:pat");
    let ge_18 = DataRange::restriction(
        Datatype::Integer,
        [(Facet::MinInclusive, Literal::typed("18", Datatype::Integer))],
    );
    let lt_18 = DataRange::restriction(
        Datatype::Integer,
        [(Facet::MaxExclusive, Literal::typed("18", Datatype::Integer))],
    );
    ont_int.extend_axioms([
        Axiom::SubClassOf(
            Concept::named(adult),
            Concept::data_exists(dp_age, ge_18),
        ),
        Axiom::SubClassOf(
            Concept::named(minor),
            Concept::data_forall(dp_age, lt_18),
        ),
        Axiom::ClassAssertion(Concept::named(adult), pat),
        Axiom::ClassAssertion(Concept::named(minor), pat),
    ]);
    let mut t_int = Vec::new();
    let mut int_len = 0usize;
    for _ in 0..5 {
        let t0 = Instant::now();
        let lean = export_verified_inconsistency_lean4(&ont_int, None, "adult_minor_facet_clash")
            .expect("int cert");
        t_int.push(t0.elapsed());
        int_len = lean.len();
    }

    println!(
        "  5A_modal_disj_lean4_us={:.1} bytes={modal_len}",
        median_us(t_modal)
    );
    println!(
        "  5A_rbox_chain_func_lean4_us={:.1} bytes={rbox_len}",
        median_us(t_rbox)
    );
    println!(
        "  5A_rbox_typed_lfsc_us={:.1} bytes={lfsc_len}",
        median_us(t_lfsc)
    );
    println!(
        "  5A_at_most_one_lean4_us={:.1} bytes={card_len}",
        median_us(t_card)
    );
    println!(
        "  5A_integer_facet_omega_lean4_us={:.1} bytes={int_len}",
        median_us(t_int)
    );
}

fn bench_5b_galen_and_uobm(galen_path: Option<&str>, uobm_path: &str) {
    println!("=== 5B: Real GALEN & UOBM-DL-1 Cold Compile + Classify (3-trial medians) ===");

    if let Some(path) = galen_path
        && Path::new(path).exists()
    {
        let text = std::fs::read_to_string(path).expect("read GALEN");
        let parsed = sroiq_io::xml::parse_owlxml(&text).expect("parse GALEN OWL/XML");
        let mut comp_samples = Vec::new();
        let mut cls_samples = Vec::new();
        let mut subs = 0usize;
        for _ in 0..3 {
            let t0 = Instant::now();
            let sess = ReasonerSession::from_ontology(parsed.clone()).expect("compile GALEN");
            comp_samples.push(t0.elapsed());
            let t1 = Instant::now();
            let h = sess.classify().expect("classify GALEN");
            cls_samples.push(t1.elapsed());
            subs = h.direct_subsumptions.len();
        }
        let comp_ms = median_us(comp_samples) / 1000.0;
        let cls_ms = median_us(cls_samples) / 1000.0;
        println!(
            "  5B_galen_compile_ms={comp_ms:.2} 5B_galen_classify_ms={cls_ms:.2} total_ms={:.2} direct_subs={subs}",
            comp_ms + cls_ms
        );
    } else {
        println!("  5B_galen=skipped (path not found)");
    }

    if Path::new(uobm_path).exists() {
        let text = std::fs::read_to_string(uobm_path).expect("read UOBM-DL-1");
        let parsed = ofn::parse(&text).expect("parse UOBM-DL-1 OFN");
        let mut comp_samples = Vec::new();
        let mut cls_samples = Vec::new();
        let mut subs = 0usize;
        for _ in 0..3 {
            let t0 = Instant::now();
            let sess = ReasonerSession::from_ontology(parsed.clone()).expect("compile UOBM");
            comp_samples.push(t0.elapsed());
            let t1 = Instant::now();
            let h = sess.classify().expect("classify UOBM");
            cls_samples.push(t1.elapsed());
            subs = h.direct_subsumptions.len();
        }
        let comp_ms = median_us(comp_samples) / 1000.0;
        let cls_ms = median_us(cls_samples) / 1000.0;
        println!(
            "  5B_uobm_dl_1_compile_ms={comp_ms:.2} 5B_uobm_dl_1_classify_ms={cls_ms:.2} total_ms={:.2} direct_subs={subs}",
            comp_ms + cls_ms
        );
    } else {
        println!("  5B_uobm_dl_1=skipped (path not found)");
    }
}

fn bench_5c_rule_aware_split_and_sparql() {
    println!("=== 5C: 100k-Node Equality-Rule-Aware Local Split & SPARQL 1.1 ===");

    let n_inds = 100_000usize;
    let mut ont = Ontology::new();
    let keyed = ont.interner_mut().intern_concept("http://example.org/Keyed");
    let vip = ont.interner_mut().intern_concept("http://example.org/Vip");
    let func_r = ont.interner_mut().intern_role("http://example.org/hasOwner");
    let key_r = ont.interner_mut().intern_role("http://example.org/hasKeyObj");
    ont.extend_axioms([
        Axiom::FunctionalObjectProperty(Role::Atomic(func_r)),
        Axiom::HasKey(Concept::named(keyed), vec![Role::Atomic(key_r)], vec![]),
    ]);
    let mut inds = Vec::with_capacity(n_inds);
    for i in 0..n_inds {
        let ind = ont
            .interner_mut()
            .intern_individual(&format!("http://example.org/n{i}"));
        inds.push(ind);
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(keyed), ind));
    }
    let e01 = Axiom::ObjectPropertyAssertion(Role::Atomic(func_r), inds[0], inds[1]);
    let e02 = Axiom::ObjectPropertyAssertion(Role::Atomic(func_r), inds[0], inds[2]);
    let e03 = Axiom::ObjectPropertyAssertion(Role::Atomic(func_r), inds[0], inds[3]);
    ont.extend_axioms([
        e01,
        e02,
        e03.clone(),
        Axiom::ClassAssertion(Concept::named(vip), inds[1]),
    ]);

    // Cold full saturation baseline (3 trials)
    let mut cold_samples = Vec::new();
    for _ in 0..3 {
        let t0 = Instant::now();
        let mut p = RlProgram::from_ontology(&ont).expect("rl build");
        p.saturate();
        cold_samples.push(t0.elapsed());
    }
    let cold_us = median_us(cold_samples);

    // Local equality-rule-aware split & re-merge (5 trials)
    let mut prog = RlProgram::from_ontology(&ont).expect("rl build");
    prog.saturate();
    let mut split_samples = Vec::new();
    let mut merge_samples = Vec::new();
    for _ in 0..5 {
        let t0 = Instant::now();
        let out = prog.apply_delta(&[], std::slice::from_ref(&e03));
        split_samples.push(t0.elapsed());
        assert!(!prog.are_same_individual(inds[1], inds[3]));
        assert!(prog.are_same_individual(inds[1], inds[2]));
        assert!(out.overdeleted_class <= 16);

        let t1 = Instant::now();
        let _ = prog.apply_delta(std::slice::from_ref(&e03), &[]);
        merge_samples.push(t1.elapsed());
        assert!(prog.are_same_individual(inds[1], inds[3]));
    }
    let split_us = median_us(split_samples);
    let merge_us = median_us(merge_samples);
    println!(
        "  5C_100k_cold_resat_ms={:.2} 5C_100k_rule_aware_local_split_us={split_us:.1} speedup={:.0}x 5C_100k_remerge_us={merge_us:.1}",
        cold_us / 1000.0,
        cold_us / split_us.max(0.1)
    );

    // SPARQL 1.1 DESCRIBE, multi-graph GRAPH ?g, and live incremental SPARQL Update
    let mut g1 = Ontology::new();
    let person = g1.interner_mut().intern_concept("http://example.org/Person");
    let student = g1.interner_mut().intern_concept("http://example.org/Student");
    let parent = g1.interner_mut().intern_role("http://example.org/hasParent");
    let anc = g1.interner_mut().intern_role("http://example.org/hasAncestor");
    g1.extend_axioms([
        Axiom::SubClassOf(Concept::named(student), Concept::named(person)),
        Axiom::SubObjectPropertyOf(SubRoleExpression::Role(Role::Atomic(parent)), Role::Atomic(anc)),
        Axiom::TransitiveObjectProperty(Role::Atomic(anc)),
    ]);
    let mut g1_inds = Vec::with_capacity(500);
    for i in 0..500 {
        let ind = g1
            .interner_mut()
            .intern_individual(&format!("http://example.org/p{i}"));
        g1_inds.push(ind);
        g1.add_axiom(Axiom::ClassAssertion(Concept::named(student), ind));
    }
    g1.add_axiom(Axiom::ObjectPropertyAssertion(
        Role::Atomic(parent),
        g1_inds[0],
        g1_inds[1],
    ));
    g1.add_axiom(Axiom::ObjectPropertyAssertion(
        Role::Atomic(parent),
        g1_inds[1],
        g1_inds[2],
    ));

    let mut sess = ReasonerSession::from_ontology(g1.clone()).expect("session");
    let _ = sess.realize().expect("warm");
    let _ = sess.classify().expect("warm");
    let mut desc_samples = Vec::new();
    let mut desc_triples = 0usize;
    for _ in 0..5 {
        let t0 = Instant::now();
        let cbd = sess
            .query_sparql_describe("PREFIX ex: <http://example.org/> DESCRIBE ex:p0")
            .expect("describe");
        desc_samples.push(t0.elapsed());
        desc_triples = cbd.len();
    }

    let mut upd_ins_samples = Vec::new();
    let mut upd_del_samples = Vec::new();
    for i in 0..5 {
        let ins_q = format!(
            "PREFIX ex: <http://example.org/> INSERT DATA {{ ex:live{i} a ex:Student . ex:live{i} ex:hasParent ex:p0 . }}"
        );
        let del_q = format!(
            "PREFIX ex: <http://example.org/> DELETE DATA {{ ex:live{i} a ex:Student . ex:live{i} ex:hasParent ex:p0 . }}"
        );
        let t0 = Instant::now();
        let _ = sess.apply_sparql_update(&ins_q).expect("insert");
        upd_ins_samples.push(t0.elapsed());
        let t1 = Instant::now();
        let _ = sess.apply_sparql_update(&del_q).expect("delete");
        upd_del_samples.push(t1.elapsed());
    }

    // NamedGraphDataset cross-graph join
    let mut g2 = Ontology::new();
    let dept = g2.interner_mut().intern_individual("http://example.org/dept0");
    let mem = g2.interner_mut().intern_role("http://example.org/memberOf");
    for i in 0..500 {
        let ind = g2
            .interner_mut()
            .intern_individual(&format!("http://example.org/p{i}"));
        g2.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(mem), ind, dept));
    }
    let dataset = NamedGraphDataset::new(ReasonerSession::from_ontology(Ontology::new()).unwrap())
        .with_named_graph("http://example.org/g/people", ReasonerSession::from_ontology(g1).unwrap())
        .with_named_graph("http://example.org/g/orgs", ReasonerSession::from_ontology(g2).unwrap());
    let _ = dataset.named_graph("http://example.org/g/people").unwrap().realize();
    let _ = dataset.named_graph("http://example.org/g/orgs").unwrap().realize();
    let mut graph_samples = Vec::new();
    let mut graph_rows = 0usize;
    for _ in 0..5 {
        let t0 = Instant::now();
        let res = dataset
            .query_sparql(
                "PREFIX ex: <http://example.org/> SELECT ?p ?d WHERE { GRAPH <http://example.org/g/people> { ?p a ex:Person } GRAPH <http://example.org/g/orgs> { ?p ex:memberOf ?d } }",
            )
            .expect("dataset query");
        graph_samples.push(t0.elapsed());
        if let DatasetSparqlResult::Solutions { rows, .. } = res {
            graph_rows = rows.len();
        }
    }

    println!(
        "  5C_sparql_describe_us={:.1} triples={desc_triples}",
        median_us(desc_samples)
    );
    println!(
        "  5C_sparql_update_insert_us={:.1} 5C_sparql_update_delete_us={:.1}",
        median_us(upd_ins_samples),
        median_us(upd_del_samples)
    );
    println!(
        "  5C_sparql_named_graph_join_us={:.1} rows={graph_rows}",
        median_us(graph_samples)
    );
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let galen_path = args.get(1).map(String::as_str).or(Some(
        "/Users/renzo/Projects/tesseraidb/.sroiq-deliverables/galen-broader-parity-2026-11-13/hermit-artifacts/galen.input.xml",
    ));
    let uobm_path = args
        .get(2)
        .map(String::as_str)
        .unwrap_or("sroiq/corpus/lubm-uobm/uobm_dl_1.ofn");

    bench_5a_kernel_lean4_certs();
    bench_5b_galen_and_uobm(galen_path, uobm_path);
    bench_5c_rule_aware_split_and_sparql();
}
