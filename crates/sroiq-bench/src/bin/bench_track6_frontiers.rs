//! Track 6 Frontier Benchmark Driver:
//!
//! 1. **6A — Non-Horn TBox & ORE 2015 Outlier Acceleration**:
//!    Measures compile + classify / consistency latencies on ORE 2015 outlier
//!    ontologies (`ore_ont_14883.owl`, `ore_ont_1066.owl`, `ore_ont_9724.owl`
//!    when passed on the command line or via `SROIQ_ORE_DIR`), real GALEN, and
//!    UOBM-DL-1 (cold & warm).
//! 2. **6B — Complete Kernel-Replayed Lean 4 Certificate Coverage**:
//!    Measures export latency (µs) and certificate byte size for zero-`sorry`,
//!    zero-custom-`axiom` Lean 4 proof replay covering qualified `AtMost(2)` /
//!    `AtLeast(3)` pigeonhole and forced-merge refutations, native dense `Rat`
//!    `xsd:decimal` facets, `xsd:boolean` complement/exhaustiveness, and
//!    `xsd:string` length (`omega`) & `OneOf` (`decide`) clashes.

use std::path::Path;
use std::time::{Duration, Instant};

use sroiq_io::ofn;
use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::certificates::{
    export_verified_class_assertion_lean4, export_verified_inconsistency_lean4,
};
use sroiq_tableau::services::ReasonerSession;

fn median_us(mut samples: Vec<Duration>) -> f64 {
    samples.sort();
    let mid = samples.len() / 2;
    if samples.len().is_multiple_of(2) {
        (samples[mid - 1].as_secs_f64() + samples[mid].as_secs_f64()) * 500_000.0
    } else {
        samples[mid].as_secs_f64() * 1_000_000.0
    }
}

fn load_ontology(path: &Path) -> Ontology {
    let text = std::fs::read_to_string(path).expect("read ontology");
    let trimmed = text.trim_start();
    if trimmed.starts_with("<?xml") || trimmed.starts_with("<Ontology") || trimmed.starts_with("<rdf:RDF") {
        if let Ok(ont) = sroiq_io::xml::parse_owlxml(&text) {
            return ont;
        }
        sroiq_io::rdf::parse_rdfxml(text.as_bytes()).expect("parse RDF/XML")
    } else {
        ofn::parse(&text).expect("parse OFN")
    }
}

fn bench_6a_tboxes(ore_dir: Option<&str>, galen_path: Option<&str>, uobm_path: &str) {
    println!("=== 6A: Non-Horn TBox & ORE 2015 Outlier Benchmarks (3-trial medians) ===");

    if let Some(dir) = ore_dir {
        let p14883 = Path::new(dir).join("ore_ont_14883.owl");
        if p14883.exists() {
            let parsed = load_ontology(&p14883);
            let mut comp = Vec::new();
            let mut cls = Vec::new();
            let mut subs = 0usize;
            for _ in 0..3 {
                let t0 = Instant::now();
                let sess = ReasonerSession::from_ontology(parsed.clone()).expect("compile 14883");
                comp.push(t0.elapsed());
                let t1 = Instant::now();
                let h = sess.classify().expect("classify 14883");
                cls.push(t1.elapsed());
                subs = h.direct_subsumptions.len();
            }
            let comp_ms = median_us(comp) / 1000.0;
            let cls_ms = median_us(cls) / 1000.0;
            println!(
                "  6A_ore_14883_compile_ms={comp_ms:.2} 6A_ore_14883_classify_ms={cls_ms:.2} total_ms={:.2} direct_subs={subs}",
                comp_ms + cls_ms
            );
        }

        let p1066 = Path::new(dir).join("ore_ont_1066.owl");
        if p1066.exists() {
            let parsed = load_ontology(&p1066);
            let mut comp = Vec::new();
            let mut cons = Vec::new();
            let mut verdict = sroiq_tableau::Consistency::Unknown;
            for _ in 0..3 {
                let t0 = Instant::now();
                let sess = ReasonerSession::from_ontology(parsed.clone()).expect("compile 1066");
                comp.push(t0.elapsed());
                let t1 = Instant::now();
                verdict = sess.check_consistency_report().verdict;
                cons.push(t1.elapsed());
            }
            let comp_ms = median_us(comp) / 1000.0;
            let cons_ms = median_us(cons) / 1000.0;
            println!(
                "  6A_ore_1066_compile_ms={comp_ms:.2} 6A_ore_1066_consistency_ms={cons_ms:.2} total_ms={:.2} verdict={verdict:?}",
                comp_ms + cons_ms
            );
        }

        let p9724 = Path::new(dir).join("ore_ont_9724.owl");
        if p9724.exists() {
            let parsed = load_ontology(&p9724);
            let mut comp = Vec::new();
            let mut cls = Vec::new();
            let mut subs = 0usize;
            for _ in 0..3 {
                let t0 = Instant::now();
                let sess = ReasonerSession::from_ontology(parsed.clone()).expect("compile 9724");
                comp.push(t0.elapsed());
                let t1 = Instant::now();
                let h = sess.classify().expect("classify 9724");
                cls.push(t1.elapsed());
                subs = h.direct_subsumptions.len();
            }
            let comp_ms = median_us(comp) / 1000.0;
            let cls_ms = median_us(cls) / 1000.0;
            println!(
                "  6A_ore_9724_compile_ms={comp_ms:.2} 6A_ore_9724_classify_ms={cls_ms:.2} total_ms={:.2} direct_subs={subs}",
                comp_ms + cls_ms
            );
        }
    }

    if let Some(path) = galen_path
        && Path::new(path).exists()
    {
        let parsed = load_ontology(Path::new(path));
        let mut comp = Vec::new();
        let mut cls = Vec::new();
        let mut subs = 0usize;
        for _ in 0..3 {
            let t0 = Instant::now();
            let sess = ReasonerSession::from_ontology(parsed.clone()).expect("compile GALEN");
            comp.push(t0.elapsed());
            let t1 = Instant::now();
            let h = sess.classify().expect("classify GALEN");
            cls.push(t1.elapsed());
            subs = h.direct_subsumptions.len();
        }
        let comp_ms = median_us(comp) / 1000.0;
        let cls_ms = median_us(cls) / 1000.0;
        println!(
            "  6A_galen_compile_ms={comp_ms:.2} 6A_galen_classify_ms={cls_ms:.2} total_ms={:.2} direct_subs={subs}",
            comp_ms + cls_ms
        );
    }

    if Path::new(uobm_path).exists() {
        let parsed = load_ontology(Path::new(uobm_path));
        let mut comp = Vec::new();
        let mut cls_cold = Vec::new();
        let mut cls_warm = Vec::new();
        let mut subs = 0usize;
        for _ in 0..3 {
            let t0 = Instant::now();
            let sess = ReasonerSession::from_ontology(parsed.clone()).expect("compile UOBM");
            comp.push(t0.elapsed());
            let t1 = Instant::now();
            let h = sess.classify().expect("classify UOBM cold");
            cls_cold.push(t1.elapsed());
            subs = h.direct_subsumptions.len();
            let t2 = Instant::now();
            let _ = sess.classify().expect("classify UOBM warm");
            cls_warm.push(t2.elapsed());
        }
        let comp_ms = median_us(comp) / 1000.0;
        let cold_ms = median_us(cls_cold) / 1000.0;
        let warm_us = median_us(cls_warm);
        println!(
            "  6A_uobm_dl_1_compile_ms={comp_ms:.2} 6A_uobm_dl_1_cold_classify_ms={cold_ms:.2} warm_us={warm_us:.1} direct_subs={subs}"
        );
    }
}

fn bench_6b_complete_kernel_certs() {
    println!("=== 6B: Complete Kernel-Replayed Lean 4 Certificates (5-trial medians) ===");

    // 1. AtMost(2) + AtLeast(3) pigeonhole
    let mut ont_pig = Ontology::new();
    let item = ont_pig.interner_mut().intern_concept("urn:b6:Item");
    let has_item = ont_pig.interner_mut().intern_role("urn:b6:hasItem");
    let box1 = ont_pig.interner_mut().intern_individual("urn:b6:box1");
    ont_pig.extend_axioms([
        Axiom::ClassAssertion(
            Concept::at_least(3, Role::Atomic(has_item), Concept::named(item)),
            box1,
        ),
        Axiom::ClassAssertion(
            Concept::at_most(2, Role::Atomic(has_item), Concept::named(item)),
            box1,
        ),
    ]);
    let mut t_pig = Vec::new();
    let mut pig_len = 0usize;
    for _ in 0..5 {
        let t0 = Instant::now();
        let lean = export_verified_inconsistency_lean4(&ont_pig, None, "at_most_2_pigeonhole")
            .expect("pig cert");
        t_pig.push(t0.elapsed());
        pig_len = lean.len();
    }

    // 2. AtMost(2) forced equality merge + Eq.subst
    let mut ont_m2 = Ontology::new();
    let slot = ont_m2.interner_mut().intern_concept("urn:b6:Slot");
    let gold = ont_m2.interner_mut().intern_concept("urn:b6:Gold");
    let val_c = ont_m2.interner_mut().intern_concept("urn:b6:Valuable");
    let holds = ont_m2.interner_mut().intern_role("urn:b6:holds");
    let bag = ont_m2.interner_mut().intern_individual("urn:b6:bag");
    let s1 = ont_m2.interner_mut().intern_individual("urn:b6:s1");
    let s2 = ont_m2.interner_mut().intern_individual("urn:b6:s2");
    let s3 = ont_m2.interner_mut().intern_individual("urn:b6:s3");
    ont_m2.add_axiom(Axiom::ClassAssertion(
        Concept::at_most(2, Role::Atomic(holds), Concept::named(slot)),
        bag,
    ));
    for s in [s1, s2, s3] {
        ont_m2.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(holds), bag, s));
        ont_m2.add_axiom(Axiom::ClassAssertion(Concept::named(slot), s));
    }
    ont_m2.extend_axioms([
        Axiom::DifferentIndividuals(vec![s1, s2]),
        Axiom::DifferentIndividuals(vec![s1, s3]),
        Axiom::ClassAssertion(Concept::named(gold), s2),
        Axiom::SubClassOf(Concept::named(gold), Concept::named(val_c)),
    ]);
    let mut t_m2 = Vec::new();
    let mut m2_len = 0usize;
    for _ in 0..5 {
        let t0 = Instant::now();
        let lean = export_verified_class_assertion_lean4(
            &ont_m2,
            s3,
            &Concept::named(val_c),
            None,
            "at_most_2_forced_merge_z",
        )
        .expect("m2 cert");
        t_m2.push(t0.elapsed());
        m2_len = lean.len();
    }

    // 3. Concrete `xsd:decimal` (`Rat`) dense facet contradiction
    let mut ont_dec = Ontology::new();
    let hi = ont_dec.interner_mut().intern_concept("urn:b6:Premium");
    let lo = ont_dec.interner_mut().intern_concept("urn:b6:Budget");
    let price = ont_dec.interner_mut().intern_data_property("urn:b6:price");
    let sku = ont_dec.interner_mut().intern_individual("urn:b6:sku");
    ont_dec.extend_axioms([
        Axiom::SubClassOf(
            Concept::named(hi),
            Concept::data_exists(
                price,
                DataRange::restriction(
                    Datatype::Decimal,
                    [(Facet::MinInclusive, Literal::typed("2.75", Datatype::Decimal))],
                ),
            ),
        ),
        Axiom::SubClassOf(
            Concept::named(lo),
            Concept::data_forall(
                price,
                DataRange::restriction(
                    Datatype::Decimal,
                    [(Facet::MaxInclusive, Literal::typed("2.50", Datatype::Decimal))],
                ),
            ),
        ),
        Axiom::ClassAssertion(Concept::named(hi), sku),
        Axiom::ClassAssertion(Concept::named(lo), sku),
    ]);
    let mut t_dec = Vec::new();
    let mut dec_len = 0usize;
    for _ in 0..5 {
        let t0 = Instant::now();
        let lean = export_verified_inconsistency_lean4(&ont_dec, None, "decimal_facet_rat_clash")
            .expect("dec cert");
        t_dec.push(t0.elapsed());
        dec_len = lean.len();
    }

    // 4. Concrete `xsd:boolean` complement clash
    let mut ont_bool = Ontology::new();
    let en = ont_bool.interner_mut().intern_concept("urn:b6:Enabled");
    let dis = ont_bool.interner_mut().intern_concept("urn:b6:Disabled");
    let flag = ont_bool.interner_mut().intern_data_property("urn:b6:active");
    let dev = ont_bool.interner_mut().intern_individual("urn:b6:dev");
    let only_true = DataRange::OneOf(vec![Literal::typed("true", Datatype::Boolean)]);
    ont_bool.extend_axioms([
        Axiom::SubClassOf(
            Concept::named(en),
            Concept::data_exists(flag, only_true.clone()),
        ),
        Axiom::SubClassOf(
            Concept::named(dis),
            Concept::data_forall(flag, DataRange::Complement(Box::new(only_true))),
        ),
        Axiom::ClassAssertion(Concept::named(en), dev),
        Axiom::ClassAssertion(Concept::named(dis), dev),
    ]);
    let mut t_bool = Vec::new();
    let mut bool_len = 0usize;
    for _ in 0..5 {
        let t0 = Instant::now();
        let lean = export_verified_inconsistency_lean4(&ont_bool, None, "boolean_complement_clash")
            .expect("bool cert");
        t_bool.push(t0.elapsed());
        bool_len = lean.len();
    }

    // 5. Concrete `xsd:string` length facet (`omega`) clash
    let mut ont_str_len = Ontology::new();
    let lc = ont_str_len.interner_mut().intern_concept("urn:b6:LongCode");
    let sc = ont_str_len.interner_mut().intern_concept("urn:b6:ShortCode");
    let code = ont_str_len.interner_mut().intern_data_property("urn:b6:code");
    let rec = ont_str_len.interner_mut().intern_individual("urn:b6:rec");
    let min5 = DataRange::restriction(
        Datatype::String,
        [(Facet::MinLength, Literal::int_literal("5"))],
    );
    let max3 = DataRange::restriction(
        Datatype::String,
        [(Facet::MaxLength, Literal::int_literal("3"))],
    );
    ont_str_len.extend_axioms([
        Axiom::SubClassOf(Concept::named(lc), Concept::data_exists(code, min5.clone())),
        Axiom::SubClassOf(Concept::named(sc), Concept::data_forall(code, max3)),
        Axiom::ClassAssertion(Concept::named(lc), rec),
        Axiom::ClassAssertion(Concept::named(sc), rec),
    ]);
    let mut t_str_len = Vec::new();
    let mut str_len_bytes = 0usize;
    for _ in 0..5 {
        let t0 = Instant::now();
        let lean = export_verified_inconsistency_lean4(&ont_str_len, None, "string_length_omega_clash")
            .expect("str len cert");
        t_str_len.push(t0.elapsed());
        str_len_bytes = lean.len();
    }

    // 6. Concrete `xsd:string` `OneOf` + `minLength` (`rcases` + `decide`) clash
    let mut ont_str_oneof = Ontology::new();
    let tag = ont_str_oneof.interner_mut().intern_data_property("urn:b6:tag");
    let doc = ont_str_oneof.interner_mut().intern_individual("urn:b6:doc");
    ont_str_oneof.extend_axioms([
        Axiom::ClassAssertion(
            Concept::data_exists(
                tag,
                DataRange::OneOf(vec![
                    Literal::typed("ok", Datatype::String),
                    Literal::typed("no", Datatype::String),
                ]),
            ),
            doc,
        ),
        Axiom::ClassAssertion(Concept::data_forall(tag, min5), doc),
    ]);
    let mut t_str_oneof = Vec::new();
    let mut str_oneof_bytes = 0usize;
    for _ in 0..5 {
        let t0 = Instant::now();
        let lean = export_verified_inconsistency_lean4(
            &ont_str_oneof,
            None,
            "string_oneof_length_clash",
        )
        .expect("str oneof cert");
        t_str_oneof.push(t0.elapsed());
        str_oneof_bytes = lean.len();
    }

    println!("  6B_atmost2_pigeonhole_lean4_us={:.1} bytes={pig_len}", median_us(t_pig));
    println!("  6B_atmost2_forced_merge_lean4_us={:.1} bytes={m2_len}", median_us(t_m2));
    println!("  6B_decimal_rat_facet_lean4_us={:.1} bytes={dec_len}", median_us(t_dec));
    println!("  6B_boolean_complement_lean4_us={:.1} bytes={bool_len}", median_us(t_bool));
    println!("  6B_string_length_omega_lean4_us={:.1} bytes={str_len_bytes}", median_us(t_str_len));
    println!("  6B_string_oneof_decide_lean4_us={:.1} bytes={str_oneof_bytes}", median_us(t_str_oneof));
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let env_ore = std::env::var("SROIQ_ORE_DIR").ok();
    let ore_dir = args.get(1).map(String::as_str).or(env_ore.as_deref());
    let galen_path = args.get(2).map(String::as_str).or(Some(
        "/Users/renzo/Projects/tesseraidb/.sroiq-deliverables/galen-broader-parity-2026-11-13/hermit-artifacts/galen.input.xml",
    ));
    let uobm_path = args
        .get(3)
        .map(String::as_str)
        .unwrap_or("corpus/lubm-uobm/uobm_dl_1.ofn");

    bench_6a_tboxes(ore_dir, galen_path, uobm_path);
    bench_6b_complete_kernel_certs();
}
