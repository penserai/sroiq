//! Track 7 Frontier Benchmark Driver:
//!
//! 1. **7A — Realization & Component-Orbit Outlier Acceleration**:
//!    Measures compile + classify + realize latencies on ORE 2015 realization
//!    outliers (`ore_ont_5205.owl`, `ore_ont_4780.owl`, `ore_ont_10481.owl`,
//!    `ore_ont_8359.owl`, `ore_ont_12084.owl` when passed via `SROIQ_ORE_DIR`).
//! 2. **7B — Complete Kernel-Replayed Lean 4 Certificate Coverage**:
//!    Measures 5-trial median export latency (µs) and certificate byte size for
//!    zero-`sorry`, zero-custom-`axiom` Lean 4 proof replay covering:
//!    - Arbitrary-`k` (`k > 6`) `List.Nodup` `AtMost(10)` + `AtLeast(11)`
//!    - Arbitrary-`k` `List.Nodup` `AtMost(8)` + `AtLeast(12)` with RBox/TBox lifting
//!    - Explicit 8-individual distinct clique against `AtMost(7)`
//!    - Zoned `xsd:dateTimeStamp` timezone-conversion clash (`omega`)
//!    - IEEE 754 `xsd:double` discrete adjacent open-interval clash (`omega`)
//!    - `xsd:string` `Facet::Pattern` compiled DFA + `OneOf` (`decide`)
//!    - `xsd:string` disjoint `Facet::Pattern` product-DFA invariant (`[a-z]+` ∩ `[0-9]+` = ∅)
//!    - `xsd:string` bounded `Facet::Pattern` + `minLength` length-bound induction

use std::path::Path;
use std::time::{Duration, Instant};

use sroiq_io::ofn;
use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology, Role, SubRoleExpression};
use sroiq_tableau::certificates::export_verified_inconsistency_lean4;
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
    if trimmed.starts_with("<?xml")
        || trimmed.starts_with("<Ontology")
        || trimmed.starts_with("<rdf:RDF")
    {
        if let Ok(ont) = sroiq_io::xml::parse_owlxml(&text) {
            return ont;
        }
        sroiq_io::rdf::parse_rdfxml(text.as_bytes()).expect("parse RDF/XML")
    } else {
        ofn::parse(&text).expect("parse OFN")
    }
}

fn bench_7a_realization(ore_dir: Option<&str>) {
    println!("=== 7A: ORE 2015 Realization & Component-Orbit Benchmarks (3-trial medians) ===");
    let Some(dir) = ore_dir else {
        println!("(pass SROIQ_ORE_DIR to benchmark ORE 2015 realization outliers)");
        return;
    };
    for fname in [
        "ore_ont_5205.owl",
        "ore_ont_4780.owl",
        "ore_ont_10481.owl",
        "ore_ont_8359.owl",
        "ore_ont_12084.owl",
    ] {
        let p = Path::new(dir).join(fname);
        if !p.exists() {
            continue;
        }
        let parsed = load_ontology(&p);
        let mut comp = Vec::new();
        let mut real_only = Vec::new();
        let mut total_cls_real = Vec::new();
        let mut direct_count = 0usize;
        for _ in 0..3 {
            let t0 = Instant::now();
            let s1 = ReasonerSession::from_ontology(parsed.clone()).expect("compile");
            comp.push(t0.elapsed());
            let t1 = Instant::now();
            let r1 = s1.realize().expect("realize standalone");
            real_only.push(t1.elapsed());
            direct_count = r1.assertions.len();

            let t2 = Instant::now();
            let s2 = ReasonerSession::from_ontology(parsed.clone()).expect("compile");
            let _ = s2.classify().expect("classify");
            let _ = s2.realize().expect("realize post-classify");
            total_cls_real.push(t2.elapsed());
        }
        println!(
            "  {fname}: compile={:.2}ms standalone_realize={:.2}ms compile+classify+realize={:.2}ms (direct={direct_count})",
            median_us(comp) / 1_000.0,
            median_us(real_only) / 1_000.0,
            median_us(total_cls_real) / 1_000.0,
        );
    }
}

fn time_cert(name: &str, f: impl Fn() -> String) {
    let mut times = Vec::with_capacity(5);
    let mut bytes = 0usize;
    for _ in 0..5 {
        let t0 = Instant::now();
        let lean = f();
        times.push(t0.elapsed());
        bytes = lean.len();
    }
    println!(
        "  {name}: {:.1} µs median ({bytes} B)",
        median_us(times)
    );
}

fn bench_7b_certificates() {
    println!("\n=== 7B: Arbitrary-k, Temporal, IEEE-754 & Regex DFA Lean 4 Certificates (5-trial medians) ===");

    // 1. AtMost(10) + AtLeast(11) List.Nodup
    let mut ont_k10 = Ontology::new();
    let has_part = ont_k10.interner_mut().intern_role("http://ex.org/hasPart");
    let part = ont_k10.interner_mut().intern_concept("http://ex.org/Part");
    let over = ont_k10
        .interner_mut()
        .intern_concept("http://ex.org/Overloaded");
    let dev = ont_k10
        .interner_mut()
        .intern_individual("http://ex.org/dev1");
    ont_k10.add_axiom(Axiom::ClassAssertion(Concept::named(over), dev));
    ont_k10.add_axiom(Axiom::SubClassOf(
        Concept::named(over),
        Concept::AtLeast(11, Role::Atomic(has_part), Box::new(Concept::named(part))),
    ));
    ont_k10.add_axiom(Axiom::SubClassOf(
        Concept::named(over),
        Concept::AtMost(10, Role::Atomic(has_part), Box::new(Concept::named(part))),
    ));
    time_cert("at_most_10_list_nodup", || {
        export_verified_inconsistency_lean4(&ont_k10, None, "at_most_10_list_nodup").unwrap()
    });

    // 2. AtMost(8) + AtLeast(12) lifted
    let mut ont_k8 = Ontology::new();
    let r_sub = ont_k8.interner_mut().intern_role("http://ex.org/hasCore");
    let r_sup = ont_k8.interner_mut().intern_role("http://ex.org/hasUnit");
    let c_sub = ont_k8.interner_mut().intern_concept("http://ex.org/Core");
    let c_sup = ont_k8.interner_mut().intern_concept("http://ex.org/Unit");
    let node = ont_k8
        .interner_mut()
        .intern_individual("http://ex.org/node1");
    ont_k8.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Role(Role::Atomic(r_sub)),
        Role::Atomic(r_sup),
    ));
    ont_k8.add_axiom(Axiom::SubClassOf(Concept::named(c_sub), Concept::named(c_sup)));
    ont_k8.add_axiom(Axiom::ClassAssertion(
        Concept::AtLeast(12, Role::Atomic(r_sub), Box::new(Concept::named(c_sub))),
        node,
    ));
    ont_k8.add_axiom(Axiom::ClassAssertion(
        Concept::AtMost(8, Role::Atomic(r_sup), Box::new(Concept::named(c_sup))),
        node,
    ));
    time_cert("at_most_8_lifted_nodup", || {
        export_verified_inconsistency_lean4(&ont_k8, None, "at_most_8_lifted_nodup").unwrap()
    });

    // 3. Explicit 8-clique vs AtMost(7)
    let mut ont_k7 = Ontology::new();
    let r_link = ont_k7.interner_mut().intern_role("http://ex.org/links");
    let item = ont_k7.interner_mut().intern_concept("http://ex.org/Item");
    let hub = ont_k7
        .interner_mut()
        .intern_individual("http://ex.org/hub");
    let mut members = Vec::new();
    for idx in 0..8 {
        let m = ont_k7
            .interner_mut()
            .intern_individual(&format!("http://ex.org/m{idx}"));
        ont_k7.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r_link), hub, m));
        ont_k7.add_axiom(Axiom::ClassAssertion(Concept::named(item), m));
        members.push(m);
    }
    ont_k7.add_axiom(Axiom::DifferentIndividuals(members));
    ont_k7.add_axiom(Axiom::ClassAssertion(
        Concept::AtMost(7, Role::Atomic(r_link), Box::new(Concept::named(item))),
        hub,
    ));
    time_cert("at_most_7_explicit_clique", || {
        export_verified_inconsistency_lean4(&ont_k7, None, "at_most_7_explicit_clique").unwrap()
    });

    // 4. xsd:dateTimeStamp TZ clash
    let mut ont_dt = Ontology::new();
    let ts_dp = ont_dt
        .interner_mut()
        .intern_data_property("http://ex.org/createdAt");
    let ev = ont_dt
        .interner_mut()
        .intern_individual("http://ex.org/ev1");
    ont_dt.add_axiom(Axiom::DataPropertyRange(
        ts_dp,
        DataRange::Restriction {
            base: Datatype::DateTimeStamp,
            facets: vec![(
                Facet::MinInclusive,
                Literal::typed("2026-06-01T11:00:00Z", Datatype::DateTimeStamp),
            )],
        },
    ));
    ont_dt.add_axiom(Axiom::DataPropertyAssertion(
        ts_dp,
        ev,
        Literal::typed("2026-06-01T12:00:00+02:00", Datatype::DateTimeStamp),
    ));
    time_cert("datetime_tz_omega_clash", || {
        export_verified_inconsistency_lean4(&ont_dt, None, "datetime_tz_omega_clash").unwrap()
    });

    // 5. IEEE 754 xsd:double discrete adjacent open-interval clash
    let mut ont_dbl = Ontology::new();
    let dbl_dp = ont_dbl
        .interner_mut()
        .intern_data_property("http://ex.org/score");
    let s1 = ont_dbl
        .interner_mut()
        .intern_individual("http://ex.org/s1");
    let next_up = f64::from_bits(1.0_f64.to_bits() + 1).to_string();
    ont_dbl.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(
            dbl_dp,
            DataRange::Restriction {
                base: Datatype::Double,
                facets: vec![
                    (Facet::MinExclusive, Literal::typed("1.0", Datatype::Double)),
                    (Facet::MaxExclusive, Literal::typed(next_up, Datatype::Double)),
                ],
            },
        ),
        s1,
    ));
    time_cert("double_discrete_gap_clash", || {
        export_verified_inconsistency_lean4(&ont_dbl, None, "double_discrete_gap_clash").unwrap()
    });

    // 6. xsd:string Pattern + OneOf
    let mut ont_pat1 = Ontology::new();
    let code_dp = ont_pat1
        .interner_mut()
        .intern_data_property("http://ex.org/code");
    let p1 = ont_pat1
        .interner_mut()
        .intern_individual("http://ex.org/p1");
    ont_pat1.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(
            code_dp,
            DataRange::Intersection(vec![
                DataRange::Restriction {
                    base: Datatype::String,
                    facets: vec![(
                        Facet::Pattern,
                        Literal::typed("[A-Z]{2}-[0-9]{3}", Datatype::String),
                    )],
                },
                DataRange::OneOf(vec![
                    Literal::typed("ab-123", Datatype::String),
                    Literal::typed("ZZ-99", Datatype::String),
                ]),
            ]),
        ),
        p1,
    ));
    time_cert("string_pattern_oneof_clash", || {
        export_verified_inconsistency_lean4(&ont_pat1, None, "string_pattern_oneof_clash").unwrap()
    });

    // 7. xsd:string disjoint regex intersection ("[a-z]+" ∩ "[0-9]+" = ∅)
    let mut ont_pat2 = Ontology::new();
    let tok_dp = ont_pat2
        .interner_mut()
        .intern_data_property("http://ex.org/token");
    let t1 = ont_pat2
        .interner_mut()
        .intern_individual("http://ex.org/t1");
    ont_pat2.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(
            tok_dp,
            DataRange::Restriction {
                base: Datatype::String,
                facets: vec![(Facet::Pattern, Literal::typed("[a-z]+", Datatype::String))],
            },
        ),
        t1,
    ));
    ont_pat2.add_axiom(Axiom::DataPropertyRange(
        tok_dp,
        DataRange::Restriction {
            base: Datatype::String,
            facets: vec![(Facet::Pattern, Literal::typed("[0-9]+", Datatype::String))],
        },
    ));
    time_cert("string_pattern_disjoint_clash", || {
        export_verified_inconsistency_lean4(&ont_pat2, None, "string_pattern_disjoint_clash")
            .unwrap()
    });

    // 8. xsd:string bounded regex + minLength ("[a-z]{1,3}" ∧ minLength 4)
    let mut ont_pat3 = Ontology::new();
    let tag_dp = ont_pat3
        .interner_mut()
        .intern_data_property("http://ex.org/tag");
    let g1 = ont_pat3
        .interner_mut()
        .intern_individual("http://ex.org/g1");
    ont_pat3.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(
            tag_dp,
            DataRange::Restriction {
                base: Datatype::String,
                facets: vec![(
                    Facet::Pattern,
                    Literal::typed("[a-z]{1,3}", Datatype::String),
                )],
            },
        ),
        g1,
    ));
    ont_pat3.add_axiom(Axiom::DataPropertyRange(
        tag_dp,
        DataRange::Restriction {
            base: Datatype::String,
            facets: vec![(
                Facet::MinLength,
                Literal::typed("4", Datatype::NonNegativeInteger),
            )],
        },
    ));
    time_cert("string_pattern_minlen_clash", || {
        export_verified_inconsistency_lean4(&ont_pat3, None, "string_pattern_minlen_clash")
            .unwrap()
    });
}

fn main() {
    let ore_dir = std::env::var("SROIQ_ORE_DIR").ok();
    bench_7a_realization(ore_dir.as_deref());
    bench_7b_certificates();
}
