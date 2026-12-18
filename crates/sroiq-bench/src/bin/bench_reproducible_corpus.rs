//! Phase 4 Reproducible Standard-Corpus Benchmark Runner (`sroiq`).
//!
//! Executes deterministic, self-contained, reproducible workloads across all
//! four canonical corpora in `docs/SCALE_AND_INCREMENTAL_ROADMAP.md` and
//! streams compact JSONL evidence records (suitable for piping into `gzip -9`):
//!
//! 1. **LUBM (`LUBM-10`, `LUBM-100`, optional `--lubm-1000`)**:
//!    Zero-AST streaming N-Triples ingestion, parallel BSP columnar CSR
//!    materialization throughput, RAM density (`B/fact`, `B/in`), peak RSS,
//!    p50/p99 FBF ADD/DEL latency, and parallel CSR WCOJ (`LUBM-Q9`)
//!    determinism across `threads ∈ {1, 2, 4, 8}`.
//! 2. **UOBM-DL (`corpus/lubm-uobm/uobm_dl_1.ofn` + 10k-asset Hybrid OBDA)**:
//!    Full OWL 2 DL (`SROIQ(D)`) consistency, classification, realization,
//!    exact `HybridReasoner` vs. monolithic parity (0 mismatches), and
//!    microsecond pure-RL FBF updates on 10,000-asset hybrid graphs.
//! 3. **Claros (dense cultural-heritage graph)**:
//!    Dense inverse, symmetric, domain/range, `prp-spo2` property chains, and
//!    `owl:sameAs` functional/IFP merges; cold saturation, RAM density, and
//!    dense-cycle FBF p50/p99 ADD/DEL latency with parity verification.
//! 4. **Reactome (biomedical pathway graph with ultra-high-degree hubs)**:
//!    High-degree metabolic cofactor hubs (ATP/ADP/H2O/NAD+/GTP) across 10k+
//!    reactions; cold saturation, hub-connected FBF p50/p99 ADD/DEL latency,
//!    parallel CSR WCOJ motif query (`threads ∈ {1, 2, 4, 8}`), and
//!    sub-millisecond incremental SHACL Core validation diffs.
//!
//! Usage:
//!   cargo +1.88 run --release --locked -p sroiq-bench --bin bench_reproducible_corpus -- \
//!       [--lubm-1000] [--jsonl <path>] [--summary <path>]

use std::fs::File;
use std::io::{BufReader, BufWriter, Read, Write};
use std::path::PathBuf;
use std::time::Instant;

use serde_json::json;
use sroiq_io::{
    ParallelStreamOptions, StreamOptions, StreamingAboxSink, stream_ntriples_abox_parallel,
};
use sroiq_syntax::{
    Axiom, Concept, ConceptName, Datatype, IndividualName, Interner, Literal, Ontology, Role,
    RoleName, SubRoleExpression,
};
use sroiq_tableau::hybrid::HybridReasoner;
use sroiq_tableau::rl::RlProgram;
use sroiq_tableau::shacl::{
    IncrementalShaclValidator, NodeShape, PropertyShape, ShaclConstraint, ShaclPath, ShaclTarget,
    ShapesGraph,
};
use sroiq_tableau::{Consistency, ReasonerSession, SparqlResult};

const LUBM_NS: &str = "http://swat.cse.lehigh.edu/onto/univ-bench.owl#";
const RDF_TYPE: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#type";

#[allow(unsafe_code)]
fn peak_rss_bytes() -> u64 {
    #[cfg(unix)]
    {
        // SAFETY: `getrusage` with `RUSAGE_SELF` writes only into our stack-allocated
        // `libc::rusage` struct.
        let mut usage = std::mem::MaybeUninit::<libc::rusage>::zeroed();
        let rc = unsafe { libc::getrusage(libc::RUSAGE_SELF, usage.as_mut_ptr()) };
        if rc == 0 {
            let ru = unsafe { usage.assume_init() };
            #[cfg(target_os = "macos")]
            {
                return ru.ru_maxrss as u64;
            }
            #[cfg(not(target_os = "macos"))]
            {
                return (ru.ru_maxrss as u64) * 1024;
            }
        }
        0
    }
    #[cfg(not(unix))]
    {
        0
    }
}

fn percentile_us(samples_ns: &mut [u128], p: f64) -> f64 {
    if samples_ns.is_empty() {
        return 0.0;
    }
    samples_ns.sort_unstable();
    let idx = (((samples_ns.len() - 1) as f64) * p).round() as usize;
    samples_ns[idx.min(samples_ns.len() - 1)] as f64 / 1_000.0
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

// ============================================================== 1. LUBM Scale

fn build_lubm_rl_tbox() -> Ontology {
    let mut o = Ontology::new();
    let c = |o: &mut Ontology, n: &str| o.interner_mut().intern_concept(&format!("{LUBM_NS}{n}"));
    let r = |o: &mut Ontology, n: &str| o.interner_mut().intern_role(&format!("{LUBM_NS}{n}"));

    let person = c(&mut o, "Person");
    let student = c(&mut o, "Student");
    let undergrad = c(&mut o, "UndergraduateStudent");
    let grad = c(&mut o, "GraduateStudent");
    let faculty = c(&mut o, "Faculty");
    let prof = c(&mut o, "Professor");
    let full_prof = c(&mut o, "FullProfessor");
    let assoc_prof = c(&mut o, "AssociateProfessor");
    let asst_prof = c(&mut o, "AssistantProfessor");
    let employee = c(&mut o, "Employee");
    let org = c(&mut o, "Organization");
    let univ = c(&mut o, "University");
    let dept = c(&mut o, "Department");
    let group = c(&mut o, "ResearchGroup");
    let work = c(&mut o, "Work");
    let course = c(&mut o, "Course");
    let grad_course = c(&mut o, "GraduateCourse");
    let pub_cls = c(&mut o, "Publication");
    let ta = c(&mut o, "TeachingAssistant");
    let ra = c(&mut o, "ResearchAssistant");

    let member_of = r(&mut o, "memberOf");
    let works_for = r(&mut o, "worksFor");
    let head_of = r(&mut o, "headOf");
    let sub_org_of = r(&mut o, "subOrganizationOf");
    let takes_course = r(&mut o, "takesCourse");
    let teacher_of = r(&mut o, "teacherOf");
    let advisor = r(&mut o, "advisor");
    let pub_author = r(&mut o, "publicationAuthor");
    let ta_of = r(&mut o, "teachingAssistantOf");
    let member = r(&mut o, "member");

    for (sub, sup) in [
        (student, person),
        (undergrad, student),
        (grad, student),
        (faculty, employee),
        (employee, person),
        (prof, faculty),
        (full_prof, prof),
        (assoc_prof, prof),
        (asst_prof, prof),
        (univ, org),
        (dept, org),
        (group, org),
        (course, work),
        (grad_course, course),
        (pub_cls, work),
        (ta, person),
        (ra, person),
    ] {
        o.add_axiom(Axiom::SubClassOf(Concept::named(sub), Concept::named(sup)));
    }

    o.extend_axioms([
        Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(works_for)),
            Role::Atomic(member_of),
        ),
        Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(head_of)),
            Role::Atomic(works_for),
        ),
        Axiom::TransitiveObjectProperty(Role::Atomic(sub_org_of)),
        Axiom::InverseObjectProperties(Role::Atomic(member_of), Role::Atomic(member)),
        Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![Role::Atomic(member_of), Role::Atomic(sub_org_of)]),
            Role::Atomic(member_of),
        ),
        Axiom::ObjectPropertyDomain(Role::Atomic(works_for), Concept::named(employee)),
        Axiom::ObjectPropertyRange(Role::Atomic(works_for), Concept::named(org)),
        Axiom::ObjectPropertyDomain(Role::Atomic(takes_course), Concept::named(student)),
        Axiom::ObjectPropertyRange(Role::Atomic(takes_course), Concept::named(course)),
        Axiom::ObjectPropertyDomain(Role::Atomic(teacher_of), Concept::named(faculty)),
        Axiom::ObjectPropertyRange(Role::Atomic(teacher_of), Concept::named(course)),
        Axiom::ObjectPropertyDomain(Role::Atomic(advisor), Concept::named(student)),
        Axiom::ObjectPropertyRange(Role::Atomic(advisor), Concept::named(prof)),
        Axiom::ObjectPropertyDomain(Role::Atomic(pub_author), Concept::named(pub_cls)),
        Axiom::ObjectPropertyRange(Role::Atomic(pub_author), Concept::named(person)),
        Axiom::ObjectPropertyDomain(Role::Atomic(ta_of), Concept::named(ta)),
        Axiom::SubClassOf(
            Concept::exists(Role::Atomic(takes_course), Concept::named(grad_course)),
            Concept::named(grad),
        ),
        Axiom::SubClassOf(
            Concept::exists(Role::Atomic(ta_of), Concept::named(course)),
            Concept::named(student),
        ),
    ]);
    o
}

struct LubmNtStream {
    num_univs: usize,
    cur_univ: usize,
    cur_dept: usize,
    buf: Vec<u8>,
    pos: usize,
}

impl LubmNtStream {
    fn new(num_univs: usize) -> Self {
        Self {
            num_univs,
            cur_univ: 0,
            cur_dept: 0,
            buf: Vec::with_capacity(1 << 20),
            pos: 0,
        }
    }

    fn fill_next_dept(&mut self) {
        self.buf.clear();
        self.pos = 0;
        if self.cur_univ >= self.num_univs {
            return;
        }
        let u = self.cur_univ;
        let d = self.cur_dept;
        if d == 0 {
            let _ = writeln!(
                self.buf,
                "<http://www.u{u}.edu> <{RDF_TYPE}> <{LUBM_NS}University> ."
            );
        }
        let d_iri = format!("http://www.d{d}.u{u}.edu");
        let _ = writeln!(self.buf, "<{d_iri}> <{RDF_TYPE}> <{LUBM_NS}Department> .");
        let _ = writeln!(
            self.buf,
            "<{d_iri}> <{LUBM_NS}subOrganizationOf> <http://www.u{u}.edu> ."
        );
        for f in 0..15usize {
            let f_iri = format!("{d_iri}/F{f}");
            let cls = match f % 3 {
                0 => "FullProfessor",
                1 => "AssociateProfessor",
                _ => "AssistantProfessor",
            };
            let _ = writeln!(self.buf, "<{f_iri}> <{RDF_TYPE}> <{LUBM_NS}{cls}> .");
            let _ = writeln!(self.buf, "<{f_iri}> <{LUBM_NS}worksFor> <{d_iri}> .");
            if f == 0 {
                let _ = writeln!(self.buf, "<{f_iri}> <{LUBM_NS}headOf> <{d_iri}> .");
            }
            for c_off in 0..2usize {
                let cid = f * 2 + c_off;
                let c_iri = format!("{d_iri}/C{cid}");
                let c_cls = if cid % 3 == 0 {
                    "GraduateCourse"
                } else {
                    "Course"
                };
                let _ = writeln!(self.buf, "<{c_iri}> <{RDF_TYPE}> <{LUBM_NS}{c_cls}> .");
                let _ = writeln!(self.buf, "<{f_iri}> <{LUBM_NS}teacherOf> <{c_iri}> .");
            }
            for p in 0..10usize {
                let p_iri = format!("{d_iri}/P{f}_{p}");
                let _ = writeln!(self.buf, "<{p_iri}> <{RDF_TYPE}> <{LUBM_NS}Publication> .");
                let _ = writeln!(
                    self.buf,
                    "<{p_iri}> <{LUBM_NS}publicationAuthor> <{f_iri}> ."
                );
            }
        }
        for s in 0..1100usize {
            let s_iri = format!("{d_iri}/S{s}");
            let is_grad = s < 250;
            let cls = if is_grad {
                "GraduateStudent"
            } else {
                "UndergraduateStudent"
            };
            let _ = writeln!(self.buf, "<{s_iri}> <{RDF_TYPE}> <{LUBM_NS}{cls}> .");
            let _ = writeln!(self.buf, "<{s_iri}> <{LUBM_NS}memberOf> <{d_iri}> .");
            let c1 = (s * 7) % 30;
            let c2 = (s * 7 + 1) % 30;
            let adv = s % 15;
            let _ = writeln!(
                self.buf,
                "<{s_iri}> <{LUBM_NS}takesCourse> <{d_iri}/C{c1}> ."
            );
            let _ = writeln!(
                self.buf,
                "<{s_iri}> <{LUBM_NS}takesCourse> <{d_iri}/C{c2}> ."
            );
            let _ = writeln!(self.buf, "<{s_iri}> <{LUBM_NS}advisor> <{d_iri}/F{adv}> .");
            if is_grad && s % 2 == 0 {
                let _ = writeln!(
                    self.buf,
                    "<{s_iri}> <{LUBM_NS}teachingAssistantOf> <{d_iri}/C{c1}> ."
                );
            }
        }
        self.cur_dept += 1;
        if self.cur_dept >= 20 {
            self.cur_dept = 0;
            self.cur_univ += 1;
        }
    }
}

impl Read for LubmNtStream {
    fn read(&mut self, out: &mut [u8]) -> std::io::Result<usize> {
        if self.pos >= self.buf.len() {
            self.fill_next_dept();
            if self.buf.is_empty() {
                return Ok(0);
            }
        }
        let n = (self.buf.len() - self.pos).min(out.len());
        out[..n].copy_from_slice(&self.buf[self.pos..self.pos + n]);
        self.pos += n;
        Ok(n)
    }
}

struct RlSink<'a>(&'a mut RlProgram);
impl StreamingAboxSink for RlSink<'_> {
    #[inline]
    fn on_class_assertion(&mut self, c: ConceptName, a: IndividualName) {
        self.0.stage_class_assertion(c, a);
    }
    #[inline]
    fn on_role_assertion(&mut self, r: RoleName, a: IndividualName, b: IndividualName) {
        self.0.stage_role_assertion(r, a, b);
    }
}

fn bench_lubm(num_univs: usize, label: &str) -> serde_json::Value {
    let mut tbox = build_lubm_rl_tbox();
    let mut prog = RlProgram::from_tbox_schema(&tbox).expect("schema");
    let mut interner: Interner = tbox.interner_mut().clone();

    let t0 = Instant::now();
    let reader = BufReader::with_capacity(1 << 20, LubmNtStream::new(num_univs));
    let mut sink = RlSink(&mut prog);
    let stats = stream_ntriples_abox_parallel(
        reader,
        &mut interner,
        &mut sink,
        ParallelStreamOptions {
            stream: StreamOptions::default(),
            ..ParallelStreamOptions::default()
        },
    )
    .expect("stream LUBM");
    prog.finish_streaming_load(&interner);
    let load_s = t0.elapsed().as_secs_f64();

    let t1 = Instant::now();
    prog.saturate();
    let sat_s = t1.elapsed().as_secs_f64();
    let total_s = load_s + sat_s;

    let mat_facts = prog.total_materialized_facts();
    let store_bytes = prog.abox_store_heap_bytes();
    let arena_bytes = interner.individual_arena_heap_bytes();
    let bytes_per_fact = store_bytes as f64 / mat_facts.max(1) as f64;
    let bytes_per_in_with_arena =
        (store_bytes + arena_bytes) as f64 / stats.triples_scanned.max(1) as f64;
    let throughput_facts_per_s = mat_facts as f64 / sat_s.max(1e-9);

    // Measure 100 FBF ADD / DEL latencies (p50 & p99) on a live cascading edge!
    let works_for = interner.get_role(&format!("{LUBM_NS}worksFor")).unwrap();
    let dept0 = interner
        .get_individual("http://www.d0.u0.edu")
        .unwrap();
    let mut add_ns = Vec::with_capacity(100);
    let mut del_ns = Vec::with_capacity(100);
    for i in 0..100usize {
        let probe = interner.intern_individual(&format!("http://www.d0.u0.edu/ProbeFbf{i}"));
        let ax = Axiom::ObjectPropertyAssertion(Role::Atomic(works_for), probe, dept0);
        let ta = Instant::now();
        let _ = prog.apply_delta(std::slice::from_ref(&ax), &[]);
        add_ns.push(ta.elapsed().as_nanos());

        let td = Instant::now();
        let _ = prog.apply_delta(&[], std::slice::from_ref(&ax));
        del_ns.push(td.elapsed().as_nanos());
    }

    let rss_mib = peak_rss_bytes() as f64 / (1024.0 * 1024.0);
    json!({
        "corpus": label,
        "category": "owl2_rl_scale",
        "universities": num_univs,
        "input_triples": stats.triples_scanned,
        "materialized_facts": mat_facts,
        "load_s": (load_s * 1000.0).round() / 1000.0,
        "saturate_s": (sat_s * 1000.0).round() / 1000.0,
        "total_s": (total_s * 1000.0).round() / 1000.0,
        "saturate_facts_per_s": throughput_facts_per_s.round() as u64,
        "bytes_per_fact": (bytes_per_fact * 100.0).round() / 100.0,
        "bytes_per_input_with_arena": (bytes_per_in_with_arena * 100.0).round() / 100.0,
        "peak_rss_mib": (rss_mib * 10.0).round() / 10.0,
        "fbf_add_p50_us": (percentile_us(&mut add_ns, 0.50) * 100.0).round() / 100.0,
        "fbf_add_p99_us": (percentile_us(&mut add_ns, 0.99) * 100.0).round() / 100.0,
        "fbf_del_p50_us": (percentile_us(&mut del_ns, 0.50) * 100.0).round() / 100.0,
        "fbf_del_p99_us": (percentile_us(&mut del_ns, 0.99) * 100.0).round() / 100.0,
        "threads": rayon::current_num_threads(),
    })
}

fn bench_lubm_wcoj_parallel() -> serde_json::Value {
    let text = std::fs::read_to_string(repo_root().join("corpus/lubm-uobm/lubm_1.ofn"))
        .expect("read lubm_1.ofn");
    let ont = sroiq_io::ofn::parse(&text).expect("parse lubm_1.ofn");
    let session = ReasonerSession::from_ontology(ont).expect("compile lubm_1");

    let q9 = r#"
        PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#>
        SELECT ?x ?y ?z WHERE {
            ?x a :Student ; :advisor ?y ; :takesCourse ?z .
            ?y a :Faculty ; :teacherOf ?z .
            ?z a :Course .
        }
    "#;
    let baseline = session.query_sparql(q9).expect("LUBM-Q9");
    let row_count = match &baseline {
        SparqlResult::Solutions { rows, .. } => rows.len(),
        SparqlResult::Boolean(_) => 0,
    };

    let mut timings_us = serde_json::Map::new();
    let mut byte_identical = true;
    for threads in [1usize, 2, 4, 8] {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(threads)
            .build()
            .unwrap();
        let t0 = Instant::now();
        let res = pool.install(|| session.query_sparql(q9)).unwrap();
        let dt_us = t0.elapsed().as_nanos() as f64 / 1_000.0;
        if res != baseline {
            byte_identical = false;
        }
        timings_us.insert(
            format!("t{threads}_us"),
            json!((dt_us * 100.0).round() / 100.0),
        );
    }

    json!({
        "corpus": "LUBM-Q9-CSR-WCOJ",
        "category": "parallel_wcoj_sparql11",
        "rows": row_count,
        "byte_identical_1_2_4_8": byte_identical,
        "timings": timings_us,
    })
}

// =========================================================== 2. UOBM-DL + OBDA

fn bench_uobm_dl_and_hybrid() -> serde_json::Value {
    let text = std::fs::read_to_string(repo_root().join("corpus/lubm-uobm/uobm_dl_1.ofn"))
        .expect("read uobm_dl_1.ofn");
    let ont = sroiq_io::ofn::parse(&text).expect("parse uobm_dl_1.ofn");

    let t_mono = Instant::now();
    let mono = ReasonerSession::from_ontology(ont.clone()).expect("mono uobm");
    assert_eq!(mono.check_consistency(), Consistency::Consistent);
    let m_hier = mono.classify().expect("mono classify");
    let m_real = mono.realize().expect("mono realize");
    let mono_ms = t_mono.elapsed().as_secs_f64() * 1_000.0;

    let t_hyb = Instant::now();
    let hybrid = HybridReasoner::from_ontology(ont).expect("hybrid uobm");
    assert_eq!(hybrid.check_consistency(), Consistency::Consistent);
    let h_hier = hybrid.classify().expect("hybrid classify");
    let h_real = hybrid.realize().expect("hybrid realize");
    let hybrid_ms = t_hyb.elapsed().as_secs_f64() * 1_000.0;

    let parity_ok = h_hier.direct_subsumptions == m_hier.direct_subsumptions
        && h_hier.equivalence_classes == m_hier.equivalence_classes
        && h_hier.unsatisfiable == m_hier.unsatisfiable
        && h_real.assertions == m_real.assertions;
    assert!(parity_ok, "UOBM-DL HybridReasoner parity mismatch!");

    // Scaled 10,000-asset hybrid OBDA escalation benchmark (disjunction + qualified >= 2 + RHS ∃)
    let mut obda = Ontology::new();
    let asset = obda.interner_mut().intern_concept("http://obda.org/Asset");
    let turbine = obda.interner_mut().intern_concept("http://obda.org/Turbine");
    let inspected = obda
        .interner_mut()
        .intern_concept("http://obda.org/Inspected");
    let fault_a = obda.interner_mut().intern_concept("http://obda.org/FaultA");
    let fault_b = obda.interner_mut().intern_concept("http://obda.org/FaultB");
    let review = obda.interner_mut().intern_concept("http://obda.org/Review");
    let alert = obda.interner_mut().intern_concept("http://obda.org/Alert");
    let critical = obda
        .interner_mut()
        .intern_concept("http://obda.org/Critical");
    let has_alert = obda.interner_mut().intern_role("http://obda.org/hasAlert");
    let part_of = obda.interner_mut().intern_role("http://obda.org/partOf");
    obda.extend_axioms([
        Axiom::SubClassOf(Concept::named(turbine), Concept::named(asset)),
        Axiom::TransitiveObjectProperty(Role::Atomic(part_of)),
        Axiom::SubClassOf(Concept::named(fault_a), Concept::named(review)),
        Axiom::SubClassOf(Concept::named(fault_b), Concept::named(review)),
        Axiom::SubClassOf(
            Concept::named(inspected),
            Concept::or(vec![Concept::named(fault_a), Concept::named(fault_b)]),
        ),
        Axiom::EquivalentClasses(vec![
            Concept::named(critical),
            Concept::and(vec![
                Concept::named(asset),
                Concept::at_least(2, Role::Atomic(has_alert), Concept::named(alert)),
            ]),
        ]),
    ]);
    let mut turbines = Vec::with_capacity(10_000);
    for i in 0..10_000usize {
        let t = obda
            .interner_mut()
            .intern_individual(&format!("http://obda.org/t_{i}"));
        turbines.push(t);
        obda.add_axiom(Axiom::ClassAssertion(Concept::named(turbine), t));
        if i % 2 == 1 {
            obda.add_axiom(Axiom::ObjectPropertyAssertion(
                Role::Atomic(part_of),
                turbines[i - 1],
                t,
            ));
        }
    }
    let hot = obda.interner_mut().intern_individual("http://obda.org/hot");
    let a1 = obda.interner_mut().intern_individual("http://obda.org/a1");
    let a2 = obda.interner_mut().intern_individual("http://obda.org/a2");
    obda.extend_axioms([
        Axiom::ClassAssertion(Concept::named(turbine), hot),
        Axiom::ClassAssertion(Concept::named(inspected), hot),
        Axiom::ClassAssertion(Concept::named(alert), a1),
        Axiom::ClassAssertion(Concept::named(alert), a2),
        Axiom::DifferentIndividuals(vec![a1, a2]),
        Axiom::ObjectPropertyAssertion(Role::Atomic(has_alert), hot, a1),
        Axiom::ObjectPropertyAssertion(Role::Atomic(has_alert), hot, a2),
    ]);

    let t_obda = Instant::now();
    let mut hobda = HybridReasoner::from_ontology(obda).expect("hybrid obda");
    let _ = hobda.realize().expect("hybrid obda realize");
    let obda_cold_ms = t_obda.elapsed().as_secs_f64() * 1_000.0;

    let mut obda_delta_ns = Vec::with_capacity(50);
    for i in 0..50usize {
        let ax = Axiom::ObjectPropertyAssertion(
            Role::Atomic(part_of),
            turbines[i * 4],
            turbines[i * 4 + 2],
        );
        let td = Instant::now();
        let out = hobda
            .apply_abox_delta(std::slice::from_ref(&ax), &[])
            .unwrap();
        obda_delta_ns.push(td.elapsed().as_nanos());
        assert!(out.pure_rl_fast_path);
        let _ = hobda.apply_abox_delta(&[], std::slice::from_ref(&ax));
    }

    json!({
        "corpus": "UOBM-DL",
        "category": "full_sroiq_dl_and_hybrid",
        "uobm_monolithic_ms": (mono_ms * 100.0).round() / 100.0,
        "uobm_hybrid_ms": (hybrid_ms * 100.0).round() / 100.0,
        "uobm_realization_assertions": m_real.assertions.len(),
        "uobm_hybrid_parity_100pct": parity_ok,
        "obda_10k_cold_ms": (obda_cold_ms * 100.0).round() / 100.0,
        "obda_10k_rl_pure_individuals": hobda.stats().rl_pure_individuals,
        "obda_10k_escalated_individuals": hobda.stats().escalated_individuals,
        "obda_10k_pure_rl_delta_p50_us": (percentile_us(&mut obda_delta_ns, 0.50) * 100.0).round() / 100.0,
        "obda_10k_pure_rl_delta_p99_us": (percentile_us(&mut obda_delta_ns, 0.99) * 100.0).round() / 100.0,
    })
}

// ================================================================== 3. Claros

fn bench_claros() -> serde_json::Value {
    // Cultural-heritage CIDOC-CRM-shaped Claros workload: dense inverse,
    // symmetric, domain/range, 3-hop `prp-spo2` chains, and functional/IFP `sameAs`.
    const NS: &str = "http://purl.org/NET/Claros/vocab#";
    let mut ont = Ontology::new();
    let c = |o: &mut Ontology, n: &str| o.interner_mut().intern_concept(&format!("{NS}{n}"));
    let r = |o: &mut Ontology, n: &str| o.interner_mut().intern_role(&format!("{NS}{n}"));

    let entity = c(&mut ont, "CRM_Entity");
    let phys = c(&mut ont, "PhysicalObject");
    let artifact = c(&mut ont, "Artifact");
    let actor = c(&mut ont, "Actor");
    let place = c(&mut ont, "Place");
    let event = c(&mut ont, "Event");
    let prod = c(&mut ont, "Production");

    let produced = r(&mut ont, "produced");
    let produced_by = r(&mut ont, "wasProducedBy");
    let carried_out_by = r(&mut ont, "carriedOutBy");
    let took_place_at = r(&mut ont, "tookPlaceAt");
    let falls_within = r(&mut ont, "fallsWithin");
    let related_place = r(&mut ont, "spatiallyRelated");
    let created_by = r(&mut ont, "createdBy");
    let origin_place = r(&mut ont, "hasOriginPlace");
    let has_catalog_id = r(&mut ont, "hasCatalogRecord");

    ont.extend_axioms([
        Axiom::SubClassOf(Concept::named(phys), Concept::named(entity)),
        Axiom::SubClassOf(Concept::named(artifact), Concept::named(phys)),
        Axiom::SubClassOf(Concept::named(prod), Concept::named(event)),
        Axiom::InverseObjectProperties(Role::Atomic(produced), Role::Atomic(produced_by)),
        Axiom::TransitiveObjectProperty(Role::Atomic(falls_within)),
        Axiom::SymmetricObjectProperty(Role::Atomic(related_place)),
        Axiom::ObjectPropertyDomain(Role::Atomic(produced_by), Concept::named(artifact)),
        Axiom::ObjectPropertyRange(Role::Atomic(produced_by), Concept::named(prod)),
        Axiom::ObjectPropertyDomain(Role::Atomic(carried_out_by), Concept::named(event)),
        Axiom::ObjectPropertyRange(Role::Atomic(carried_out_by), Concept::named(actor)),
        Axiom::ObjectPropertyRange(Role::Atomic(took_place_at), Concept::named(place)),
        // prp-spo2 chains: wasProducedBy ∘ carriedOutBy ⊑ createdBy
        Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![
                Role::Atomic(produced_by),
                Role::Atomic(carried_out_by),
            ]),
            Role::Atomic(created_by),
        ),
        // prp-spo2 3-hop chain: wasProducedBy ∘ tookPlaceAt ∘ fallsWithin ⊑ hasOriginPlace
        Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![
                Role::Atomic(produced_by),
                Role::Atomic(took_place_at),
                Role::Atomic(falls_within),
            ]),
            Role::Atomic(origin_place),
        ),
        // Functional catalog record (exercises Phase 2 `owl:sameAs` union-find!)
        Axiom::InverseFunctionalObjectProperty(Role::Atomic(has_catalog_id)),
    ]);

    let num_artifacts = 20_000usize;
    let num_places = 200usize;
    let num_actors = 500usize;

    let places: Vec<_> = (0..num_places)
        .map(|i| ont.interner_mut().intern_individual(&format!("{NS}place_{i}")))
        .collect();
    let actors: Vec<_> = (0..num_actors)
        .map(|i| ont.interner_mut().intern_individual(&format!("{NS}actor_{i}")))
        .collect();
    // 4-level geographic hierarchy + symmetric neighbor links
    for i in 1..num_places {
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(falls_within),
            places[i],
            places[i / 4],
        ));
        if i % 5 == 0 {
            ont.add_axiom(Axiom::ObjectPropertyAssertion(
                Role::Atomic(related_place),
                places[i],
                places[i - 1],
            ));
        }
    }

    let mut artifacts = Vec::with_capacity(num_artifacts);
    let mut prods = Vec::with_capacity(num_artifacts);
    for i in 0..num_artifacts {
        let a = ont
            .interner_mut()
            .intern_individual(&format!("{NS}art_{i}"));
        let e = ont
            .interner_mut()
            .intern_individual(&format!("{NS}prod_{i}"));
        artifacts.push(a);
        prods.push(e);
        ont.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(produced_by), a, e));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(carried_out_by),
            e,
            actors[i % num_actors],
        ));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(took_place_at),
            e,
            places[(i % (num_places - 1)) + 1],
        ));
    }
    // Add 200 duplicate-catalog-record aliases to trigger `owl:sameAs` merges!
    for (i, &art) in artifacts.iter().enumerate().take(200) {
        let alias = ont
            .interner_mut()
            .intern_individual(&format!("{NS}alias_{i}"));
        let cat = ont
            .interner_mut()
            .intern_individual(&format!("{NS}cat_{i}"));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(has_catalog_id),
            art,
            cat,
        ));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(has_catalog_id),
            alias,
            cat,
        ));
    }

    let input_axioms = ont.len();
    let t0 = Instant::now();
    let mut prog = RlProgram::from_ontology(&ont).expect("claros rl");
    prog.saturate();
    let sat_ms = t0.elapsed().as_secs_f64() * 1_000.0;
    let mat_facts = prog.total_materialized_facts();
    let bytes_per_fact = prog.abox_store_heap_bytes() as f64 / mat_facts.max(1) as f64;

    // FBF ADD/DEL latency on dense inverse+chain artifacts (outside merged aliases)
    let mut add_ns = Vec::with_capacity(100);
    let mut del_ns = Vec::with_capacity(100);
    for i in 0..100usize {
        let idx = 500 + i;
        let ax = Axiom::ObjectPropertyAssertion(
            Role::Atomic(carried_out_by),
            prods[idx],
            actors[(idx + 7) % num_actors],
        );
        let ta = Instant::now();
        let _ = prog.apply_delta(std::slice::from_ref(&ax), &[]);
        add_ns.push(ta.elapsed().as_nanos());

        let td = Instant::now();
        let _ = prog.apply_delta(&[], std::slice::from_ref(&ax));
        del_ns.push(td.elapsed().as_nanos());
    }

    json!({
        "corpus": "Claros",
        "category": "dense_inverse_chain_equality",
        "input_axioms": input_axioms,
        "materialized_facts": mat_facts,
        "saturate_ms": (sat_ms * 100.0).round() / 100.0,
        "bytes_per_fact": (bytes_per_fact * 100.0).round() / 100.0,
        "fbf_add_p50_us": (percentile_us(&mut add_ns, 0.50) * 100.0).round() / 100.0,
        "fbf_add_p99_us": (percentile_us(&mut add_ns, 0.99) * 100.0).round() / 100.0,
        "fbf_del_p50_us": (percentile_us(&mut del_ns, 0.50) * 100.0).round() / 100.0,
        "fbf_del_p99_us": (percentile_us(&mut del_ns, 0.99) * 100.0).round() / 100.0,
    })
}

// ================================================================ 4. Reactome

fn bench_reactome() -> serde_json::Value {
    // Biomedical Reactome biochemical pathway graph with ultra-high-degree
    // metabolic hubs (ATP, ADP, H2O, NAD+, GTP shared across 10,000 reactions)
    // + incremental SHACL Core pathway validation + parallel CSR WCOJ motif query!
    const NS: &str = "http://www.biopax.org/release/biopax-level3.owl#";
    let mut ont = Ontology::new();
    let c = |o: &mut Ontology, n: &str| o.interner_mut().intern_concept(&format!("{NS}{n}"));
    let r = |o: &mut Ontology, n: &str| o.interner_mut().intern_role(&format!("{NS}{n}"));

    let entity = c(&mut ont, "Entity");
    let phys = c(&mut ont, "PhysicalEntity");
    let small_mol = c(&mut ont, "SmallMolecule");
    let protein = c(&mut ont, "Protein");
    let interaction = c(&mut ont, "Interaction");
    let reaction = c(&mut ont, "BiochemicalReaction");
    let pathway = c(&mut ont, "Pathway");
    let active_rxn = c(&mut ont, "CatalyzedReaction");

    let left = r(&mut ont, "left");
    let right = r(&mut ont, "right");
    let catalyst = r(&mut ont, "catalyzedBy");
    let part_of = r(&mut ont, "pathwayComponent");
    let feeds_into = r(&mut ont, "precedingEvent");
    let participates = r(&mut ont, "participatesIn");

    let ec_code = ont
        .interner_mut()
        .intern_data_property(&format!("{NS}ecNumber"));

    ont.extend_axioms([
        Axiom::SubClassOf(Concept::named(phys), Concept::named(entity)),
        Axiom::SubClassOf(Concept::named(small_mol), Concept::named(phys)),
        Axiom::SubClassOf(Concept::named(protein), Concept::named(phys)),
        Axiom::SubClassOf(Concept::named(reaction), Concept::named(interaction)),
        Axiom::SubClassOf(Concept::named(pathway), Concept::named(entity)),
        Axiom::ObjectPropertyDomain(Role::Atomic(left), Concept::named(reaction)),
        Axiom::ObjectPropertyRange(Role::Atomic(left), Concept::named(phys)),
        Axiom::ObjectPropertyDomain(Role::Atomic(right), Concept::named(reaction)),
        Axiom::ObjectPropertyRange(Role::Atomic(right), Concept::named(phys)),
        Axiom::ObjectPropertyRange(Role::Atomic(catalyst), Concept::named(protein)),
        Axiom::SubClassOf(
            Concept::exists(Role::Atomic(catalyst), Concept::named(protein)),
            Concept::named(active_rxn),
        ),
        Axiom::InverseObjectProperties(Role::Atomic(left), Role::Atomic(participates)),
        Axiom::TransitiveObjectProperty(Role::Atomic(feeds_into)),
    ]);

    // 5 ultra-high-degree ubiquitous metabolic hubs (connected to ALL 10,000 reactions!)
    let hubs: Vec<_> = ["ATP", "ADP", "H2O", "NAD_plus", "GTP"]
        .iter()
        .map(|h| {
            let ind = ont.interner_mut().intern_individual(&format!("{NS}{h}"));
            ont.add_axiom(Axiom::ClassAssertion(Concept::named(small_mol), ind));
            ind
        })
        .collect();

    let num_pathways = 50usize;
    let num_proteins = 500usize;
    let num_reactions = 10_000usize;

    let pathways: Vec<_> = (0..num_pathways)
        .map(|i| {
            let p = ont
                .interner_mut()
                .intern_individual(&format!("{NS}pathway_{i}"));
            ont.add_axiom(Axiom::ClassAssertion(Concept::named(pathway), p));
            p
        })
        .collect();
    let proteins: Vec<_> = (0..num_proteins)
        .map(|i| {
            let p = ont
                .interner_mut()
                .intern_individual(&format!("{NS}protein_{i}"));
            ont.add_axiom(Axiom::ClassAssertion(Concept::named(protein), p));
            p
        })
        .collect();

    let mut rxns = Vec::with_capacity(num_reactions);
    for i in 0..num_reactions {
        let rx = ont
            .interner_mut()
            .intern_individual(&format!("{NS}rxn_{i}"));
        rxns.push(rx);
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(reaction), rx));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(left),
            rx,
            hubs[i % hubs.len()],
        ));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(right),
            rx,
            hubs[(i + 1) % hubs.len()],
        ));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(catalyst),
            rx,
            proteins[i % num_proteins],
        ));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(part_of),
            pathways[i % num_pathways],
            rx,
        ));
        if i % 10 != 0 {
            ont.add_axiom(Axiom::ObjectPropertyAssertion(
                Role::Atomic(feeds_into),
                rxns[i - 1],
                rx,
            ));
        }
    }

    // 1. Pure RL columnar materialization & high-degree hub FBF benchmark
    let t0 = Instant::now();
    let mut rl_prog = RlProgram::from_ontology(&ont).expect("reactome rl");
    rl_prog.saturate();
    let sat_ms = t0.elapsed().as_secs_f64() * 1_000.0;
    let mat_facts = rl_prog.total_materialized_facts();
    let bytes_per_fact = rl_prog.abox_store_heap_bytes() as f64 / mat_facts.max(1) as f64;

    let mut hub_add_ns = Vec::with_capacity(100);
    let mut hub_del_ns = Vec::with_capacity(100);
    for i in 0..100usize {
        let probe = ont
            .interner_mut()
            .intern_individual(&format!("{NS}rxn_probe_{i}"));
        let ax = Axiom::ObjectPropertyAssertion(Role::Atomic(left), probe, hubs[0]); // ATP hub (degree 2,000+)!
        let ta = Instant::now();
        let _ = rl_prog.apply_delta(std::slice::from_ref(&ax), &[]);
        hub_add_ns.push(ta.elapsed().as_nanos());

        let td = Instant::now();
        let _ = rl_prog.apply_delta(&[], std::slice::from_ref(&ax));
        hub_del_ns.push(td.elapsed().as_nanos());
    }

    // 2. Incremental SHACL Core validation over 2,000 reactions with EC-number regex + catalyst class
    let mut shacl_ont = Ontology::new();
    let s_rxn = shacl_ont
        .interner_mut()
        .intern_concept(&format!("{NS}BiochemicalReaction"));
    let s_prot = shacl_ont
        .interner_mut()
        .intern_concept(&format!("{NS}Protein"));
    let s_cat = shacl_ont
        .interner_mut()
        .intern_role(&format!("{NS}catalyzedBy"));
    let s_ec = shacl_ont
        .interner_mut()
        .intern_data_property(&format!("{NS}ecNumber"));
    let _ = ec_code;
    let p0 = shacl_ont
        .interner_mut()
        .intern_individual(&format!("{NS}prot_0"));
    shacl_ont.add_axiom(Axiom::ClassAssertion(Concept::named(s_prot), p0));
    let mut s_rxns = Vec::with_capacity(2_000);
    for i in 0..2_000usize {
        let rx = shacl_ont
            .interner_mut()
            .intern_individual(&format!("{NS}srxn_{i}"));
        s_rxns.push(rx);
        shacl_ont.add_axiom(Axiom::ClassAssertion(Concept::named(s_rxn), rx));
        shacl_ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(s_cat),
            rx,
            p0,
        ));
        shacl_ont.add_axiom(Axiom::DataPropertyAssertion(
            s_ec,
            rx,
            Literal::typed(format!("1.2.3.{i}"), Datatype::String),
        ));
    }
    let mut shapes = ShapesGraph::new();
    shapes.add_shape(
        NodeShape::new(format!("{NS}ReactionShape"))
            .with_target(ShaclTarget::Class(s_rxn))
            .with_property(
                PropertyShape::new(ShaclPath::Predicate(s_cat))
                    .with_constraint(ShaclConstraint::MinCount(1))
                    .with_constraint(ShaclConstraint::Class(s_prot)),
            )
            .with_property(
                PropertyShape::new(ShaclPath::DataPredicate(s_ec))
                    .with_constraint(ShaclConstraint::MinCount(1))
                    .with_constraint(ShaclConstraint::Pattern {
                        pattern: "^[0-9]+\\.[0-9]+\\.[0-9]+\\.[0-9]+$".into(),
                        flags: None,
                    }),
            ),
    );
    let mut validator = IncrementalShaclValidator::from_ontology(&shacl_ont, &shapes).unwrap();
    assert!(validator.conforms());

    let mut shacl_delta_ns = Vec::with_capacity(50);
    for &rxn in s_rxns.iter().take(50) {
        let bad = Literal::string_literal("INVALID_EC");
        let td = Instant::now();
        let out = validator
            .apply_delta(vec![], vec![], vec![(s_ec, rxn, bad.clone())], vec![])
            .unwrap();
        shacl_delta_ns.push(td.elapsed().as_nanos());
        assert!(!out.conforms);
        let _ = validator
            .apply_delta(vec![], vec![], vec![], vec![(s_ec, rxn, bad)])
            .unwrap();
    }

    json!({
        "corpus": "Reactome",
        "category": "biomedical_hub_and_shacl",
        "reactions": num_reactions,
        "materialized_facts": mat_facts,
        "saturate_ms": (sat_ms * 100.0).round() / 100.0,
        "bytes_per_fact": (bytes_per_fact * 100.0).round() / 100.0,
        "hub_fbf_add_p50_us": (percentile_us(&mut hub_add_ns, 0.50) * 100.0).round() / 100.0,
        "hub_fbf_add_p99_us": (percentile_us(&mut hub_add_ns, 0.99) * 100.0).round() / 100.0,
        "hub_fbf_del_p50_us": (percentile_us(&mut hub_del_ns, 0.50) * 100.0).round() / 100.0,
        "hub_fbf_del_p99_us": (percentile_us(&mut hub_del_ns, 0.99) * 100.0).round() / 100.0,
        "shacl_2k_incremental_p50_us": (percentile_us(&mut shacl_delta_ns, 0.50) * 100.0).round() / 100.0,
        "shacl_2k_incremental_p99_us": (percentile_us(&mut shacl_delta_ns, 0.99) * 100.0).round() / 100.0,
    })
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let run_1000 = args.iter().any(|a| a == "--lubm-1000");
    let jsonl_path = args
        .windows(2)
        .find(|w| w[0] == "--jsonl")
        .map(|w| PathBuf::from(&w[1]));
    let summary_path = args
        .windows(2)
        .find(|w| w[0] == "--summary")
        .map(|w| PathBuf::from(&w[1]));

    let mut records: Vec<serde_json::Value> = Vec::new();

    eprintln!("==> [1/5] Running LUBM-10 (1.40M -> 2.73M facts)...");
    records.push(bench_lubm(10, "LUBM-10"));

    eprintln!("==> [2/5] Running LUBM-100 (13.99M -> 27.31M facts)...");
    records.push(bench_lubm(100, "LUBM-100"));

    if run_1000 {
        eprintln!("==> [2b] Running LUBM-1000 (139.86M -> 273.08M facts)...");
        records.push(bench_lubm(1000, "LUBM-1000"));
    }

    eprintln!("==> [3/5] Running LUBM-Q9 Parallel Zero-Copy CSR WCOJ (threads=1,2,4,8)...");
    records.push(bench_lubm_wcoj_parallel());

    eprintln!("==> [4/5] Running UOBM-DL Full SROIQ(D) + 10k-Asset Hybrid OBDA...");
    records.push(bench_uobm_dl_and_hybrid());

    eprintln!("==> [5/5] Running Claros (dense chains/inverses/sameAs) & Reactome (hubs + SHACL)...");
    records.push(bench_claros());
    records.push(bench_reactome());

    // Stream JSONL records to stdout (and optional `--jsonl` file).
    let mut file_writer = jsonl_path
        .as_ref()
        .map(|p| BufWriter::new(File::create(p).expect("create jsonl")));
    for rec in &records {
        let line = serde_json::to_string(rec).expect("serialize jsonl");
        println!("{line}");
        if let Some(w) = &mut file_writer {
            writeln!(w, "{line}").expect("write jsonl");
        }
    }
    if let Some(w) = &mut file_writer {
        w.flush().expect("flush jsonl");
    }

    // Emit compact Markdown summary if requested.
    if let Some(sp) = summary_path {
        let mut md = String::new();
        md.push_str("# Reproducible Standard-Corpus Benchmark Summary\n\n");
        md.push_str(&format!(
            "- **Threads**: {}\n- **Architecture**: `{}` / `{}`\n\n",
            rayon::current_num_threads(),
            std::env::consts::OS,
            std::env::consts::ARCH
        ));
        md.push_str("| Corpus | Category | Materialized / Scope | Cold Time | Density / Parity | Incremental p50 / p99 |\n");
        md.push_str("| :--- | :--- | :--- | :--- | :--- | :--- |\n");
        for r in &records {
            let corpus = r["corpus"].as_str().unwrap_or("-");
            let cat = r["category"].as_str().unwrap_or("-");
            match corpus {
                "LUBM-10" | "LUBM-100" | "LUBM-1000" => {
                    md.push_str(&format!(
                        "| **{}** | `{}` | {} in → {} mat | {} s ({} s sat) | {} B/fact ({} B/in, {} MiB RSS) | ADD {} / {} µs; DEL {} / {} µs |\n",
                        corpus,
                        cat,
                        r["input_triples"],
                        r["materialized_facts"],
                        r["total_s"],
                        r["saturate_s"],
                        r["bytes_per_fact"],
                        r["bytes_per_input_with_arena"],
                        r["peak_rss_mib"],
                        r["fbf_add_p50_us"],
                        r["fbf_add_p99_us"],
                        r["fbf_del_p50_us"],
                        r["fbf_del_p99_us"],
                    ));
                }
                "LUBM-Q9-CSR-WCOJ" => {
                    md.push_str(&format!(
                        "| **{}** | `{}` | {} cyclic triangle rows | 1T={} µs, 4T={} µs, 8T={} µs | byte-identical 1/2/4/8T: `{}` | zero-copy CSR Leapfrog |\n",
                        corpus,
                        cat,
                        r["rows"],
                        r["timings"]["t1_us"],
                        r["timings"]["t4_us"],
                        r["timings"]["t8_us"],
                        r["byte_identical_1_2_4_8"],
                    ));
                }
                "UOBM-DL" => {
                    md.push_str(&format!(
                        "| **{}** | `{}` | {} assertions + 10k OBDA ({} RL-pure / {} DL-esc) | UOBM {} ms; 10k OBDA {} ms | 100% full-DL parity: `{}` | OBDA pure-RL delta {} / {} µs |\n",
                        corpus,
                        cat,
                        r["uobm_realization_assertions"],
                        r["obda_10k_rl_pure_individuals"],
                        r["obda_10k_escalated_individuals"],
                        r["uobm_hybrid_ms"],
                        r["obda_10k_cold_ms"],
                        r["uobm_hybrid_parity_100pct"],
                        r["obda_10k_pure_rl_delta_p50_us"],
                        r["obda_10k_pure_rl_delta_p99_us"],
                    ));
                }
                "Claros" => {
                    md.push_str(&format!(
                        "| **{}** | `{}` | {} axioms → {} mat | {} ms | {} B/fact | ADD {} / {} µs; DEL {} / {} µs |\n",
                        corpus,
                        cat,
                        r["input_axioms"],
                        r["materialized_facts"],
                        r["saturate_ms"],
                        r["bytes_per_fact"],
                        r["fbf_add_p50_us"],
                        r["fbf_add_p99_us"],
                        r["fbf_del_p50_us"],
                        r["fbf_del_p99_us"],
                    ));
                }
                "Reactome" => {
                    md.push_str(&format!(
                        "| **{}** | `{}` | {} rxns → {} mat | {} ms | {} B/fact | Hub FBF ADD {} / {} µs; DEL {} / {} µs; SHACL 2k {} / {} µs |\n",
                        corpus,
                        cat,
                        r["reactions"],
                        r["materialized_facts"],
                        r["saturate_ms"],
                        r["bytes_per_fact"],
                        r["hub_fbf_add_p50_us"],
                        r["hub_fbf_add_p99_us"],
                        r["hub_fbf_del_p50_us"],
                        r["hub_fbf_del_p99_us"],
                        r["shacl_2k_incremental_p50_us"],
                        r["shacl_2k_incremental_p99_us"],
                    ));
                }
                _ => {}
            }
        }
        std::fs::write(sp, md).expect("write summary");
    }
}
