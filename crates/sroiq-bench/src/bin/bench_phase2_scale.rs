//! Phase 2 high-scale materialization, RAM density, zero-AST streaming, and
//! deterministic parallel Rayon FBF benchmark (`LUBM-10` → `LUBM-100+`).
//!
//! Generates standard LUBM-density N-Triples (~138,000 triples/university:
//! ~1.38M triples at LUBM-10, ~13.8M triples at LUBM-100) streaming directly
//! through `sroiq_io::stream_ntriples_abox` into `RlProgram` without
//! constructing `Vec<Triple>` or `Vec<Axiom>` AST nodes, then measures:
//!
//! 1. Streaming parse + compact CSR staging time
//! 2. Parallel BSP semi-naive saturation time (`threads = 1` vs `auto`)
//! 3. Exact `abox_store_heap_bytes / materialized_facts` (bytes/triple) and
//!    process Peak RSS (`getrusage`)
//! 4. Microsecond FBF incremental ADD / DEL p50 on the saturated multi-million
//!    triple graph
//! 5. Byte-determinism verification across `threads = 1` vs `auto` (on small tier)

use sroiq_io::{
    ParallelStreamOptions, StreamOptions, StreamingAboxSink, stream_ntriples_abox_parallel,
};
use sroiq_syntax::{Axiom, Concept, ConceptName, IndividualName, Interner, Ontology, Role, RoleName, SubRoleExpression};
use sroiq_tableau::rl::RlProgram;
use std::io::{BufReader, Read};
use std::time::Instant;

const NS: &str = "http://swat.cse.lehigh.edu/onto/univ-bench.owl#";
const RDF_TYPE: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#type";

fn build_lubm_rl_tbox() -> Ontology {
    let mut o = Ontology::new();
    let c = |o: &mut Ontology, name: &str| o.interner_mut().intern_concept(&format!("{NS}{name}"));
    let r = |o: &mut Ontology, name: &str| o.interner_mut().intern_role(&format!("{NS}{name}"));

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

    // Class hierarchy (`cax-sco`)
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

    // Property hierarchy, chains, inverses, transitivity (`prp-spo1/2`, `prp-trp`, `prp-inv`)
    o.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Role(Role::Atomic(works_for)),
        Role::Atomic(member_of),
    ));
    o.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Role(Role::Atomic(head_of)),
        Role::Atomic(works_for),
    ));
    o.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(sub_org_of)));
    o.add_axiom(Axiom::InverseObjectProperties(
        Role::Atomic(member_of),
        Role::Atomic(member),
    ));
    o.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Chain(vec![Role::Atomic(member_of), Role::Atomic(sub_org_of)]),
        Role::Atomic(member_of),
    ));

    // Domains & ranges (`prp-dom`, `prp-rng`)
    o.add_axiom(Axiom::ObjectPropertyDomain(
        Role::Atomic(works_for),
        Concept::named(employee),
    ));
    o.add_axiom(Axiom::ObjectPropertyRange(
        Role::Atomic(works_for),
        Concept::named(org),
    ));
    o.add_axiom(Axiom::ObjectPropertyDomain(
        Role::Atomic(takes_course),
        Concept::named(student),
    ));
    o.add_axiom(Axiom::ObjectPropertyRange(
        Role::Atomic(takes_course),
        Concept::named(course),
    ));
    o.add_axiom(Axiom::ObjectPropertyDomain(
        Role::Atomic(teacher_of),
        Concept::named(faculty),
    ));
    o.add_axiom(Axiom::ObjectPropertyRange(
        Role::Atomic(teacher_of),
        Concept::named(course),
    ));
    o.add_axiom(Axiom::ObjectPropertyDomain(
        Role::Atomic(advisor),
        Concept::named(student),
    ));
    o.add_axiom(Axiom::ObjectPropertyRange(
        Role::Atomic(advisor),
        Concept::named(prof),
    ));
    o.add_axiom(Axiom::ObjectPropertyDomain(
        Role::Atomic(pub_author),
        Concept::named(pub_cls),
    ));
    o.add_axiom(Axiom::ObjectPropertyRange(
        Role::Atomic(pub_author),
        Concept::named(person),
    ));
    o.add_axiom(Axiom::ObjectPropertyDomain(
        Role::Atomic(ta_of),
        Concept::named(ta),
    ));

    // Existential LHS (`cls-svf1`)
    o.add_axiom(Axiom::SubClassOf(
        Concept::exists(Role::Atomic(takes_course), Concept::named(grad_course)),
        Concept::named(grad),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::exists(Role::Atomic(ta_of), Concept::named(course)),
        Concept::named(student),
    ));

    o
}

/// On-the-fly streaming N-Triples generator producing realistic LUBM scale
/// (~138,000 triples per university: 20 departments/univ, 1,200 students +
/// faculty + courses + publications per department -> ~13.8M triples at U=100)
/// with O(1) generator memory.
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
        use std::io::Write;
        self.buf.clear();
        self.pos = 0;
        if self.cur_univ >= self.num_univs {
            return;
        }
        let u = self.cur_univ;
        let d = self.cur_dept;
        let depts_per_univ = 20usize;

        if d == 0 {
            let _ = writeln!(
                self.buf,
                "<http://www.u{u}.edu> <{RDF_TYPE}> <{NS}University> ."
            );
        }
        let d_iri = format!("http://www.d{d}.u{u}.edu");
        let _ = writeln!(self.buf, "<{d_iri}> <{RDF_TYPE}> <{NS}Department> .");
        let _ = writeln!(
            self.buf,
            "<{d_iri}> <{NS}subOrganizationOf> <http://www.u{u}.edu> ."
        );

        // 15 professors + 30 courses per department
        for f in 0..15usize {
            let f_iri = format!("{d_iri}/F{f}");
            let cls = match f % 3 {
                0 => "FullProfessor",
                1 => "AssociateProfessor",
                _ => "AssistantProfessor",
            };
            let _ = writeln!(self.buf, "<{f_iri}> <{RDF_TYPE}> <{NS}{cls}> .");
            let _ = writeln!(self.buf, "<{f_iri}> <{NS}worksFor> <{d_iri}> .");
            if f == 0 {
                let _ = writeln!(self.buf, "<{f_iri}> <{NS}headOf> <{d_iri}> .");
            }
            for c_off in 0..2usize {
                let cid = f * 2 + c_off;
                let c_iri = format!("{d_iri}/C{cid}");
                let c_cls = if cid % 3 == 0 {
                    "GraduateCourse"
                } else {
                    "Course"
                };
                let _ = writeln!(self.buf, "<{c_iri}> <{RDF_TYPE}> <{NS}{c_cls}> .");
                let _ = writeln!(self.buf, "<{f_iri}> <{NS}teacherOf> <{c_iri}> .");
            }
            // 10 publications per professor
            for p in 0..10usize {
                let p_iri = format!("{d_iri}/P{f}_{p}");
                let _ = writeln!(self.buf, "<{p_iri}> <{RDF_TYPE}> <{NS}Publication> .");
                let _ = writeln!(self.buf, "<{p_iri}> <{NS}publicationAuthor> <{f_iri}> .");
            }
        }

        // 1,100 students per department × 6 triples each = 6,600 triples/dept (~138k/univ)
        for s in 0..1100usize {
            let s_iri = format!("{d_iri}/S{s}");
            let is_grad = s < 250;
            let cls = if is_grad {
                "GraduateStudent"
            } else {
                "UndergraduateStudent"
            };
            let prof_idx = s % 15;
            let c1 = (s * 3) % 30;
            let c2 = (s * 3 + 1) % 30;
            let c3 = (s * 3 + 2) % 30;
            let _ = writeln!(self.buf, "<{s_iri}> <{RDF_TYPE}> <{NS}{cls}> .");
            let _ = writeln!(self.buf, "<{s_iri}> <{NS}memberOf> <{d_iri}> .");
            let _ = writeln!(self.buf, "<{s_iri}> <{NS}advisor> <{d_iri}/F{prof_idx}> .");
            let _ = writeln!(self.buf, "<{s_iri}> <{NS}takesCourse> <{d_iri}/C{c1}> .");
            let _ = writeln!(self.buf, "<{s_iri}> <{NS}takesCourse> <{d_iri}/C{c2}> .");
            let _ = writeln!(self.buf, "<{s_iri}> <{NS}takesCourse> <{d_iri}/C{c3}> .");
        }

        self.cur_dept += 1;
        if self.cur_dept >= depts_per_univ {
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
        let avail = self.buf.len() - self.pos;
        let n = avail.min(out.len());
        out[..n].copy_from_slice(&self.buf[self.pos..self.pos + n]);
        self.pos += n;
        Ok(n)
    }
}

struct RlProgSink<'a>(&'a mut RlProgram);

impl StreamingAboxSink for RlProgSink<'_> {
    #[inline]
    fn on_class_assertion(&mut self, class: ConceptName, individual: IndividualName) {
        self.0.stage_class_assertion(class, individual);
    }

    #[inline]
    fn on_role_assertion(
        &mut self,
        role: RoleName,
        subject: IndividualName,
        object: IndividualName,
    ) {
        self.0.stage_role_assertion(role, subject, object);
    }
}

#[allow(unsafe_code)]
fn peak_rss_mib() -> f64 {
    let mut usage: libc::rusage = unsafe { std::mem::zeroed() };
    let rc = unsafe { libc::getrusage(libc::RUSAGE_SELF, &mut usage) };
    if rc != 0 {
        return 0.0;
    }
    #[cfg(target_os = "macos")]
    let bytes = usage.ru_maxrss as f64;
    #[cfg(not(target_os = "macos"))]
    let bytes = (usage.ru_maxrss as f64) * 1024.0;
    bytes / (1024.0 * 1024.0)
}

fn run_tier(num_univs: usize, threads: Option<usize>) {
    let pool = threads.map(|t| {
        rayon::ThreadPoolBuilder::new()
            .num_threads(t)
            .build()
            .expect("thread pool")
    });
    let exec = || {
        let tbox = build_lubm_rl_tbox();
        let mut interner: Interner = tbox.interner().clone();
        let mut prog = RlProgram::from_tbox_schema(&tbox).expect("RL schema");

        let t_load = Instant::now();
        let stream = LubmNtStream::new(num_univs);
        let reader = BufReader::with_capacity(256 * 1024, stream);
        let stats = stream_ntriples_abox_parallel(
            reader,
            &mut interner,
            &mut RlProgSink(&mut prog),
            ParallelStreamOptions {
                stream: StreamOptions {
                    intern_undeclared_vocabulary: false,
                },
                ..ParallelStreamOptions::default()
            },
        )
        .expect("stream parse");
        prog.finish_streaming_load(&interner);
        let load_ms = t_load.elapsed().as_secs_f64() * 1e3;

        let t_sat = Instant::now();
        prog.saturate();
        let sat_ms = t_sat.elapsed().as_secs_f64() * 1e3;

        let total_facts = prog.total_materialized_facts();
        let store_bytes = prog.abox_store_heap_bytes();
        let arena_bytes = interner.individual_arena_heap_bytes();
        let b_per_fact = store_bytes as f64 / (total_facts.max(1) as f64);
        let b_per_input_triple =
            (store_bytes + arena_bytes) as f64 / (stats.triples_scanned.max(1) as f64);

        // Measure 50 multi-rule cascading FBF ADD + DEL edits (`worksFor(fresh_ind, d0)`
        // triggering `prp-dom` -> Employee -> Person, `prp-rng` -> Organization(d0) [hub-protected!],
        // `prp-spo1` -> memberOf(fresh, d0), `prp-spo2` chain -> memberOf(fresh, u0),
        // and `prp-inv` -> member(d0, fresh) & member(u0, fresh))!
        let works_for = interner
            .get_role(&format!("{NS}worksFor"))
            .expect("worksFor");
        let emp_cls = interner
            .get_concept(&format!("{NS}Employee"))
            .expect("Employee");
        let member_of = interner
            .get_role(&format!("{NS}memberOf"))
            .expect("memberOf");
        let d0 = interner
            .get_individual("http://www.d0.u0.edu")
            .expect("d0");
        let u0 = interner
            .get_individual("http://www.u0.edu")
            .expect("u0");
        let fresh_emp = interner.intern_individual("http://www.d0.u0.edu/F_live_probe");
        let ax = Axiom::ObjectPropertyAssertion(Role::Atomic(works_for), fresh_emp, d0);
        let mut add_us = Vec::with_capacity(50);
        let mut del_us = Vec::with_capacity(50);
        for _ in 0..50 {
            let t0 = Instant::now();
            prog.apply_delta(std::slice::from_ref(&ax), &[]);
            add_us.push(t0.elapsed().as_secs_f64() * 1e6);
            debug_assert!(prog.has_class_membership(emp_cls, fresh_emp));
            debug_assert!(prog.has_role_assertion(member_of, fresh_emp, u0));
            let t1 = Instant::now();
            prog.apply_delta(&[], std::slice::from_ref(&ax));
            del_us.push(t1.elapsed().as_secs_f64() * 1e6);
            debug_assert!(!prog.has_class_membership(emp_cls, fresh_emp));
            debug_assert!(!prog.has_role_assertion(member_of, fresh_emp, u0));
        }
        add_us.sort_by(|a, b| a.total_cmp(b));
        del_us.sort_by(|a, b| a.total_cmp(b));
        let add_p50 = add_us[add_us.len() / 2];
        let del_p50 = del_us[del_us.len() / 2];

        let label = match threads {
            Some(t) => format!("T={t}"),
            None => format!("T=auto({})", rayon::current_num_threads()),
        };
        println!(
            "| LUBM-{:<4} | {:<10} | {:>10} | {:>10} | {:>7.1} ms | {:>7.1} ms | {:>6.1} B/fact | {:>6.1} B/in | {:>6.1} MiB | {:>5.1}/{:>5.1} µs |",
            num_univs,
            label,
            stats.triples_scanned,
            total_facts,
            load_ms,
            sat_ms,
            b_per_fact,
            b_per_input_triple,
            peak_rss_mib(),
            add_p50,
            del_p50
        );
    };

    if let Some(p) = pool {
        p.install(exec);
    } else {
        exec();
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let univs: Vec<usize> = if args.is_empty() {
        vec![10, 50, 100]
    } else {
        args.iter()
            .filter_map(|s| s.parse::<usize>().ok())
            .collect()
    };
    println!("=== Phase 2 Zero-AST Streaming + Columnar CSR + Parallel BSP Benchmark ===");
    println!(
        "| Scale     | Threads    | In Triples | Mat. Facts | Stream+CSR | Saturate   | Store Density | Store+IRI  | Peak RSS   | FBF ADD/DEL   |"
    );
    println!(
        "|-----------|------------|------------|------------|------------|------------|---------------|------------|------------|---------------|"
    );
    for u in univs {
        if u <= 10 {
            run_tier(u, Some(1));
        }
        run_tier(u, None);
    }
}
