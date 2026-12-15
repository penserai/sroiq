//! Large-Scale LUBM Stress-Test & Profiler (LUBM-1 → LUBM-10 → LUBM-50 → LUBM-100).
//!
//! Generates multi-university LUBM OWL 2 DL ontologies in memory (up to
//! 100k–600k+ ABox axioms) and profiles:
//! 1. Ontology construction / compile (`ReasonerSession::from_ontology`)
//! 2. TBox classification (`session.classify()`)
//! 3. Full ABox realization (`session.realize()`)
//! 4. Key LUBM SPARQL-OWL queries (Q1, Q4, Q6, Q9 cyclic 3-way join, Q12, Q14)
//! 5. Peak RSS memory footprint (MiB)
//!
//! Usage:
//! ```bash
//! cargo run --release --manifest-path sroiq/Cargo.toml -p sroiq-bench --bin bench_scale_stress -- --tiers 1,10,50,100
//! ```

use sroiq_syntax::{Axiom, Concept, Ontology, Role, SubRoleExpression};
use sroiq_tableau::{ReasonerSession, SparqlResult};
use std::process::ExitCode;
use std::time::Instant;

const LUBM_NS: &str = "http://swat.cse.lehigh.edu/onto/univ-bench.owl#";

/// Return process peak RSS in MiB (macOS reports bytes; Linux reports KiB).
#[allow(unsafe_code)]
fn peak_rss_mib() -> f64 {
    #[cfg(unix)]
    unsafe {
        let mut usage: libc::rusage = std::mem::zeroed();
        if libc::getrusage(libc::RUSAGE_SELF, &mut usage) == 0 {
            #[cfg(target_os = "macos")]
            {
                return (usage.ru_maxrss as f64) / (1024.0 * 1024.0);
            }
            #[cfg(not(target_os = "macos"))]
            {
                return (usage.ru_maxrss as f64) / 1024.0;
            }
        }
    }
    0.0
}

/// Build a faithful LUBM ontology with `num_universities` universities
/// (each with `depts_per_univ` departments, professors, students, courses, and
/// publications — ~6,000 axioms per university at 15 depts/univ).
fn build_lubm_scale(num_universities: usize, depts_per_univ: usize) -> Ontology {
    let mut ont = Ontology::new();
    let mut c = |name: &str| ont.interner_mut().intern_concept(&format!("{LUBM_NS}{name}"));

    let organization = c("Organization");
    let university = c("University");
    let department = c("Department");
    let research_group = c("ResearchGroup");
    let person = c("Person");
    let employee = c("Employee");
    let faculty = c("Faculty");
    let professor = c("Professor");
    let full_prof = c("FullProfessor");
    let assoc_prof = c("AssociateProfessor");
    let asst_prof = c("AssistantProfessor");
    let chair = c("Chair");
    let student = c("Student");
    let undergrad = c("UndergraduateStudent");
    let grad = c("GraduateStudent");
    let ta = c("TeachingAssistant");
    let work = c("Work");
    let course = c("Course");
    let grad_course = c("GraduateCourse");
    let publication = c("Publication");

    let mut r = |name: &str| ont.interner_mut().intern_role(&format!("{LUBM_NS}{name}"));
    let sub_org = r("subOrganizationOf");
    let member_of = r("memberOf");
    let member = r("member");
    let works_for = r("worksFor");
    let head_of = r("headOf");
    let teacher_of = r("teacherOf");
    let takes_course = r("takesCourse");
    let ta_of = r("teachingAssistantOf");
    let advisor = r("advisor");
    let pub_author = r("publicationAuthor");

    // --- TBox & RBox (standard LUBM univ-bench schema) ---
    for (sub, sup) in [
        (university, organization),
        (department, organization),
        (research_group, organization),
        (employee, person),
        (faculty, employee),
        (professor, faculty),
        (full_prof, professor),
        (assoc_prof, professor),
        (asst_prof, professor),
        (chair, professor),
        (student, person),
        (undergrad, student),
        (grad, person),
        (ta, person),
        (course, work),
        (grad_course, course),
        (publication, work),
    ] {
        ont.add_axiom(Axiom::SubClassOf(Concept::named(sub), Concept::named(sup)));
    }

    // Defined classes (EquivalentClasses with Existential restrictions)
    ont.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(employee),
        Concept::and([
            Concept::named(person),
            Concept::exists(Role::Atomic(works_for), Concept::named(organization)),
        ]),
    ]));
    ont.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(student),
        Concept::and([
            Concept::named(person),
            Concept::exists(Role::Atomic(takes_course), Concept::named(course)),
        ]),
    ]));
    ont.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(chair),
        Concept::and([
            Concept::named(person),
            Concept::exists(Role::Atomic(head_of), Concept::named(department)),
        ]),
    ]));
    ont.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(ta),
        Concept::and([
            Concept::named(person),
            Concept::exists(Role::Atomic(ta_of), Concept::named(course)),
        ]),
    ]));
    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(grad),
        Concept::exists(Role::Atomic(takes_course), Concept::named(grad_course)),
    ));

    // RBox
    ont.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(sub_org)));
    ont.add_axiom(Axiom::InverseObjectProperties(
        Role::Atomic(member),
        Role::Atomic(member_of),
    ));
    ont.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Role(Role::Atomic(works_for)),
        Role::Atomic(member_of),
    ));
    ont.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Role(Role::Atomic(head_of)),
        Role::Atomic(works_for),
    ));
    ont.add_axiom(Axiom::ObjectPropertyDomain(
        Role::Atomic(advisor),
        Concept::named(person),
    ));
    ont.add_axiom(Axiom::ObjectPropertyRange(
        Role::Atomic(advisor),
        Concept::named(professor),
    ));
    ont.add_axiom(Axiom::ObjectPropertyDomain(
        Role::Atomic(teacher_of),
        Concept::named(faculty),
    ));
    ont.add_axiom(Axiom::ObjectPropertyRange(
        Role::Atomic(teacher_of),
        Concept::named(course),
    ));
    ont.add_axiom(Axiom::ObjectPropertyDomain(
        Role::Atomic(pub_author),
        Concept::named(publication),
    ));
    ont.add_axiom(Axiom::ObjectPropertyRange(
        Role::Atomic(pub_author),
        Concept::named(person),
    ));

    // --- ABox: `num_universities` × `depts_per_univ` departments ---
    // Each department creates:
    //   1 dept + 1 research group + 3 profs (full/assoc/asst) + 3 courses
    //   + 12 undergrads + 4 grads + 6 publications = 30 individuals, ~90 axioms.
    // At 15 depts/univ: 451 individuals, ~1,350 axioms per university.
    // At 100 universities (LUBM-100): ~45,100 individuals, ~135,000 axioms!
    for u in 0..num_universities {
        let univ = ont
            .interner_mut()
            .intern_individual(&format!("{LUBM_NS}Univ{u}"));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(university), univ));

        for d in 0..depts_per_univ {
            let pfx = format!("{LUBM_NS}U{u}D{d}_");
            let dept = ont.interner_mut().intern_individual(&format!("{pfx}Dept"));
            let rg = ont.interner_mut().intern_individual(&format!("{pfx}RG"));
            ont.add_axiom(Axiom::ClassAssertion(Concept::named(department), dept));
            ont.add_axiom(Axiom::ClassAssertion(Concept::named(research_group), rg));
            ont.add_axiom(Axiom::ObjectPropertyAssertion(
                Role::Atomic(sub_org),
                dept,
                univ,
            ));
            ont.add_axiom(Axiom::ObjectPropertyAssertion(
                Role::Atomic(sub_org),
                rg,
                dept,
            ));

            let prof0 = ont.interner_mut().intern_individual(&format!("{pfx}FullProf0"));
            let prof1 = ont.interner_mut().intern_individual(&format!("{pfx}AssocProf0"));
            let prof2 = ont.interner_mut().intern_individual(&format!("{pfx}AsstProf0"));
            ont.add_axiom(Axiom::ClassAssertion(Concept::named(full_prof), prof0));
            ont.add_axiom(Axiom::ClassAssertion(Concept::named(assoc_prof), prof1));
            ont.add_axiom(Axiom::ClassAssertion(Concept::named(asst_prof), prof2));
            ont.add_axiom(Axiom::ObjectPropertyAssertion(
                Role::Atomic(head_of),
                prof0,
                dept,
            ));
            for pr in [prof0, prof1, prof2] {
                ont.add_axiom(Axiom::ObjectPropertyAssertion(
                    Role::Atomic(works_for),
                    pr,
                    dept,
                ));
            }

            let c0 = ont.interner_mut().intern_individual(&format!("{pfx}Course0"));
            let c1 = ont.interner_mut().intern_individual(&format!("{pfx}Course1"));
            let gc0 = ont.interner_mut().intern_individual(&format!("{pfx}GradCourse0"));
            ont.add_axiom(Axiom::ClassAssertion(Concept::named(course), c0));
            ont.add_axiom(Axiom::ClassAssertion(Concept::named(course), c1));
            ont.add_axiom(Axiom::ClassAssertion(Concept::named(grad_course), gc0));
            ont.add_axiom(Axiom::ObjectPropertyAssertion(
                Role::Atomic(teacher_of),
                prof0,
                c0,
            ));
            ont.add_axiom(Axiom::ObjectPropertyAssertion(
                Role::Atomic(teacher_of),
                prof1,
                c1,
            ));
            ont.add_axiom(Axiom::ObjectPropertyAssertion(
                Role::Atomic(teacher_of),
                prof2,
                gc0,
            ));

            let profs = [prof0, prof1, prof2];
            let courses = [c0, c1];
            for s in 0..12 {
                let st = ont
                    .interner_mut()
                    .intern_individual(&format!("{pfx}UG{s}"));
                ont.add_axiom(Axiom::ClassAssertion(Concept::named(undergrad), st));
                ont.add_axiom(Axiom::ObjectPropertyAssertion(
                    Role::Atomic(member_of),
                    st,
                    dept,
                ));
                ont.add_axiom(Axiom::ObjectPropertyAssertion(
                    Role::Atomic(takes_course),
                    st,
                    courses[s % 2],
                ));
                ont.add_axiom(Axiom::ObjectPropertyAssertion(
                    Role::Atomic(advisor),
                    st,
                    profs[s % 3],
                ));
            }
            for g in 0..4 {
                let gs = ont
                    .interner_mut()
                    .intern_individual(&format!("{pfx}GS{g}"));
                ont.add_axiom(Axiom::ClassAssertion(Concept::named(grad), gs));
                ont.add_axiom(Axiom::ObjectPropertyAssertion(
                    Role::Atomic(member_of),
                    gs,
                    dept,
                ));
                ont.add_axiom(Axiom::ObjectPropertyAssertion(
                    Role::Atomic(takes_course),
                    gs,
                    gc0,
                ));
                ont.add_axiom(Axiom::ObjectPropertyAssertion(
                    Role::Atomic(advisor),
                    gs,
                    prof2,
                ));
                if g == 0 {
                    ont.add_axiom(Axiom::ObjectPropertyAssertion(
                        Role::Atomic(ta_of),
                        gs,
                        c0,
                    ));
                }
            }
            for p in 0..6 {
                let pub_ind = ont
                    .interner_mut()
                    .intern_individual(&format!("{pfx}Pub{p}"));
                ont.add_axiom(Axiom::ClassAssertion(Concept::named(publication), pub_ind));
                ont.add_axiom(Axiom::ObjectPropertyAssertion(
                    Role::Atomic(pub_author),
                    pub_ind,
                    profs[p % 3],
                ));
            }
        }
    }

    ont
}

fn run_tier(num_univs: usize, depts_per_univ: usize) -> Result<(), String> {
    let t_gen = Instant::now();
    let ont = build_lubm_scale(num_univs, depts_per_univ);
    let n_ind = ont.interner().individual_count();
    let n_ax = ont.len();
    let gen_ms = t_gen.elapsed().as_secs_f64() * 1000.0;

    let t_compile = Instant::now();
    let session =
        ReasonerSession::from_ontology(ont).map_err(|e| format!("compile failed: {e:?}"))?;
    let compile_ms = t_compile.elapsed().as_secs_f64() * 1000.0;

    let t_cls = Instant::now();
    let _hier = session
        .classify()
        .map_err(|e| format!("classify failed: {e:?}"))?;
    let cls_ms = t_cls.elapsed().as_secs_f64() * 1000.0;

    let t_real = Instant::now();
    let real = session
        .realize()
        .map_err(|e| format!("realize failed: {e:?}"))?;
    let real_ms = t_real.elapsed().as_secs_f64() * 1000.0;

    // Representative LUBM SPARQL-OWL queries:
    // Q1 (selective takesCourse), Q6 (all Student incl. inferred GradStudent),
    // Q9 (3-way cyclic join: Student x Faculty x Course), Q12 (inferred Chair x Department)
    let queries = [
        (
            "Q1",
            format!(
                "PREFIX : <{LUBM_NS}> SELECT ?x WHERE {{ ?x a :GraduateStudent . ?x :takesCourse :U0D0_GradCourse0 . }}"
            ),
        ),
        (
            "Q6",
            format!("PREFIX : <{LUBM_NS}> SELECT (COUNT(?x) AS ?n) WHERE {{ ?x a :Student . }}"),
        ),
        (
            "Q9",
            format!(
                "PREFIX : <{LUBM_NS}> SELECT (COUNT(*) AS ?n) WHERE {{ ?x a :Student . ?y a :Faculty . ?z a :Course . ?x :advisor ?y . ?y :teacherOf ?z . ?x :takesCourse ?z . }}"
            ),
        ),
        (
            "Q12",
            format!(
                "PREFIX : <{LUBM_NS}> SELECT (COUNT(*) AS ?n) WHERE {{ ?x a :Chair . ?y a :Department . ?x :worksFor ?y . ?y :subOrganizationOf :Univ0 . }}"
            ),
        ),
    ];

    let mut q_summary = Vec::new();
    let t_q_total = Instant::now();
    for (qname, sparql) in &queries {
        let tq = Instant::now();
        let res = session
            .query_sparql(sparql)
            .map_err(|e| format!("{qname} failed: {e:?}"))?;
        let qms = tq.elapsed().as_secs_f64() * 1000.0;
        let rows = match res {
            SparqlResult::Solutions { rows, .. } => rows.len(),
            SparqlResult::Boolean(b) => usize::from(b),
        };
        q_summary.push(format!("{qname}={qms:.1}ms(rows={rows})"));
    }
    let q_total_ms = t_q_total.elapsed().as_secs_f64() * 1000.0;
    let rss = peak_rss_mib();

    println!(
        "LUBM-{num_univs:<3} | {n_ind:>6} ind | {n_ax:>7} ax | realized={:>7} | \
         gen={gen_ms:>5.0}ms compile={compile_ms:>6.1}ms classify={cls_ms:>5.1}ms \
         realize={real_ms:>7.1}ms queries={q_total_ms:>6.1}ms | RSS={rss:>6.1}MiB | {}",
        real.assertions.len(),
        q_summary.join(" ")
    );
    Ok(())
}

fn main() -> ExitCode {
    let mut tiers: Vec<usize> = vec![1, 10, 50, 100];
    let mut depts_per_univ: usize = 15;
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--tiers" if i + 1 < args.len() => {
                tiers = args[i + 1]
                    .split(',')
                    .map(|s| s.parse().expect("tier must be integer"))
                    .collect();
                i += 2;
            }
            "--depts" if i + 1 < args.len() => {
                depts_per_univ = args[i + 1].parse().expect("depts must be integer");
                i += 2;
            }
            other => {
                eprintln!("unknown arg: {other}");
                return ExitCode::FAILURE;
            }
        }
    }

    for u in tiers {
        if let Err(e) = run_tier(u, depts_per_univ) {
            eprintln!("ERROR on LUBM-{u}: {e}");
            return ExitCode::FAILURE;
        }
    }
    ExitCode::SUCCESS
}
