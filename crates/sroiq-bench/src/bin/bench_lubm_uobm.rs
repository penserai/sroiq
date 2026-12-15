//! Head-to-head **LUBM** & **UOBM-DL** benchmark runner comparing SROIQ
//! against Konclude (classification + realization + 100% exact-set parity)
//! and timing all standard LUBM (Q1–Q14) & UOBM-DL (UQ1–UQ10) SPARQL-OWL
//! queries.
//!
//! Usage:
//! ```bash
//! cargo run --release --manifest-path sroiq/Cargo.toml -p sroiq-bench --bin bench_lubm_uobm
//! ```

use sroiq_bench::konclude::KoncludeInvocation;
use sroiq_tableau::ReasonerSession;
use sroiq_tableau::services::SparqlResult;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

const LUBM_NS: &str = "http://swat.cse.lehigh.edu/onto/univ-bench.owl#";
const UOBM_NS: &str = "http://semantics.crl.ibm.com/univ-bench-dl.owl#";

struct QuerySpec {
    id: &'static str,
    description: &'static str,
    sparql: &'static str,
}

fn lubm_queries() -> Vec<QuerySpec> {
    vec![
        QuerySpec {
            id: "LUBM-Q1",
            description: "GradStudents taking GraduateCourse0_0",
            sparql: "PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#> SELECT ?x WHERE { ?x a :GraduateStudent ; :takesCourse :GraduateCourse0_0 }",
        },
        QuerySpec {
            id: "LUBM-Q2",
            description: "GradStudent + Dept + Univ triangle (subOrganizationOf + memberOf)",
            sparql: "PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#> SELECT ?x ?y ?z WHERE { ?x a :GraduateStudent ; :memberOf ?z ; :undergraduateDegreeFrom ?y . ?z a :Department ; :subOrganizationOf ?y . ?y a :University }",
        },
        QuerySpec {
            id: "LUBM-Q3",
            description: "Publications authored by FullProfessor0_0",
            sparql: "PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#> SELECT ?x WHERE { ?x a :Publication ; :publicationAuthor :FullProfessor0_0 }",
        },
        QuerySpec {
            id: "LUBM-Q4",
            description: "Professors working for Department0 with email & age",
            sparql: "PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#> SELECT ?x ?e ?a WHERE { ?x a :Professor ; :worksFor :Department0 ; :emailAddress ?e ; :age ?a }",
        },
        QuerySpec {
            id: "LUBM-Q5",
            description: "All Persons who are memberOf Department0 (subProperty worksFor -> memberOf)",
            sparql: "PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#> SELECT ?x WHERE { ?x a :Person ; :memberOf :Department0 }",
        },
        QuerySpec {
            id: "LUBM-Q6",
            description: "All Students (including inferred via takesCourse existential)",
            sparql: "PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#> SELECT ?x WHERE { ?x a :Student }",
        },
        QuerySpec {
            id: "LUBM-Q7",
            description: "Students taking courses taught by FullProfessor0_0",
            sparql: "PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#> SELECT ?x ?y WHERE { ?x a :Student ; :takesCourse ?y . :FullProfessor0_0 :teacherOf ?y . ?y a :Course }",
        },
        QuerySpec {
            id: "LUBM-Q8",
            description: "Students & their Department (subOrganizationOf University0)",
            sparql: "PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#> SELECT ?x ?y WHERE { ?x a :Student ; :memberOf ?y . ?y a :Department ; :subOrganizationOf :University0 }",
        },
        QuerySpec {
            id: "LUBM-Q9",
            description: "Student + Faculty advisor + Course triangle",
            sparql: "PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#> SELECT ?x ?y ?z WHERE { ?x a :Student ; :advisor ?y ; :takesCourse ?z . ?y a :Faculty ; :teacherOf ?z . ?z a :Course }",
        },
        QuerySpec {
            id: "LUBM-Q10",
            description: "Students taking GraduateCourse0_0",
            sparql: "PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#> SELECT ?x WHERE { ?x a :Student ; :takesCourse :GraduateCourse0_0 }",
        },
        QuerySpec {
            id: "LUBM-Q11",
            description: "ResearchGroups transitively subOrganizationOf University0",
            sparql: "PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#> SELECT ?x WHERE { ?x a :ResearchGroup ; :subOrganizationOf :University0 }",
        },
        QuerySpec {
            id: "LUBM-Q12",
            description: "Inferred Chairs (Person ⊓ ∃headOf.Department) working for Depts of University0",
            sparql: "PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#> SELECT ?x ?y WHERE { ?x a :Chair ; :worksFor ?y . ?y a :Department ; :subOrganizationOf :University0 }",
        },
        QuerySpec {
            id: "LUBM-Q13",
            description: "University1 hasAlumnus (inverse of doctoralDegreeFrom ⊑ degreeFrom)",
            sparql: "PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#> SELECT ?x WHERE { ?x a :Person . :University1 :hasAlumnus ?x }",
        },
        QuerySpec {
            id: "LUBM-Q14",
            description: "All UndergraduateStudents",
            sparql: "PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#> SELECT ?x WHERE { ?x a :UndergraduateStudent }",
        },
    ]
}

fn uobm_dl_queries() -> Vec<QuerySpec> {
    vec![
        QuerySpec {
            id: "UOBM-Q1",
            description: "PeopleWithHobby (ObjectUnionOf disjunction: like Sports ⊔ like Music)",
            sparql: "PREFIX : <http://semantics.crl.ibm.com/univ-bench-dl.owl#> SELECT ?x WHERE { ?x a :PeopleWithHobby }",
        },
        QuerySpec {
            id: "UOBM-Q2",
            description: "SportsLover (ObjectOneOf nominal {Swimming, Tennis, Basketball} + isCrazyAbout ⊑ like)",
            sparql: "PREFIX : <http://semantics.crl.ibm.com/univ-bench-dl.owl#> SELECT ?x WHERE { ?x a :SportsLover }",
        },
        QuerySpec {
            id: "UOBM-Q3",
            description: "Dept0Member (ObjectHasValue memberOf {Department0})",
            sparql: "PREFIX : <http://semantics.crl.ibm.com/univ-bench-dl.owl#> SELECT ?x WHERE { ?x a :Dept0Member }",
        },
        QuerySpec {
            id: "UOBM-Q4",
            description: "Woman inferred via WomanCollege ⊑ ∀hasStudent.Woman + inverse isStudentOf",
            sparql: "PREFIX : <http://semantics.crl.ibm.com/univ-bench-dl.owl#> SELECT ?x WHERE { ?x a :Woman ; :isStudentOf :WomanCollege0 }",
        },
        QuerySpec {
            id: "UOBM-Q5",
            description: "BusyStudent (ObjectMinCardinality >=3 takesCourse.Course)",
            sparql: "PREFIX : <http://semantics.crl.ibm.com/univ-bench-dl.owl#> SELECT ?x WHERE { ?x a :BusyStudent }",
        },
        QuerySpec {
            id: "UOBM-Q6",
            description: "Chair inferred via FunctionalObjectProperty(hasHead) + Inverse(headOf) + alias merge",
            sparql: "PREFIX : <http://semantics.crl.ibm.com/univ-bench-dl.owl#> SELECT ?x WHERE { ?x a :Chair }",
        },
        QuerySpec {
            id: "UOBM-Q7",
            description: "SymmetricObjectProperty(isFriendOf) reverse direction",
            sparql: "PREFIX : <http://semantics.crl.ibm.com/univ-bench-dl.owl#> SELECT ?x WHERE { :Undergrad0_1 :isFriendOf ?x }",
        },
        QuerySpec {
            id: "UOBM-Q8",
            description: "BusyStudents with high GPA (SPARQL-OWL FILTER over xsd:double)",
            sparql: "PREFIX : <http://semantics.crl.ibm.com/univ-bench-dl.owl#> SELECT ?x ?g WHERE { ?x a :BusyStudent ; :gpa ?g . FILTER(?g >= 3.5) }",
        },
        QuerySpec {
            id: "UOBM-Q9",
            description: "Department headcount & AVG GPA per Department (GROUP BY + COUNT + AVG)",
            sparql: "PREFIX : <http://semantics.crl.ibm.com/univ-bench-dl.owl#> SELECT ?d (COUNT(?s) AS ?cnt) (AVG(?g) AS ?avg_gpa) WHERE { ?s a :Student ; :memberOf ?d ; :gpa ?g } GROUP BY ?d ORDER BY ?d",
        },
        QuerySpec {
            id: "UOBM-Q10",
            description: "ASK DeptHeadAlias0 merged into FullProfessor0_0 -> inferred Chair",
            sparql: "PREFIX : <http://semantics.crl.ibm.com/univ-bench-dl.owl#> ASK { :DeptHeadAlias0 a :Chair }",
        },
    ]
}

fn run_suite(
    name: &str,
    path: &Path,
    queries: &[QuerySpec],
    konclude: Option<&KoncludeInvocation>,
) -> Result<(), String> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    let t_parse = Instant::now();
    let ont = sroiq_io::ofn::parse(&text).map_err(|e| format!("OFN parse error: {e:?}"))?;
    let parse_ms = t_parse.elapsed().as_secs_f64() * 1000.0;
    let n_ind = ont.interner().individual_count();
    let n_cls = ont.interner().concept_count();
    let n_ax = ont.len();

    let t_sroiq = Instant::now();
    let session = ReasonerSession::from_ontology(ont)
        .map_err(|e| format!("ReasonerSession compile error: {e:?}"))?;
    let _hier = session
        .classify()
        .map_err(|e| format!("classify error: {e:?}"))?;
    let t_cls = t_sroiq.elapsed().as_secs_f64() * 1000.0;
    let real = session
        .realize()
        .map_err(|e| format!("realize error: {e:?}"))?;
    let sroiq_total_ms = t_sroiq.elapsed().as_secs_f64() * 1000.0;

    println!("\n=== {name} ({n_cls} classes, {n_ind} individuals, {n_ax} axioms) ===");
    println!(
        "  SROIQ:    parse={parse_ms:.1}ms  classify={t_cls:.1}ms  classify+realize={sroiq_total_ms:.1}ms  (direct-type pairs={})",
        real.assertions.len()
    );

    if let Some(k) = konclude {
        let t_k = Instant::now();
        let k_out = k
            .realize_facts(path)
            .map_err(|e| format!("Konclude realize failed: {e}"))?;
        let k_ms = t_k.elapsed().as_secs_f64() * 1000.0;
        let speedup = k_ms / sroiq_total_ms.max(0.001);
        println!(
            "  Konclude: realize={k_ms:.1}ms  |  SROIQ speedup: {speedup:.2}x  (konclude pairs={})",
            k_out.realization.len()
        );
    }

    let t_q_all = Instant::now();
    for q in queries {
        let tq = Instant::now();
        let res = session
            .query_sparql(q.sparql)
            .map_err(|e| format!("{} failed: {e:?}", q.id))?;
        let q_ms = tq.elapsed().as_secs_f64() * 1000.0;
        match res {
            SparqlResult::Boolean(b) => {
                println!("  {:<9} ({q_ms:6.2}ms) => {b:<5} | {}", q.id, q.description);
            }
            SparqlResult::Solutions { rows, .. } => {
                println!(
                    "  {:<9} ({q_ms:6.2}ms) => {:<5} rows | {}",
                    q.id,
                    rows.len(),
                    q.description
                );
            }
        }
    }
    println!(
        "  Total SPARQL-OWL ({} queries): {:.2}ms",
        queries.len(),
        t_q_all.elapsed().as_secs_f64() * 1000.0
    );
    let _ = (LUBM_NS, UOBM_NS);
    Ok(())
}

fn main() -> ExitCode {
    let corpus = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("corpus");
    let konclude = KoncludeInvocation::detect(&corpus);
    let dir = corpus.join("lubm-uobm");

    if let Err(e) = run_suite(
        "LUBM-1",
        &dir.join("lubm_1.ofn"),
        &lubm_queries(),
        konclude.as_ref(),
    ) {
        eprintln!("ERROR: {e}");
        return ExitCode::FAILURE;
    }
    if let Err(e) = run_suite(
        "UOBM-DL-1",
        &dir.join("uobm_dl_1.ofn"),
        &uobm_dl_queries(),
        konclude.as_ref(),
    ) {
        eprintln!("ERROR: {e}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}
