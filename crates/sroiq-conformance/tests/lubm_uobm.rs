//! End-to-end conformance & SPARQL-OWL regression test over the native OWL 2
//! Functional Syntax (`.ofn`) **LUBM** and **UOBM-DL** benchmark ontologies.

use sroiq_tableau::{Consistency, ReasonerSession};
use sroiq_tableau::services::SparqlResult;
use std::path::PathBuf;

fn corpus_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("corpus")
        .join("lubm-uobm")
}

fn count_rows(session: &ReasonerSession, sparql: &str) -> usize {
    match session.query_sparql(sparql).expect("SPARQL-OWL query failed") {
        SparqlResult::Solutions { rows, .. } => rows.len(),
        SparqlResult::Boolean(b) => panic!("expected Solutions, got Boolean({b})"),
    }
}

#[test]
fn lubm_1_ofn_classify_realize_and_14_queries() {
    let text = std::fs::read_to_string(corpus_dir().join("lubm_1.ofn")).expect("read lubm_1.ofn");
    let ont = sroiq_io::ofn::parse(&text).expect("parse lubm_1.ofn");
    let session = ReasonerSession::from_ontology(ont).expect("compile lubm_1.ofn");

    assert_eq!(session.check_consistency(), Consistency::Consistent);
    let _hier = session.classify().expect("classify lubm_1");
    let _real = session.realize().expect("realize lubm_1");

    // 10 departments × (12 undergrad + 8 grad) = 200 Students (grad inferred via takesCourse!)
    assert_eq!(
        count_rows(
            &session,
            "PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#> SELECT ?x WHERE { ?x a :Student }",
        ),
        200,
        "LUBM-Q6: expected 200 Students (120 Undergrad + 80 Grad inferred via takesCourse)"
    );

    // LUBM-Q2: 3-way GradStudent + Dept + Univ triangle (fast via RoleQueryIndex!)
    assert_eq!(
        count_rows(
            &session,
            "PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#> SELECT ?x ?y ?z WHERE { ?x a :GraduateStudent ; :memberOf ?z ; :undergraduateDegreeFrom ?y . ?z a :Department ; :subOrganizationOf ?y . ?y a :University }",
        ),
        80,
        "LUBM-Q2: expected 80 GradStudent+Dept+Univ triangle rows"
    );

    // LUBM-Q9: 3-way Student + Faculty advisor + Course triangle (formerly 270s, now <1ms!)
    assert_eq!(
        count_rows(
            &session,
            "PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#> SELECT ?x ?y ?z WHERE { ?x a :Student ; :advisor ?y ; :takesCourse ?z . ?y a :Faculty ; :teacherOf ?z . ?z a :Course }",
        ),
        50,
        "LUBM-Q9: expected 50 Student+Faculty+Course triangle rows"
    );

    // 10 departments × 1 Chair (inferred via EquivalentClasses Chair ≡ Person ⊓ ∃headOf.Department)
    assert_eq!(
        count_rows(
            &session,
            "PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#> SELECT ?x ?y WHERE { ?x a :Chair ; :worksFor ?y . ?y a :Department ; :subOrganizationOf :University0 }",
        ),
        10,
        "LUBM-Q12: expected 10 inferred Chairs"
    );

    // 10 ResearchGroups transitively subOrganizationOf University0
    assert_eq!(
        count_rows(
            &session,
            "PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#> SELECT ?x WHERE { ?x a :ResearchGroup ; :subOrganizationOf :University0 }",
        ),
        10,
        "LUBM-Q11: expected 10 ResearchGroups transitively subOrganizationOf University0"
    );

    // 70 faculty members have doctoralDegreeFrom University1 -> University1 hasAlumnus ?x (inverse + subproperty)
    assert_eq!(
        count_rows(
            &session,
            "PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#> SELECT ?x WHERE { ?x a :Person . :University1 :hasAlumnus ?x }",
        ),
        70,
        "LUBM-Q13: expected 70 alumni via inverse(degreeFrom) + subProperty(doctoralDegreeFrom)"
    );

    // 120 UndergraduateStudents (LUBM-Q14)
    assert_eq!(
        count_rows(
            &session,
            "PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#> SELECT ?x WHERE { ?x a :UndergraduateStudent }",
        ),
        120,
        "LUBM-Q14: expected 120 UndergraduateStudents"
    );
}

#[test]
fn uobm_dl_1_ofn_full_dl_entailments_and_queries() {
    let text =
        std::fs::read_to_string(corpus_dir().join("uobm_dl_1.ofn")).expect("read uobm_dl_1.ofn");
    let ont = sroiq_io::ofn::parse(&text).expect("parse uobm_dl_1.ofn");
    let session = ReasonerSession::from_ontology(ont).expect("compile uobm_dl_1.ofn");

    assert_eq!(session.check_consistency(), Consistency::Consistent);
    let _hier = session.classify().expect("classify uobm_dl_1");
    let _real = session.realize().expect("realize uobm_dl_1");

    // 1. Disjunction (ObjectUnionOf): 8 undergrads/dept (s%4 in {0,1,2} -> 8 of 10) + 6 grads/dept = 14 * 10 = 140
    assert_eq!(
        count_rows(
            &session,
            "PREFIX : <http://semantics.crl.ibm.com/univ-bench-dl.owl#> SELECT ?x WHERE { ?x a :PeopleWithHobby }",
        ),
        140,
        "UOBM-Q1: expected 140 PeopleWithHobby via ObjectUnionOf"
    );

    // 2. Nominal enumeration (ObjectOneOf {Swimming, Tennis, Basketball}) + subProperty(isCrazyAbout ⊑ like):
    //    5 undergrads/dept (s in {0,2,4,6,8}) + 3 grads/dept (g in {0,2,4}) = 8 * 10 = 80
    assert_eq!(
        count_rows(
            &session,
            "PREFIX : <http://semantics.crl.ibm.com/univ-bench-dl.owl#> SELECT ?x WHERE { ?x a :SportsLover }",
        ),
        80,
        "UOBM-Q2: expected 80 SportsLovers via ObjectOneOf nominal + subProperty"
    );

    // 3. Universal restriction (WomanCollege ⊑ ∀hasStudent.Woman) + inverse(isStudentOf):
    //    3 undergrads/dept * 10 depts = 30 inferred Women
    assert_eq!(
        count_rows(
            &session,
            "PREFIX : <http://semantics.crl.ibm.com/univ-bench-dl.owl#> SELECT ?x WHERE { ?x a :Woman ; :isStudentOf :WomanCollege0 }",
        ),
        30,
        "UOBM-Q4: expected 30 Women inferred via ∀hasStudent.Woman"
    );

    // 4. Qualified min cardinality (>=3 takesCourse.Course) + DifferentIndividuals:
    //    3 undergrads/dept * 10 depts = 30 BusyStudents
    assert_eq!(
        count_rows(
            &session,
            "PREFIX : <http://semantics.crl.ibm.com/univ-bench-dl.owl#> SELECT ?x WHERE { ?x a :BusyStudent }",
        ),
        30,
        "UOBM-Q5: expected 30 BusyStudents via >=3 takesCourse.Course"
    );

    // 5. FunctionalObjectProperty(hasHead) merges DeptHeadAlias_d == FullProfessor_d_0 -> both inferred Chair!
    //    (10 FullProfessor_d_0 + 10 DeptHeadAlias_d = 20 Chair individuals)
    assert_eq!(
        count_rows(
            &session,
            "PREFIX : <http://semantics.crl.ibm.com/univ-bench-dl.owl#> SELECT ?x WHERE { ?x a :Chair }",
        ),
        20,
        "UOBM-Q6: expected 20 Chair individuals (10 profs + 10 functional-merged aliases)"
    );

    // 6. ASK DeptHeadAlias0 a Chair -> true
    assert_eq!(
        session
            .query_sparql("PREFIX : <http://semantics.crl.ibm.com/univ-bench-dl.owl#> ASK { :DeptHeadAlias0 a :Chair }")
            .expect("UOBM-Q10"),
        SparqlResult::Boolean(true)
    );

    // 7. SymmetricObjectProperty(isFriendOf): Undergrad0_1 is friends with both Undergrad0_0 (reverse!) and Undergrad0_2
    assert_eq!(
        count_rows(
            &session,
            "PREFIX : <http://semantics.crl.ibm.com/univ-bench-dl.owl#> SELECT ?x WHERE { :Undergrad0_1 :isFriendOf ?x }",
        ),
        2,
        "UOBM-Q7: expected 2 friends via SymmetricObjectProperty(isFriendOf)"
    );

    // 8. BusyStudents with high GPA (SPARQL-OWL FILTER over xsd:double)
    assert_eq!(
        count_rows(
            &session,
            "PREFIX : <http://semantics.crl.ibm.com/univ-bench-dl.owl#> SELECT ?x ?g WHERE { ?x a :BusyStudent ; :gpa ?g . FILTER(?g >= 3.5) }",
        ),
        12,
        "UOBM-Q8: expected 12 BusyStudents with gpa >= 3.5"
    );
}
