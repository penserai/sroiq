//! Deterministic OWL 2 Functional Syntax (`.ofn`) generator for the
//! **LUBM** (Lehigh University Benchmark) and **UOBM-DL** (University Ontology
//! Benchmark — Full OWL 2 DL `SHOIN(D)` / `SROIQ(D)`) corpora.
//!
//! Usage:
//! ```bash
//! cargo run --release --manifest-path sroiq/Cargo.toml -p sroiq-bench --bin gen_lubm_uobm -- \
//!     --out-dir sroiq/corpus/lubm-uobm --departments 10
//! ```

use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;

const LUBM_NS: &str = "http://swat.cse.lehigh.edu/onto/univ-bench.owl#";
const UOBM_NS: &str = "http://semantics.crl.ibm.com/univ-bench-dl.owl#";
const XSD_NS: &str = "http://www.w3.org/2001/XMLSchema#";

fn main() {
    let mut out_dir = PathBuf::from("sroiq/corpus/lubm-uobm");
    let mut departments: usize = 5;
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--out-dir" if i + 1 < args.len() => {
                out_dir = PathBuf::from(&args[i + 1]);
                i += 2;
            }
            "--departments" if i + 1 < args.len() => {
                departments = args[i + 1]
                    .parse()
                    .expect("--departments must be a positive integer");
                i += 2;
            }
            other => panic!("unknown argument: {other}"),
        }
    }

    fs::create_dir_all(&out_dir).expect("create output directory");

    let lubm_ofn = generate_lubm(departments);
    let lubm_path = out_dir.join("lubm_1.ofn");
    fs::write(&lubm_path, &lubm_ofn).expect("write lubm_1.ofn");

    let uobm_ofn = generate_uobm_dl(departments);
    let uobm_path = out_dir.join("uobm_dl_1.ofn");
    fs::write(&uobm_path, &uobm_ofn).expect("write uobm_dl_1.ofn");

    println!(
        "Wrote {} ({} bytes) and {} ({} bytes) for {departments} departments",
        lubm_path.display(),
        lubm_ofn.len(),
        uobm_path.display(),
        uobm_ofn.len()
    );
}

fn generate_lubm(num_departments: usize) -> String {
    let mut out = String::with_capacity(256 * 1024);
    let _ = writeln!(out, "Prefix(:=<{LUBM_NS}>)");
    let _ = writeln!(out, "Prefix(xsd:=<{XSD_NS}>)");
    let _ = writeln!(out, "Ontology(<{LUBM_NS}benchmark>");

    // --- TBox & RBox (faithful LUBM univ-bench schema) ---
    let classes = [
        "Organization",
        "University",
        "Department",
        "ResearchGroup",
        "Institute",
        "Program",
        "Person",
        "Employee",
        "Faculty",
        "Professor",
        "FullProfessor",
        "AssociateProfessor",
        "AssistantProfessor",
        "Lecturer",
        "VisitingProfessor",
        "Chair",
        "Dean",
        "Director",
        "Student",
        "UndergraduateStudent",
        "GraduateStudent",
        "TeachingAssistant",
        "ResearchAssistant",
        "Work",
        "Course",
        "GraduateCourse",
        "Research",
        "Publication",
        "Article",
        "JournalArticle",
        "ConferencePaper",
        "TechnicalReport",
        "Book",
        "Manual",
        "Specification",
    ];
    for c in classes {
        let _ = writeln!(out, "  Declaration(Class(:{c}))");
    }

    let obj_props = [
        "subOrganizationOf",
        "memberOf",
        "member",
        "worksFor",
        "headOf",
        "affiliatedOrganizationOf",
        "teacherOf",
        "takesCourse",
        "teachingAssistantOf",
        "advisor",
        "publicationAuthor",
        "publicationResearch",
        "undergraduateDegreeFrom",
        "mastersDegreeFrom",
        "doctoralDegreeFrom",
        "degreeFrom",
        "hasAlumnus",
    ];
    for p in obj_props {
        let _ = writeln!(out, "  Declaration(ObjectProperty(:{p}))");
    }

    let data_props = ["name", "emailAddress", "telephone", "researchInterest", "age"];
    for dp in data_props {
        let _ = writeln!(out, "  Declaration(DataProperty(:{dp}))");
    }

    // Class hierarchy
    let subs = [
        ("University", "Organization"),
        ("Department", "Organization"),
        ("ResearchGroup", "Organization"),
        ("Institute", "Organization"),
        ("Program", "Organization"),
        ("Employee", "Person"),
        ("Faculty", "Employee"),
        ("Professor", "Faculty"),
        ("FullProfessor", "Professor"),
        ("AssociateProfessor", "Professor"),
        ("AssistantProfessor", "Professor"),
        ("Lecturer", "Faculty"),
        ("VisitingProfessor", "Professor"),
        ("Chair", "Professor"),
        ("Dean", "Professor"),
        ("Director", "Person"),
        ("Student", "Person"),
        ("UndergraduateStudent", "Student"),
        ("GraduateStudent", "Person"),
        ("ResearchAssistant", "Person"),
        ("TeachingAssistant", "Person"),
        ("Course", "Work"),
        ("GraduateCourse", "Course"),
        ("Research", "Work"),
        ("Article", "Publication"),
        ("JournalArticle", "Article"),
        ("ConferencePaper", "Article"),
        ("TechnicalReport", "Article"),
        ("Book", "Publication"),
        ("Manual", "Publication"),
        ("Specification", "Publication"),
    ];
    for (sub, sup) in subs {
        let _ = writeln!(out, "  SubClassOf(:{sub} :{sup})");
    }

    // Key LUBM equivalent-class definitions (require existential reasoning!)
    let _ = writeln!(
        out,
        "  EquivalentClasses(:Chair ObjectIntersectionOf(:Person ObjectSomeValuesFrom(:headOf :Department)))"
    );
    let _ = writeln!(
        out,
        "  EquivalentClasses(:Dean ObjectIntersectionOf(:Person ObjectSomeValuesFrom(:headOf :University)))"
    );
    let _ = writeln!(
        out,
        "  EquivalentClasses(:Student ObjectIntersectionOf(:Person ObjectSomeValuesFrom(:takesCourse :Course)))"
    );
    let _ = writeln!(
        out,
        "  EquivalentClasses(:Employee ObjectIntersectionOf(:Person ObjectSomeValuesFrom(:worksFor :Organization)))"
    );
    let _ = writeln!(
        out,
        "  EquivalentClasses(:TeachingAssistant ObjectIntersectionOf(:Person ObjectSomeValuesFrom(:teachingAssistantOf :Course)))"
    );
    let _ = writeln!(
        out,
        "  SubClassOf(:GraduateStudent ObjectSomeValuesFrom(:takesCourse :GraduateCourse))"
    );

    // RBox axioms
    let _ = writeln!(out, "  TransitiveObjectProperty(:subOrganizationOf)");
    let _ = writeln!(out, "  SubObjectPropertyOf(:worksFor :memberOf)");
    let _ = writeln!(out, "  SubObjectPropertyOf(:headOf :worksFor)");
    let _ = writeln!(out, "  InverseObjectProperties(:memberOf :member)");
    let _ = writeln!(out, "  InverseObjectProperties(:degreeFrom :hasAlumnus)");
    let _ = writeln!(out, "  SubObjectPropertyOf(:undergraduateDegreeFrom :degreeFrom)");
    let _ = writeln!(out, "  SubObjectPropertyOf(:mastersDegreeFrom :degreeFrom)");
    let _ = writeln!(out, "  SubObjectPropertyOf(:doctoralDegreeFrom :degreeFrom)");
    let _ = writeln!(out, "  ObjectPropertyDomain(:subOrganizationOf :Organization)");
    let _ = writeln!(out, "  ObjectPropertyRange(:subOrganizationOf :Organization)");
    let _ = writeln!(out, "  ObjectPropertyDomain(:teacherOf :Faculty)");
    let _ = writeln!(out, "  ObjectPropertyRange(:teacherOf :Course)");
    let _ = writeln!(out, "  ObjectPropertyDomain(:advisor :Person)");
    let _ = writeln!(out, "  ObjectPropertyRange(:advisor :Professor)");
    let _ = writeln!(out, "  ObjectPropertyDomain(:publicationAuthor :Publication)");
    let _ = writeln!(out, "  ObjectPropertyRange(:publicationAuthor :Person)");
    let _ = writeln!(out, "  ObjectPropertyDomain(:teachingAssistantOf :TeachingAssistant)");
    let _ = writeln!(out, "  ObjectPropertyRange(:teachingAssistantOf :Course)");

    // --- ABox generation ---
    let _ = writeln!(out, "  Declaration(NamedIndividual(:University0))");
    let _ = writeln!(out, "  ClassAssertion(:University :University0)");
    let _ = writeln!(out, "  Declaration(NamedIndividual(:University1))");
    let _ = writeln!(out, "  ClassAssertion(:University :University1)");

    for d in 0..num_departments {
        let dept = format!(":Department{d}");
        let rg = format!(":ResearchGroup{d}_0");
        let _ = writeln!(out, "  Declaration(NamedIndividual({dept}))");
        let _ = writeln!(out, "  ClassAssertion(:Department {dept})");
        let _ = writeln!(out, "  ObjectPropertyAssertion(:subOrganizationOf {dept} :University0)");
        let _ = writeln!(out, "  Declaration(NamedIndividual({rg}))");
        let _ = writeln!(out, "  ClassAssertion(:ResearchGroup {rg})");
        let _ = writeln!(out, "  ObjectPropertyAssertion(:subOrganizationOf {rg} {dept})");

        // Courses: 4 undergraduate + 3 graduate courses per department
        for c in 0..4 {
            let cid = format!(":Course{d}_{c}");
            let _ = writeln!(out, "  Declaration(NamedIndividual({cid}))");
            let _ = writeln!(out, "  ClassAssertion(:Course {cid})");
        }
        for c in 0..3 {
            let cid = format!(":GraduateCourse{d}_{c}");
            let _ = writeln!(out, "  Declaration(NamedIndividual({cid}))");
            let _ = writeln!(out, "  ClassAssertion(:GraduateCourse {cid})");
        }

        // Faculty: 2 Full, 2 Associate, 2 Assistant, 1 Lecturer per department
        let faculty_specs = [
            ("FullProfessor", 2),
            ("AssociateProfessor", 2),
            ("AssistantProfessor", 2),
            ("Lecturer", 1),
        ];
        let mut prof_idx = 0usize;
        for (role_cls, count) in faculty_specs {
            for k in 0..count {
                let fid = format!(":{role_cls}{d}_{k}");
                let _ = writeln!(out, "  Declaration(NamedIndividual({fid}))");
                let _ = writeln!(out, "  ClassAssertion(:{role_cls} {fid})");
                let _ = writeln!(out, "  ObjectPropertyAssertion(:worksFor {fid} {dept})");
                let _ = writeln!(
                    out,
                    "  ObjectPropertyAssertion(:doctoralDegreeFrom {fid} :University1)"
                );
                let _ = writeln!(
                    out,
                    "  DataPropertyAssertion(:emailAddress {fid} \"{role_cls}{d}_{k}@univ0.edu\"^^xsd:string)"
                );
                let age = 32 + ((d * 7 + prof_idx * 5) % 30);
                let _ = writeln!(out, "  DataPropertyAssertion(:age {fid} \"{age}\"^^xsd:integer)");

                if role_cls == "FullProfessor" && k == 0 {
                    // Chair inferred via EquivalentClasses(:Chair Person ⊓ ∃headOf.Department)
                    let _ = writeln!(out, "  ObjectPropertyAssertion(:headOf {fid} {dept})");
                }
                let course_ref = if prof_idx % 2 == 0 {
                    format!(":Course{d}_{}", prof_idx % 4)
                } else {
                    format!(":GraduateCourse{d}_{}", prof_idx % 3)
                };
                let _ = writeln!(out, "  ObjectPropertyAssertion(:teacherOf {fid} {course_ref})");

                // 2 publications per faculty member
                for p in 0..2 {
                    let pub_id = format!(":Publication{d}_{prof_idx}_{p}");
                    let pub_cls = if p == 0 { "JournalArticle" } else { "ConferencePaper" };
                    let _ = writeln!(out, "  Declaration(NamedIndividual({pub_id}))");
                    let _ = writeln!(out, "  ClassAssertion(:{pub_cls} {pub_id})");
                    let _ = writeln!(
                        out,
                        "  ObjectPropertyAssertion(:publicationAuthor {pub_id} {fid})"
                    );
                }
                prof_idx += 1;
            }
        }

        // 12 UndergraduateStudents per department
        for s in 0..12 {
            let sid = format!(":UndergraduateStudent{d}_{s}");
            let _ = writeln!(out, "  Declaration(NamedIndividual({sid}))");
            let _ = writeln!(out, "  ClassAssertion(:UndergraduateStudent {sid})");
            let _ = writeln!(out, "  ObjectPropertyAssertion(:memberOf {sid} {dept})");
            let advisor = format!(":AssistantProfessor{d}_{}", s % 2);
            let _ = writeln!(out, "  ObjectPropertyAssertion(:advisor {sid} {advisor})");
            let _ = writeln!(
                out,
                "  ObjectPropertyAssertion(:takesCourse {sid} :Course{d}_{})",
                s % 4
            );
            let _ = writeln!(
                out,
                "  ObjectPropertyAssertion(:takesCourse {sid} :Course{d}_{})",
                (s + 1) % 4
            );
            let age = 18 + (s % 5);
            let _ = writeln!(out, "  DataPropertyAssertion(:age {sid} \"{age}\"^^xsd:integer)");
        }

        // 8 GraduateStudents per department (half are also TeachingAssistants)
        for g in 0..8 {
            let gid = format!(":GraduateStudent{d}_{g}");
            let _ = writeln!(out, "  Declaration(NamedIndividual({gid}))");
            let _ = writeln!(out, "  ClassAssertion(:GraduateStudent {gid})");
            let _ = writeln!(out, "  ObjectPropertyAssertion(:memberOf {gid} {dept})");
            let _ = writeln!(
                out,
                "  ObjectPropertyAssertion(:undergraduateDegreeFrom {gid} :University0)"
            );
            let advisor = format!(":FullProfessor{d}_{}", g % 2);
            let _ = writeln!(out, "  ObjectPropertyAssertion(:advisor {gid} {advisor})");
            let _ = writeln!(
                out,
                "  ObjectPropertyAssertion(:takesCourse {gid} :GraduateCourse{d}_{})",
                g % 3
            );
            if g < 4 {
                let _ = writeln!(
                    out,
                    "  ObjectPropertyAssertion(:teachingAssistantOf {gid} :Course{d}_{})",
                    g % 4
                );
            }
            if g < 3 {
                // Co-authored publication with advisor (used by LUBM Q2 & Q4)
                let pub_id = format!(":GradPub{d}_{g}");
                let _ = writeln!(out, "  Declaration(NamedIndividual({pub_id}))");
                let _ = writeln!(out, "  ClassAssertion(:ConferencePaper {pub_id})");
                let _ = writeln!(
                    out,
                    "  ObjectPropertyAssertion(:publicationAuthor {pub_id} {gid})"
                );
                let _ = writeln!(
                    out,
                    "  ObjectPropertyAssertion(:publicationAuthor {pub_id} {advisor})"
                );
            }
            let age = 23 + (g % 7);
            let _ = writeln!(out, "  DataPropertyAssertion(:age {gid} \"{age}\"^^xsd:integer)");
        }
    }

    let _ = writeln!(out, ")");
    out
}

fn generate_uobm_dl(num_departments: usize) -> String {
    let mut out = String::with_capacity(256 * 1024);
    let _ = writeln!(out, "Prefix(:=<{UOBM_NS}>)");
    let _ = writeln!(out, "Prefix(xsd:=<{XSD_NS}>)");
    let _ = writeln!(out, "Ontology(<{UOBM_NS}benchmark>");

    // --- TBox & RBox (UOBM-DL full OWL 2 DL features) ---
    let classes = [
        "Organization",
        "University",
        "College",
        "WomanCollege",
        "Department",
        "ResearchGroup",
        "Person",
        "Man",
        "Woman",
        "Employee",
        "Faculty",
        "Professor",
        "FullProfessor",
        "AssociateProfessor",
        "AssistantProfessor",
        "Chair",
        "Student",
        "UndergraduateStudent",
        "GraduateStudent",
        "BusyStudent",
        "Dept0Member",
        "Interest",
        "Sports",
        "Music",
        "FeaturedSport",
        "PeopleWithHobby",
        "SportsLover",
        "Course",
        "GraduateCourse",
        "Science",
        "Engineering",
        "NonScienceStudent",
        "Publication",
        "JournalArticle",
    ];
    for c in classes {
        let _ = writeln!(out, "  Declaration(Class(:{c}))");
    }

    let obj_props = [
        "subOrganizationOf",
        "memberOf",
        "member",
        "worksFor",
        "headOf",
        "hasHead",
        "hasStudent",
        "isStudentOf",
        "takesCourse",
        "advisor",
        "like",
        "isCrazyAbout",
        "isFriendOf",
        "major",
        "publicationAuthor",
    ];
    for p in obj_props {
        let _ = writeln!(out, "  Declaration(ObjectProperty(:{p}))");
    }

    let data_props = ["age", "gpa", "credits"];
    for dp in data_props {
        let _ = writeln!(out, "  Declaration(DataProperty(:{dp}))");
    }

    // Nominals used in TBox (declare before TBox axioms for strict OFN)
    for ind in [
        "University0",
        "WomanCollege0",
        "Department0",
        "Swimming",
        "Tennis",
        "Basketball",
        "Jazz",
        "Classical",
        "Physics",
        "Literature",
    ] {
        let _ = writeln!(out, "  Declaration(NamedIndividual(:{ind}))");
    }

    // SubClass hierarchy
    let subs = [
        ("University", "Organization"),
        ("College", "Organization"),
        ("WomanCollege", "College"),
        ("Department", "Organization"),
        ("ResearchGroup", "Organization"),
        ("Man", "Person"),
        ("Woman", "Person"),
        ("Employee", "Person"),
        ("Faculty", "Employee"),
        ("Professor", "Faculty"),
        ("FullProfessor", "Professor"),
        ("AssociateProfessor", "Professor"),
        ("AssistantProfessor", "Professor"),
        ("Chair", "Professor"),
        ("Student", "Person"),
        ("UndergraduateStudent", "Student"),
        ("GraduateStudent", "Student"),
        ("Sports", "Interest"),
        ("Music", "Interest"),
        ("GraduateCourse", "Course"),
    ];
    for (sub, sup) in subs {
        let _ = writeln!(out, "  SubClassOf(:{sub} :{sup})");
    }

    // Disjointness (negation / clash semantics)
    let _ = writeln!(out, "  DisjointClasses(:Man :Woman)");
    let _ = writeln!(
        out,
        "  DisjointClasses(:UndergraduateStudent :GraduateStudent)"
    );
    let _ = writeln!(out, "  DisjointClasses(:Science :Engineering)");

    // Full OWL 2 DL definitions that RL-only engines cannot completely entail:
    // 1. Disjunction (ObjectUnionOf)
    let _ = writeln!(
        out,
        "  EquivalentClasses(:PeopleWithHobby ObjectIntersectionOf(:Person ObjectUnionOf(ObjectSomeValuesFrom(:like :Sports) ObjectSomeValuesFrom(:like :Music))))"
    );
    // 2. Nominal enumeration (ObjectOneOf)
    let _ = writeln!(
        out,
        "  EquivalentClasses(:FeaturedSport ObjectOneOf(:Swimming :Tennis :Basketball))"
    );
    let _ = writeln!(
        out,
        "  EquivalentClasses(:SportsLover ObjectIntersectionOf(:Person ObjectSomeValuesFrom(:like :FeaturedSport)))"
    );
    // 3. Value nominal (ObjectHasValue)
    let _ = writeln!(
        out,
        "  EquivalentClasses(:Dept0Member ObjectIntersectionOf(:Person ObjectHasValue(:memberOf :Department0)))"
    );
    // 4. Universal restriction (ObjectAllValuesFrom) -> infers Woman from WomanCollege
    let _ = writeln!(
        out,
        "  SubClassOf(:WomanCollege ObjectAllValuesFrom(:hasStudent :Woman))"
    );
    // 5. Qualified min cardinality (>=3)
    let _ = writeln!(
        out,
        "  EquivalentClasses(:BusyStudent ObjectIntersectionOf(:Student ObjectMinCardinality(3 :takesCourse :Course)))"
    );
    // 6. Existential intersection (Chair)
    let _ = writeln!(
        out,
        "  EquivalentClasses(:Chair ObjectIntersectionOf(:Person ObjectSomeValuesFrom(:headOf :Department)))"
    );
    // 7. Complement (ObjectComplementOf) — Engineering major implies ¬Science -> NonScienceStudent
    let _ = writeln!(
        out,
        "  SubClassOf(:NonScienceStudent ObjectIntersectionOf(:Student ObjectComplementOf(ObjectSomeValuesFrom(:major :Science))))"
    );

    // RBox axioms: Transitive, Symmetric, Functional, Inverse, SubProperty
    let _ = writeln!(out, "  TransitiveObjectProperty(:subOrganizationOf)");
    let _ = writeln!(out, "  SymmetricObjectProperty(:isFriendOf)");
    let _ = writeln!(out, "  FunctionalObjectProperty(:hasHead)");
    let _ = writeln!(out, "  InverseObjectProperties(:memberOf :member)");
    let _ = writeln!(out, "  InverseObjectProperties(:headOf :hasHead)");
    let _ = writeln!(out, "  InverseObjectProperties(:hasStudent :isStudentOf)");
    let _ = writeln!(out, "  SubObjectPropertyOf(:worksFor :memberOf)");
    let _ = writeln!(out, "  SubObjectPropertyOf(:headOf :worksFor)");
    let _ = writeln!(out, "  SubObjectPropertyOf(:isCrazyAbout :like)");
    let _ = writeln!(out, "  ObjectPropertyDomain(:major :Student)");
    let _ = writeln!(out, "  ObjectPropertyRange(:publicationAuthor :Person)");

    // --- ABox ---
    let _ = writeln!(out, "  ClassAssertion(:University :University0)");
    let _ = writeln!(out, "  ClassAssertion(:WomanCollege :WomanCollege0)");
    let _ = writeln!(
        out,
        "  ObjectPropertyAssertion(:subOrganizationOf :WomanCollege0 :University0)"
    );
    let _ = writeln!(out, "  ClassAssertion(:Sports :Swimming)");
    let _ = writeln!(out, "  ClassAssertion(:Sports :Tennis)");
    let _ = writeln!(out, "  ClassAssertion(:Sports :Basketball)");
    let _ = writeln!(out, "  ClassAssertion(:Music :Jazz)");
    let _ = writeln!(out, "  ClassAssertion(:Music :Classical)");
    let _ = writeln!(out, "  ClassAssertion(:Science :Physics)");
    let _ = writeln!(out, "  ClassAssertion(:Engineering :Literature)");

    for d in 0..num_departments {
        let dept = format!(":Department{d}");
        if d > 0 {
            let _ = writeln!(out, "  Declaration(NamedIndividual({dept}))");
        }
        let _ = writeln!(out, "  ClassAssertion(:Department {dept})");
        let _ = writeln!(out, "  ObjectPropertyAssertion(:subOrganizationOf {dept} :University0)");

        // 4 distinct courses per department (explicit DifferentIndividuals so >=3 cardinality holds!)
        let mut dept_courses = Vec::new();
        for c in 0..4 {
            let cid = format!(":Course{d}_{c}");
            let _ = writeln!(out, "  Declaration(NamedIndividual({cid}))");
            let _ = writeln!(out, "  ClassAssertion(:Course {cid})");
            dept_courses.push(cid);
        }
        let _ = writeln!(out, "  DifferentIndividuals({})", dept_courses.join(" "));

        // 2 Professors per department; Prof 0 is department head (via hasHead -> inverse headOf -> Chair!)
        for k in 0..2 {
            let fid = format!(":FullProfessor{d}_{k}");
            let _ = writeln!(out, "  Declaration(NamedIndividual({fid}))");
            let _ = writeln!(out, "  ClassAssertion(:FullProfessor {fid})");
            let _ = writeln!(out, "  ObjectPropertyAssertion(:worksFor {fid} {dept})");
            let gender = if (d + k) % 2 == 0 { "Woman" } else { "Man" };
            let _ = writeln!(out, "  ClassAssertion(:{gender} {fid})");
            if k == 0 {
                let _ = writeln!(out, "  ObjectPropertyAssertion(:hasHead {dept} {fid})");
                // Alias individual merged via FunctionalObjectProperty(:hasHead)
                let alias = format!(":DeptHeadAlias{d}");
                let _ = writeln!(out, "  Declaration(NamedIndividual({alias}))");
                let _ = writeln!(out, "  ObjectPropertyAssertion(:hasHead {dept} {alias})");
            }
            let age = 38 + ((d * 5 + k * 7) % 25);
            let _ = writeln!(out, "  DataPropertyAssertion(:age {fid} \"{age}\"^^xsd:integer)");
        }

        // 10 UndergraduateStudents + 6 GraduateStudents per department
        for s in 0..10 {
            let sid = format!(":Undergrad{d}_{s}");
            let _ = writeln!(out, "  Declaration(NamedIndividual({sid}))");
            let _ = writeln!(out, "  ClassAssertion(:UndergraduateStudent {sid})");
            let _ = writeln!(out, "  ObjectPropertyAssertion(:memberOf {sid} {dept})");

            // Students 0..3 attend WomanCollege0 (no explicit :Woman assertion -> inferred via ∀hasStudent.Woman!)
            if s < 3 {
                let _ = writeln!(
                    out,
                    "  ObjectPropertyAssertion(:isStudentOf {sid} :WomanCollege0)"
                );
            } else {
                let g = if s % 2 == 0 { "Woman" } else { "Man" };
                let _ = writeln!(out, "  ClassAssertion(:{g} {sid})");
            }

            // Students 0..3 take 3 distinct courses -> inferred :BusyStudent via >=3 takesCourse.Course!
            let course_count = if s < 3 { 3 } else { 2 };
            for c in 0..course_count {
                let _ = writeln!(
                    out,
                    "  ObjectPropertyAssertion(:takesCourse {sid} :Course{d}_{c})"
                );
            }

            // Hobbies: test subproperty (:isCrazyAbout ⊑ :like), disjunction (:PeopleWithHobby), and nominals (:SportsLover)
            match s % 4 {
                0 => {
                    let _ = writeln!(out, "  ObjectPropertyAssertion(:isCrazyAbout {sid} :Swimming)");
                }
                1 => {
                    let _ = writeln!(out, "  ObjectPropertyAssertion(:like {sid} :Jazz)");
                }
                2 => {
                    let _ = writeln!(out, "  ObjectPropertyAssertion(:like {sid} :Tennis)");
                }
                _ => {}
            }

            // Symmetric friendship link to next student
            if s > 0 {
                let prev = format!(":Undergrad{d}_{}", s - 1);
                let _ = writeln!(out, "  ObjectPropertyAssertion(:isFriendOf {prev} {sid})");
            }

            let gpa_tenths = 28 + ((d * 3 + s * 2) % 13);
            let gpa = format!("{}.{}", gpa_tenths / 10, gpa_tenths % 10);
            let credits = 30 + (s * 12);
            let _ = writeln!(out, "  DataPropertyAssertion(:gpa {sid} \"{gpa}\"^^xsd:double)");
            let _ = writeln!(
                out,
                "  DataPropertyAssertion(:credits {sid} \"{credits}\"^^xsd:integer)"
            );
        }

        for g in 0..6 {
            let gid = format!(":Grad{d}_{g}");
            let _ = writeln!(out, "  Declaration(NamedIndividual({gid}))");
            let _ = writeln!(out, "  ClassAssertion(:GraduateStudent {gid})");
            let _ = writeln!(out, "  ObjectPropertyAssertion(:memberOf {gid} {dept})");
            let gender = if g % 2 == 0 { "Man" } else { "Woman" };
            let _ = writeln!(out, "  ClassAssertion(:{gender} {gid})");
            let _ = writeln!(
                out,
                "  ObjectPropertyAssertion(:advisor {gid} :FullProfessor{d}_{})",
                g % 2
            );
            let _ = writeln!(
                out,
                "  ObjectPropertyAssertion(:takesCourse {gid} :Course{d}_{})",
                g % 4
            );
            if g % 2 == 0 {
                let _ = writeln!(out, "  ObjectPropertyAssertion(:like {gid} :Basketball)");
            } else {
                let _ = writeln!(out, "  ObjectPropertyAssertion(:like {gid} :Classical)");
            }
            let gpa_tenths = 32 + ((d + g) % 9);
            let gpa = format!("{}.{}", gpa_tenths / 10, gpa_tenths % 10);
            let _ = writeln!(out, "  DataPropertyAssertion(:gpa {gid} \"{gpa}\"^^xsd:double)");
        }
    }

    let _ = writeln!(out, ")");
    out
}
