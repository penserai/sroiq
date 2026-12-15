//! End-to-end Large-ABox `SROIQ(D)` Showcase & Benchmark Integration Test.
//!
//! Loads the native OWL 2 Functional-Style Syntax (`.ofn`) BioPharma Cold-Chain
//! & Fleet Telemetry ontologies from `sroiq/corpus/biopharma-showcase/` using
//! [`sroiq_io::ofn::parse`] and evaluates them with [`ReasonerSession`]:
//!
//! - Consistency, classification, unsatisfiability (`QuadBackupHub`, `ImpossibleBatch`),
//!   and inferred subsumptions (`ContaminatedBatch ⊑ EmergencyDispatch`,
//!   `SelfMonitoredUnit ⊑ AuditedUnit`).
//! - Full realization and exact inferred instance counts across inverses +
//!   functional merges, qualified cardinality, `ObjectHasSelf`, closed nominals,
//!   integer facet ranges, and bilingual `rdf:PlainLiteral` cardinality.
//! - End-to-end SPARQL-OWL 2 DL queries (`SELECT`, `ASK`, `FILTER`, `OPTIONAL`,
//!   `UNION`, `DISTINCT`, `ORDER BY`, `LIMIT`, `OFFSET`, `LANGMATCHES`) over
//!   inferred types, 2-stage role chains + transitivity, symmetry, functional
//!   merges, and bilingual literals — including at 2,237-individual scale.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::Instant;

use sroiq_syntax::concept::Concept;
use sroiq_syntax::name::{ConceptName, IndividualName};
use sroiq_syntax::ontology::Ontology;
use sroiq_tableau::{ClassHierarchy, Consistency, ReasonerSession, SparqlResult};

const NS: &str = "urn:tesserai:showcase:biopharma:";

/// Serialize the two showcase tests so they do not contend for the process-wide
/// `sroiq-tableau` admission budget when `cargo test` runs in parallel.
static SHOWCASE_LOCK: Mutex<()> = Mutex::new(());

fn iri(local: &str) -> String {
    format!("{NS}{local}")
}

fn corpus_file(filename: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("sroiq dir")
        .join("corpus")
        .join("biopharma-showcase")
        .join(filename)
}

fn load_ofn_fixture(filename: &str) -> Ontology {
    let path = corpus_file(filename);
    let source = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
    sroiq_io::ofn::parse(&source)
        .unwrap_or_else(|e| panic!("failed to parse OFN {}: {e:?}", path.display()))
}

fn concept(session: &ReasonerSession, local: &str) -> ConceptName {
    session
        .compiled()
        .source_ontology
        .interner()
        .get_concept(&iri(local))
        .unwrap_or_else(|| panic!("missing class :{local} in parsed ontology"))
}

fn verify_classification(session: &ReasonerSession) -> ClassHierarchy {
    let tax = session.classify().expect("classify failed");

    let quad_backup_hub = concept(session, "QuadBackupHub");
    let impossible_batch = concept(session, "ImpossibleBatch");
    let redundant_facility = concept(session, "RedundantFacility");
    let contaminated_batch = concept(session, "ContaminatedBatch");
    let emergency_dispatch = concept(session, "EmergencyDispatch");
    let self_monitored_unit = concept(session, "SelfMonitoredUnit");
    let audited_unit = concept(session, "AuditedUnit");

    assert!(
        tax.unsatisfiable.contains(&quad_backup_hub),
        "QuadBackupHub must be unsatisfiable (pigeonhole over 3-nominal ApprovedTierHub)"
    );
    assert!(
        tax.unsatisfiable.contains(&impossible_batch),
        "ImpossibleBatch must be unsatisfiable (functional integer range <= -15 vs >= 8)"
    );
    assert!(
        !tax.unsatisfiable.contains(&redundant_facility),
        "RedundantFacility must be satisfiable"
    );
    assert!(
        session
            .is_subsumed_by(
                &Concept::named(contaminated_batch),
                &Concept::named(emergency_dispatch),
            )
            .expect("subsumption check failed")
            .holds(),
        "ContaminatedBatch ⊑ EmergencyDispatch via disjunction + disjointness elimination"
    );
    assert!(
        session
            .is_subsumed_by(
                &Concept::named(self_monitored_unit),
                &Concept::named(audited_unit),
            )
            .expect("subsumption check failed")
            .holds(),
        "SelfMonitoredUnit ⊑ AuditedUnit"
    );

    tax
}

fn run_full_biopharma_suite(filename: &str, num_batches: usize, min_individuals: usize) {
    let t_parse = Instant::now();
    let ont = load_ofn_fixture(filename);
    let parse_ms = t_parse.elapsed().as_millis();
    let axiom_count = ont.len();
    let named_individuals = (0..ont.interner().individual_count())
        .filter(|&i| {
            ont.interner()
                .is_named_individual(IndividualName::from_raw(i as u32))
        })
        .count();
    assert!(
        named_individuals >= min_individuals,
        "expected >= {min_individuals} named individuals in {filename}, got {named_individuals}"
    );

    let session = ReasonerSession::from_ontology(ont).expect("session init failed");

    // 1. Consistency
    let t_cons = Instant::now();
    let report = session.check_consistency_report();
    let cons_ms = t_cons.elapsed().as_millis();
    assert_eq!(
        report.verdict,
        Consistency::Consistent,
        "consistency report: {report:?}"
    );

    // 2. Classification
    let t_cls = Instant::now();
    let tax = verify_classification(&session);
    let cls_ms = t_cls.elapsed().as_millis();

    // 3. Full Realization
    let t_real = Instant::now();
    let real = session.realize().expect("realize failed");
    let real_ms = t_real.elapsed().as_millis();
    assert!(
        !real.assertions.is_empty(),
        "realization should produce direct type assertions"
    );

    // Transitive superclass + equivalence closure over `tax` for exact full counts
    let mut supers: BTreeMap<ConceptName, Vec<ConceptName>> = BTreeMap::new();
    for &(sub, sup) in &tax.direct_subsumptions {
        supers.entry(sub).or_default().push(sup);
    }
    for eq in &tax.equivalence_classes {
        for &a in eq {
            for &b in eq {
                if a != b {
                    supers.entry(a).or_default().push(b);
                }
            }
        }
    }
    let mut instances_by_class: BTreeMap<ConceptName, BTreeSet<IndividualName>> = BTreeMap::new();
    for &(cls, ind) in &real.assertions {
        let mut stack = vec![cls];
        let mut seen = BTreeSet::new();
        while let Some(cur) = stack.pop() {
            if seen.insert(cur) {
                instances_by_class.entry(cur).or_default().insert(ind);
                if let Some(parents) = supers.get(&cur) {
                    stack.extend(parents.iter().copied());
                }
            }
        }
    }
    let count_instances = |local: &str| -> usize {
        let c = concept(&session, local);
        instances_by_class.get(&c).map_or(0, BTreeSet::len)
    };

    assert_eq!(count_instances("RedundantFacility"), 5);
    assert_eq!(count_instances("DualSensorBatch"), num_batches / 20);
    assert_eq!(count_instances("SelfMonitoredUnit"), num_batches / 20);
    assert_eq!(count_instances("AuditedUnit"), num_batches / 20);
    assert_eq!(count_instances("EmergencyDispatch"), num_batches / 10);
    assert_eq!(count_instances("FrozenBatch"), num_batches / 60);
    assert_eq!(count_instances("ExcursionBatch"), num_batches / 60);
    assert_eq!(count_instances("MultilingualBatch"), num_batches / 20);
    assert_eq!(
        count_instances("CertifiedHub"),
        1 + num_batches / 5,
        "Inverse + FunctionalObjectProperty must merge all hub aliases into CertifiedHub"
    );
    assert_eq!(count_instances("ApprovedTierHub"), 3 + num_batches / 5);

    // 4. End-to-End SPARQL-OWL 2 DL Queries over the parsed + reasoned OFN ontology
    let t_sparql = Instant::now();

    // Q1: SELECT + FILTER + ORDER BY + LIMIT + OFFSET over datatype-inferred ExcursionBatch
    let t_q1 = Instant::now();
    let q1 = format!(
        "PREFIX bio: <{NS}>
         SELECT ?b ?temp WHERE {{
             ?b a bio:ExcursionBatch .
             ?b a bio:DualSensorBatch .
             ?b bio:celsiusTemp ?temp .
             FILTER (?temp >= 10)
         }}
         ORDER BY ?b
         LIMIT 5
         OFFSET 0"
    );
    match session.query_sparql(&q1).expect("Q1 failed") {
        SparqlResult::Solutions { rows, .. } => {
            let expected = (num_batches / 60).min(5);
            assert_eq!(
                rows.len(),
                expected,
                "Q1 should return matching ExcursionBatch rows"
            );
        }
        other => panic!("expected Solutions for Q1, got {other:?}"),
    }
    let q1_ms = t_q1.elapsed().as_millis();

    // Q2: ASK over 2-stage role chain + transitivity + symmetry
    let t_q2 = Instant::now();
    let q2 = format!(
        "PREFIX bio: <{NS}>
         ASK {{
             bio:batch_0000 bio:batchInRegion bio:global_network .
             bio:depot_01 bio:adjacentBay bio:depot_00 .
         }}"
    );
    assert_eq!(
        session.query_sparql(&q2).expect("Q2 failed"),
        SparqlResult::Boolean(true),
        "Q2 must infer both 2-stage chain+transitive batchInRegion and symmetric adjacentBay"
    );
    let q2_ms = t_q2.elapsed().as_millis();

    // Q3: SELECT with OPTIONAL + LANGMATCHES over MultilingualBatch bilingual PlainLiteral notes
    let t_q3 = Instant::now();
    let q3 = format!(
        "PREFIX bio: <{NS}>
         SELECT DISTINCT ?b ?note WHERE {{
             ?b a bio:MultilingualBatch .
             ?b a bio:EmergencyDispatch .
             OPTIONAL {{
                 ?b bio:shippingNote ?note .
                 FILTER (LANGMATCHES(LANG(?note), \"es\"))
             }}
         }}
         ORDER BY ?b"
    );
    match session.query_sparql(&q3).expect("Q3 failed") {
        SparqlResult::Solutions { rows, .. } => {
            assert_eq!(
                rows.len(),
                num_batches / 20,
                "Q3 should find all inspected multilingual emergency batches"
            );
        }
        other => panic!("expected Solutions for Q3, got {other:?}"),
    }
    let q3_ms = t_q3.elapsed().as_millis();

    // Q4: UNION + DISTINCT combining SelfMonitoredUnit trucks and RedundantFacility depots
    let t_q4 = Instant::now();
    let q4 = format!(
        "PREFIX bio: <{NS}>
         SELECT DISTINCT ?x WHERE {{
             {{ ?x a bio:SelfMonitoredUnit }}
             UNION
             {{ ?x a bio:RedundantFacility }}
         }}"
    );
    match session.query_sparql(&q4).expect("Q4 failed") {
        SparqlResult::Solutions { rows, .. } => {
            let expected = (num_batches / 20) + 5;
            assert_eq!(
                rows.len(),
                expected,
                "Q4 UNION should return SelfMonitoredUnit + RedundantFacility"
            );
            let unique: BTreeSet<_> = rows.iter().map(|r| format!("{r:?}")).collect();
            assert_eq!(unique.len(), expected);
        }
        other => panic!("expected Solutions for Q4, got {other:?}"),
    }
    let q4_ms = t_q4.elapsed().as_millis();

    // Q5: Functional + inverse merge query: aliases merged with hub_alpha are CertifiedHub
    let t_q5 = Instant::now();
    let q5 = format!(
        "PREFIX bio: <{NS}>
         SELECT ?h WHERE {{
             ?h a bio:CertifiedHub .
         }}"
    );
    match session.query_sparql(&q5).expect("Q5 failed") {
        SparqlResult::Solutions { rows, .. } => {
            assert_eq!(rows.len(), 1 + num_batches / 5);
        }
        other => panic!("expected Solutions for Q5, got {other:?}"),
    }
    let q5_ms = t_q5.elapsed().as_millis();

    let sparql_ms = t_sparql.elapsed().as_millis();

    eprintln!(
        "{filename} (individuals={named_individuals}, axioms={axiom_count}): \
         parse={parse_ms}ms consistency={cons_ms}ms classify={cls_ms}ms realize={real_ms}ms \
         sparql(5)={sparql_ms}ms [q1={q1_ms} q2={q2_ms} q3={q3_ms} q4={q4_ms} q5={q5_ms}]"
    );
}

#[test]
fn biopharma_sroiq_d_full_realization_and_sparql_queries() {
    let _guard = SHOWCASE_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    run_full_biopharma_suite("biopharma_showcase.ofn", 60, 200);
}

#[test]
fn large_abox_biopharma_sroiq_d_full_realization_and_sparql() {
    let _guard = SHOWCASE_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    run_full_biopharma_suite("biopharma_large_abox.ofn", 600, 2_000);
}
