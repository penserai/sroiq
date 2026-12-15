//! End-to-end conformance & analytical SPARQL-OWL regression test over the
//! native OWL 2 Functional Syntax (`.ofn`) **NPD Industrial** ontology.

use sroiq_tableau::services::SparqlResult;
use sroiq_tableau::{Consistency, ReasonerSession};
use std::path::PathBuf;

fn npd_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("corpus")
        .join("npd-benchmark")
        .join("npd_industrial.ofn")
}

fn count_rows(session: &ReasonerSession, sparql: &str) -> usize {
    match session.query_sparql(sparql).expect("SPARQL-OWL query failed") {
        SparqlResult::Solutions { rows, .. } => rows.len(),
        SparqlResult::Boolean(b) => panic!("expected Solutions, got Boolean({b})"),
    }
}

#[test]
fn npd_industrial_realization_and_analytical_sparql_owl() {
    let text = std::fs::read_to_string(npd_path()).expect("read npd_industrial.ofn");
    let ont = sroiq_io::ofn::parse(&text).expect("parse npd_industrial.ofn");
    let session = ReasonerSession::from_ontology(ont).expect("compile npd_industrial.ofn");

    assert_eq!(session.check_consistency(), Consistency::Consistent);
    let _hier = session.classify().expect("classify npd_industrial");
    let _real = session.realize().expect("realize npd_industrial");

    // 10 ActiveFields inferred via EquivalentClasses(ActiveField, Field ⊓ ∃hasProductionReport.ProductionReport)
    assert_eq!(
        count_rows(
            &session,
            "PREFIX : <http://sws.ifi.uio.no/vocab/npd-v2#> SELECT ?f WHERE { ?f a :ActiveField }",
        ),
        10,
        "expected 10 inferred ActiveFields out of 12 total Fields"
    );

    // 6 Companies + 4 FunctionalObjectProperty(hasOperator)-merged aliases = 10 Operator & Licensee individuals
    assert_eq!(
        count_rows(
            &session,
            "PREFIX : <http://sws.ifi.uio.no/vocab/npd-v2#> SELECT ?op WHERE { ?op a :Operator ; a :Licensee }",
        ),
        10,
        "expected 10 inferred Operators (6 companies + 4 functional-merged aliases)"
    );

    // 24 Facilities with OPTIONAL waterDepthMeters (6 odd Subsea/SemiSub lack waterDepthMeters, all 24 returned!)
    assert_eq!(
        count_rows(
            &session,
            r"
            PREFIX : <http://sws.ifi.uio.no/vocab/npd-v2#>
            SELECT ?f ?name ?wd WHERE {
                ?f a :Facility ; :facilityName ?name .
                OPTIONAL { ?f :waterDepthMeters ?wd }
            }
            ",
        ),
        24,
        "NPD-Q2: OPTIONAL left-join must return all 24 Facilities"
    );

    // 12 fields × 4 wellbores = 48 Wellbores classified via nested IF + BIND
    assert_eq!(
        count_rows(
            &session,
            r#"
            PREFIX : <http://sws.ifi.uio.no/vocab/npd-v2#>
            SELECT ?w ?tier WHERE {
                ?w a :Wellbore ; :totalDepthMeters ?d .
                BIND (IF(?d > 4000.0, "ULTRA_DEEP", IF(?d > 2500.0, "DEEP", "STANDARD")) AS ?tier)
            }
            "#,
        ),
        48,
        "NPD-Q9: expected 48 classified wellbores"
    );

    // SROIQ property chain + transitivity: Field0 -> Wellbore0_0 -> Formation_0_* -> StratGroup_0_* -> NorthSeaBasin
    assert_eq!(
        session
            .query_sparql(
                "PREFIX : <http://sws.ifi.uio.no/vocab/npd-v2#> ASK { :Field0 :fieldPenetratesUnit :NorthSeaBasin }",
            )
            .expect("NPD-Q12"),
        SparqlResult::Boolean(true),
        "NPD-Q12: expected property chain + transitivity entailment for Field0 -> NorthSeaBasin"
    );
}
