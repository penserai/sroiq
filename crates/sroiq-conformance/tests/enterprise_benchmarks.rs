//! End-to-end conformance & analytical SPARQL-OWL tests for Enterprise Domain
//! Benchmarks: **FIBO (Finance)** and **Brick Schema + W3C SOSA/SSN (IoT)**.

use sroiq_tableau::services::SparqlResult;
use sroiq_tableau::{Consistency, ReasonerSession};
use std::path::PathBuf;

fn ent_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("corpus")
        .join("enterprise-benchmarks")
}

fn count_rows(session: &ReasonerSession, sparql: &str) -> usize {
    match session.query_sparql(sparql).expect("SPARQL-OWL query failed") {
        SparqlResult::Solutions { rows, .. } => rows.len(),
        SparqlResult::Boolean(b) => panic!("expected Solutions, got Boolean({b})"),
    }
}

#[test]
fn fibo_finance_ownership_lei_and_regulatory_exposure() {
    let text = std::fs::read_to_string(ent_dir().join("fibo_finance.ofn")).expect("read fibo");
    let ont = sroiq_io::ofn::parse(&text).expect("parse fibo");
    let session = ReasonerSession::from_ontology(ont).expect("compile fibo");

    assert_eq!(session.check_consistency(), Consistency::Consistent);
    let _ = session.classify().expect("classify fibo");
    let _ = session.realize().expect("realize fibo");

    // 10 Subsidiaries issue CorporateBonds -> 10 inferred RegulatedIssuers via inverse(issuedBy)=issues
    assert_eq!(
        count_rows(
            &session,
            "PREFIX : <https://spec.edmcouncil.org/fibo/ontology/benchmark#> SELECT ?e WHERE { ?e a :RegulatedIssuer }",
        ),
        10,
        "expected 10 inferred RegulatedIssuers"
    );

    // Functional LEI resolution merges BankAlias0 == Bank0 -> 20 Bank individuals (10 banks + 10 aliases)
    assert_eq!(
        count_rows(
            &session,
            "PREFIX : <https://spec.edmcouncil.org/fibo/ontology/benchmark#> SELECT ?b WHERE { ?b a :Bank }",
        ),
        20,
        "expected 20 Bank individuals via FunctionalObjectProperty(leiOf)"
    );

    // Regulatory exposure chain: Bank1 holds Instrument0_* issuedBy Subsidiary0 controlledBy Bank0 controlledBy HoldingGroup0
    assert_eq!(
        session
            .query_sparql(
                "PREFIX : <https://spec.edmcouncil.org/fibo/ontology/benchmark#> ASK { :Bank1 :exposedToIssuer :HoldingGroup0 }",
            )
            .expect("exposure chain ASK"),
        SparqlResult::Boolean(true),
        "expected Bank1 exposedToIssuer HoldingGroup0 via property chain + transitive control"
    );

    // Total notional exposure grouped by holding Bank
    assert_eq!(
        count_rows(
            &session,
            r"
            PREFIX : <https://spec.edmcouncil.org/fibo/ontology/benchmark#>
            SELECT ?b (SUM(?n) AS ?total_usd) WHERE {
                ?b a :Bank ; :holdsInstrument ?i .
                ?i :notionalUsd ?n .
            }
            GROUP BY ?b
            ",
        ),
        20,
        "expected 20 Bank exposure aggregate rows"
    );
}

#[test]
fn brick_sosa_iot_spatial_hvac_feeds_and_telemetry() {
    let text = std::fs::read_to_string(ent_dir().join("brick_sosa_iot.ofn")).expect("read brick");
    let ont = sroiq_io::ofn::parse(&text).expect("parse brick");
    let session = ReasonerSession::from_ontology(ont).expect("compile brick");

    assert_eq!(session.check_consistency(), Consistency::Consistent);
    let _ = session.classify().expect("classify brick");
    let _ = session.realize().expect("realize brick");

    // 6 buildings × 2 floors = 12 inferred MonitoredZones via inverse(isPointOf)=hasPoint
    assert_eq!(
        count_rows(
            &session,
            "PREFIX : <https://brickschema.org/schema/BrickSosa#> SELECT ?z WHERE { ?z a :MonitoredZone }",
        ),
        12,
        "expected 12 inferred MonitoredZones"
    );

    // Transitive HVAC topology: Chiller0 --feeds--> AHU0 --feeds--> VAV0_0 --feeds--> Zone0_0
    assert_eq!(
        session
            .query_sparql(
                "PREFIX : <https://brickschema.org/schema/BrickSosa#> ASK { :Chiller0 :feeds :Zone0_0 }",
            )
            .expect("transitive feeds ASK"),
        SparqlResult::Boolean(true),
        "expected transitive HVAC feeds Chiller0 -> Zone0_0"
    );

    // Property chain observesZone + FILTER high CO2 observations (> 800 ppm)
    assert!(
        count_rows(
            &session,
            r#"
            PREFIX : <https://brickschema.org/schema/BrickSosa#>
            SELECT ?z ?v WHERE {
                ?obs a :Observation ; :observesZone ?z ; :numericResult ?v ; :unitSymbol "ppm" .
                ?z a :MonitoredZone .
                FILTER(?v > 800.0)
            }
            "#,
        ) > 0,
        "expected high-CO2 MonitoredZone alerts via observesZone property chain"
    );
}
