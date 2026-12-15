//! Special integration test verifying our SPARQL 1.1 parser against a large
//! corpus of real-world SPARQL queries from:
//! - W3C `rdf-tests` official SPARQL 1.0 / 1.1 conformance suite
//! - SIB Swiss Bioinformatics production SPARQL examples (UniProt, Rhea, Bgee, OMA, SwissLipids)
//! - QALD real-world DBpedia QA SPARQL queries
//!
//! Run with:
//! `cargo +1.88.0 test --manifest-path sroiq/Cargo.toml -p sroiq-tableau --test sparql_real_world_corpus -- --nocapture`

use std::collections::BTreeMap;

use sroiq_tableau::parse_sparql_syntax_with_base;

const CORPUS: &str = include_str!("data/real_world_sparql_queries.txt");
const DELIM: &str = "\n###SROIQ_SPARQL_CASE###\n";

#[test]
fn parses_thousands_of_real_world_sparql_queries() {
    let cases: Vec<&str> = CORPUS.split(DELIM).collect();
    assert!(
        cases.len() >= 2_000,
        "expected >= 2000 real-world SPARQL queries, found {}",
        cases.len()
    );

    let mut by_source: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    let mut failures: Vec<(String, String)> = Vec::new();

    for case in &cases {
        let first_line = case.lines().next().unwrap_or("# SOURCE: unknown");
        let source = first_line
            .strip_prefix("# SOURCE: ")
            .and_then(|s| s.split(" | ").next())
            .unwrap_or("unknown")
            .to_string();
        let entry = by_source.entry(source).or_insert((0, 0));
        match parse_sparql_syntax_with_base(case, Some("http://example.org/base/")) {
            Ok(_) => entry.0 += 1,
            Err(e) => {
                entry.1 += 1;
                if failures.len() < 30 {
                    failures.push((first_line.to_string(), format!("{e}")));
                }
            }
        }
    }

    let total_pass: usize = by_source.values().map(|(p, _)| *p).sum();
    let total_fail: usize = by_source.values().map(|(_, f)| *f).sum();
    eprintln!(
        "Real-world SPARQL corpus: {total_pass}/{} passed ({total_fail} failed)",
        cases.len()
    );
    for (src, (p, f)) in &by_source {
        eprintln!("  {src:16} pass={p} fail={f}");
    }
    if !failures.is_empty() {
        eprintln!("Sample failures:");
        for (hdr, err) in &failures {
            eprintln!("  {hdr} => {err}");
        }
    }
    assert_eq!(
        total_fail, 0,
        "{total_fail} real-world SPARQL queries failed to parse"
    );
}

#[test]
fn rejects_malformed_sparql_syntax() {
    let invalid = [
        "",
        "SELECT WHERE { ?s ?p ?o }",
        "SELECT ?x WHERE { ?x a }",
        "SELECT ?x WHERE { ?x a <http://example.org/A> FILTER (?x == 1) }",
        "SELECT COUNT(?x) WHERE { ?x ?p ?o }",
        "ASK { ?x ?p ?o ",
    ];
    for q in invalid {
        assert!(
            parse_sparql_syntax_with_base(q, Some("http://example.org/base/")).is_err(),
            "expected invalid SPARQL query to fail: {q}"
        );
    }
}
