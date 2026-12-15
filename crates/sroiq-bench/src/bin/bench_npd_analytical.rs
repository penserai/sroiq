//! Industrial Analytical SPARQL-OWL benchmark runner for the **NPD (Norwegian
//! Petroleum Directorate)** FactPages ontology (`npd_industrial.ofn`), comparing
//! SROIQ classification + realization against Konclude and timing 12 analytical
//! SPARQL-OWL 2 DL queries (`FILTER`, `OPTIONAL`, `UNION`, `VALUES`, `BIND`,
//! `IF`/`COALESCE`, `GROUP BY`, `HAVING`, `COUNT`/`SUM`/`AVG`/`MIN`/`MAX`,
//! `ORDER BY`, `LIMIT`/`OFFSET`, `DISTINCT`, `ASK`, SROIQ property chains &
//! functional merges).
//!
//! Usage:
//! ```bash
//! cargo run --release --manifest-path sroiq/Cargo.toml -p sroiq-bench --bin bench_npd_analytical
//! ```

use sroiq_bench::konclude::KoncludeInvocation;
use sroiq_tableau::ReasonerSession;
use sroiq_tableau::services::SparqlResult;
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Instant;

struct QuerySpec {
    id: &'static str,
    description: &'static str,
    sparql: &'static str,
}

fn npd_queries() -> Vec<QuerySpec> {
    vec![
        QuerySpec {
            id: "NPD-Q1",
            description: "Deep ExplorationWellbores (>3500m, year >= 2015) ORDER BY depth DESC LIMIT 10",
            sparql: r"
                PREFIX : <http://sws.ifi.uio.no/vocab/npd-v2#>
                SELECT ?w ?d ?y WHERE {
                    ?w a :ExplorationWellbore ;
                       :totalDepthMeters ?d ;
                       :completionYear ?y .
                    FILTER(?d > 3500.0 && ?y >= 2015)
                }
                ORDER BY DESC(?d)
                LIMIT 10
            ",
        },
        QuerySpec {
            id: "NPD-Q2",
            description: "All Facilities with OPTIONAL waterDepthMeters (left-join)",
            sparql: r"
                PREFIX : <http://sws.ifi.uio.no/vocab/npd-v2#>
                SELECT ?f ?name ?wd WHERE {
                    ?f a :Facility ; :facilityName ?name .
                    OPTIONAL { ?f :waterDepthMeters ?wd }
                }
                ORDER BY ?name
            ",
        },
        QuerySpec {
            id: "NPD-Q3",
            description: "OilDiscovery UNION GasDiscovery belonging to inferred ActiveFields",
            sparql: r"
                PREFIX : <http://sws.ifi.uio.no/vocab/npd-v2#>
                SELECT ?disc ?field WHERE {
                    { ?disc a :OilDiscovery } UNION { ?disc a :GasDiscovery }
                    ?disc :belongsToField ?field .
                    ?field a :ActiveField .
                }
                ORDER BY ?field
            ",
        },
        QuerySpec {
            id: "NPD-Q4",
            description: "GROUP BY ActiveField with SUM(oil), AVG(gas), HAVING SUM(oil) > 60000",
            sparql: r"
                PREFIX : <http://sws.ifi.uio.no/vocab/npd-v2#>
                SELECT ?field (SUM(?oil) AS ?total_oil) (AVG(?gas) AS ?avg_gas) WHERE {
                    ?field a :ActiveField ; :hasProductionReport ?rep .
                    ?rep :oilProductionSm3 ?oil ; :gasProductionSm3 ?gas .
                }
                GROUP BY ?field
                HAVING (SUM(?oil) > 60000.0)
                ORDER BY DESC(?total_oil)
            ",
        },
        QuerySpec {
            id: "NPD-Q5",
            description: "SROIQ property chain + transitivity: Fields penetrating NorthSeaBasin",
            sparql: r"
                PREFIX : <http://sws.ifi.uio.no/vocab/npd-v2#>
                SELECT ?field WHERE {
                    ?field a :Field ; :fieldPenetratesUnit :NorthSeaBasin .
                }
                ORDER BY ?field
            ",
        },
        QuerySpec {
            id: "NPD-Q6",
            description: "GROUP BY Field: wellbore COUNT, MAX depth, MIN depth",
            sparql: r"
                PREFIX : <http://sws.ifi.uio.no/vocab/npd-v2#>
                SELECT ?field (COUNT(?w) AS ?wb_cnt) (MAX(?d) AS ?max_d) (MIN(?d) AS ?min_d) WHERE {
                    ?field a :Field ; :fieldHasWellbore ?w .
                    ?w a :Wellbore ; :totalDepthMeters ?d .
                }
                GROUP BY ?field
                ORDER BY DESC(?max_d)
            ",
        },
        QuerySpec {
            id: "NPD-Q7",
            description: "VALUES status filter + BIND arithmetic on wellbore depth",
            sparql: r#"
                PREFIX : <http://sws.ifi.uio.no/vocab/npd-v2#>
                SELECT ?w ?status ?km WHERE {
                    VALUES ?status { "PRODUCING" "TESTING" }
                    ?w a :Wellbore ;
                       :wellboreStatus ?status ;
                       :totalDepthMeters ?d .
                    BIND (?d / 1000.0 AS ?km)
                }
                ORDER BY DESC(?km)
            "#,
        },
        QuerySpec {
            id: "NPD-Q8",
            description: "FunctionalObjectProperty(hasOperator) alias merge -> inferred Operator & Licensee",
            sparql: r"
                PREFIX : <http://sws.ifi.uio.no/vocab/npd-v2#>
                SELECT ?op WHERE {
                    ?op a :Operator ; a :Licensee .
                }
                ORDER BY ?op
            ",
        },
        QuerySpec {
            id: "NPD-Q9",
            description: "BIND + nested IF depth classification (ULTRA_DEEP / DEEP / STANDARD)",
            sparql: r#"
                PREFIX : <http://sws.ifi.uio.no/vocab/npd-v2#>
                SELECT ?w ?tier WHERE {
                    ?w a :Wellbore ; :totalDepthMeters ?d .
                    BIND (IF(?d > 4000.0, "ULTRA_DEEP", IF(?d > 2500.0, "DEEP", "STANDARD")) AS ?tier)
                }
            "#,
        },
        QuerySpec {
            id: "NPD-Q10",
            description: "DISTINCT ExplorationWellbores with cores > 25m",
            sparql: r"
                PREFIX : <http://sws.ifi.uio.no/vocab/npd-v2#>
                SELECT DISTINCT ?w ?len WHERE {
                    ?w a :ExplorationWellbore ; :hasCore ?c .
                    ?c a :WellboreCore ; :coreLengthMeters ?len .
                    FILTER(?len > 25.0)
                }
                ORDER BY DESC(?len)
            ",
        },
        QuerySpec {
            id: "NPD-Q11",
            description: "Top-5 Fields by SUM(oil) with OFFSET 1 LIMIT 5",
            sparql: r"
                PREFIX : <http://sws.ifi.uio.no/vocab/npd-v2#>
                SELECT ?field (SUM(?oil) AS ?total_oil) WHERE {
                    ?field a :ActiveField ; :hasProductionReport ?rep .
                    ?rep :oilProductionSm3 ?oil .
                }
                GROUP BY ?field
                ORDER BY DESC(?total_oil)
                LIMIT 5
                OFFSET 1
            ",
        },
        QuerySpec {
            id: "NPD-Q12",
            description: "ASK Field0 entails fieldPenetratesUnit NorthSeaBasin (chain + transitivity)",
            sparql: r"
                PREFIX : <http://sws.ifi.uio.no/vocab/npd-v2#>
                ASK { :Field0 :fieldPenetratesUnit :NorthSeaBasin }
            ",
        },
    ]
}

fn main() -> ExitCode {
    let corpus = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("corpus");
    let path = corpus.join("npd-benchmark").join("npd_industrial.ofn");
    let text = match std::fs::read_to_string(&path) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("failed to read {}: {e}", path.display());
            return ExitCode::FAILURE;
        }
    };

    let t_parse = Instant::now();
    let ont = match sroiq_io::ofn::parse(&text) {
        Ok(o) => o,
        Err(e) => {
            eprintln!("OFN parse error: {e:?}");
            return ExitCode::FAILURE;
        }
    };
    let parse_ms = t_parse.elapsed().as_secs_f64() * 1000.0;
    let n_cls = ont.interner().concept_count();
    let n_ind = ont.interner().individual_count();
    let n_ax = ont.len();

    let t_sroiq = Instant::now();
    let session = match ReasonerSession::from_ontology(ont) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("compile error: {e:?}");
            return ExitCode::FAILURE;
        }
    };
    if let Err(e) = session.classify() {
        eprintln!("classify error: {e:?}");
        return ExitCode::FAILURE;
    }
    let t_cls = t_sroiq.elapsed().as_secs_f64() * 1000.0;
    let real = match session.realize() {
        Ok(r) => r,
        Err(e) => {
            eprintln!("realize error: {e:?}");
            return ExitCode::FAILURE;
        }
    };
    let sroiq_ms = t_sroiq.elapsed().as_secs_f64() * 1000.0;

    println!("\n=== NPD Industrial Analytical Benchmark ({n_cls} classes, {n_ind} individuals, {n_ax} axioms) ===");
    println!(
        "  SROIQ:    parse={parse_ms:.1}ms  classify={t_cls:.1}ms  classify+realize={sroiq_ms:.1}ms  (direct-type pairs={})",
        real.assertions.len()
    );

    if let Some(k) = KoncludeInvocation::detect(&corpus) {
        let tk = Instant::now();
        match k.realize_facts(&path) {
            Ok(k_out) => {
                let k_ms = tk.elapsed().as_secs_f64() * 1000.0;
                println!(
                    "  Konclude: realize={k_ms:.1}ms  |  SROIQ speedup: {:.2}x  (konclude pairs={})",
                    k_ms / sroiq_ms.max(0.001),
                    k_out.realization.len()
                );
            }
            Err(e) => eprintln!("  Konclude error: {e}"),
        }
    }

    let queries = npd_queries();
    let t_all = Instant::now();
    for q in &queries {
        let tq = Instant::now();
        match session.query_sparql(q.sparql) {
            Ok(SparqlResult::Boolean(b)) => {
                println!(
                    "  {:<8} ({:6.2}ms) => {:<5} | {}",
                    q.id,
                    tq.elapsed().as_secs_f64() * 1000.0,
                    b,
                    q.description
                );
            }
            Ok(SparqlResult::Solutions { rows, .. }) => {
                println!(
                    "  {:<8} ({:6.2}ms) => {:<5} rows | {}",
                    q.id,
                    tq.elapsed().as_secs_f64() * 1000.0,
                    rows.len(),
                    q.description
                );
            }
            Err(e) => {
                eprintln!("  {} FAILED: {e:?}", q.id);
                return ExitCode::FAILURE;
            }
        }
    }
    println!(
        "  Total SPARQL-OWL ({} analytical queries): {:.2}ms",
        queries.len(),
        t_all.elapsed().as_secs_f64() * 1000.0
    );
    ExitCode::SUCCESS
}
