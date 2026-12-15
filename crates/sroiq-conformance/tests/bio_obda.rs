//! End-to-end conformance & analytical SPARQL-OWL test for the **Bio-OBDA**
//! biomedical pathway / gene / protein / tissue / disease benchmark.

use sroiq_tableau::services::SparqlResult;
use sroiq_tableau::{Consistency, ReasonerSession};
use std::path::PathBuf;

fn bio_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("corpus")
        .join("bio-obda")
        .join("bio_obda.ofn")
}

fn count_rows(session: &ReasonerSession, sparql: &str) -> usize {
    match session.query_sparql(sparql).expect("SPARQL-OWL query failed") {
        SparqlResult::Solutions { rows, .. } => rows.len(),
        SparqlResult::Boolean(b) => panic!("expected Solutions, got Boolean({b})"),
    }
}

#[test]
fn bio_obda_realization_property_chains_and_analytical_queries() {
    let text = std::fs::read_to_string(bio_path()).expect("read bio_obda.ofn");
    let ont = sroiq_io::ofn::parse(&text).expect("parse bio_obda.ofn");
    let session = ReasonerSession::from_ontology(ont).expect("compile bio_obda.ofn");

    assert_eq!(session.check_consistency(), Consistency::Consistent);
    let _hier = session.classify().expect("classify bio_obda");
    let _real = session.realize().expect("realize bio_obda");

    // 15 Kinases targeted by ApprovedDrugs -> 15 inferred DrugTargets via inverse(targets)=targetedBy
    assert_eq!(
        count_rows(
            &session,
            "PREFIX : <http://bio-obda.example.org/reactome#> SELECT ?p WHERE { ?p a :DrugTarget }",
        ),
        15,
        "expected 15 inferred DrugTargets"
    );

    // SROIQ property chain + transitivity: Gene -> Protein -> SubPathway -> SuperPathway0
    // 5 pathways (p % 3 == 0) × 4 genes = 20 genes in SuperPathway0
    assert_eq!(
        count_rows(
            &session,
            "PREFIX : <http://bio-obda.example.org/reactome#> SELECT ?g WHERE { ?g a :Gene ; :geneInPathway :SuperPathway0 }",
        ),
        20,
        "expected 20 Genes in SuperPathway0 via encodes ∘ participatesIn ∘ partOfPathway*"
    );

    // SROIQ anatomy chain + transitivity: Gene -> Protein -> Tissue -> Brain
    assert_eq!(
        count_rows(
            &session,
            "PREFIX : <http://bio-obda.example.org/reactome#> SELECT ?g WHERE { ?g a :Gene ; :geneExpressedInOrgan :Brain }",
        ),
        20,
        "expected 20 Genes expressed in Brain via encodes ∘ expressedIn ∘ partOfAnatomy*"
    );

    // Analytical GROUP BY Disease with COUNT & AVG(expressionLevel) -> 4 diseases
    assert_eq!(
        count_rows(
            &session,
            r"
            PREFIX : <http://bio-obda.example.org/reactome#>
            SELECT ?dis (COUNT(?p) AS ?cnt) (AVG(?e) AS ?avg_expr) WHERE {
                ?p a :Protein ; :associatedWithDisease ?dis ; :expressionLevel ?e .
            }
            GROUP BY ?dis
            ORDER BY ?dis
            ",
        ),
        4,
        "expected 4 Disease expression aggregate rows"
    );

    // SubProperty(inhibits ⊑ regulates) + FILTER on bindingAffinityNm
    assert!(
        count_rows(
            &session,
            r"
            PREFIX : <http://bio-obda.example.org/reactome#>
            SELECT ?d ?t ?a WHERE {
                ?d a :ApprovedDrug ; :regulates ?t ; :bindingAffinityNm ?a .
                ?t a :DrugTarget .
                FILTER(?a < 50.0)
            }
            ",
        ) > 0,
        "expected potent drug-target regulatory pairs with affinity < 50 nM"
    );
}
