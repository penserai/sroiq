use sroiq_io::load_path_streaming;
use sroiq_syntax::Concept;
use sroiq_tableau::certificates::export_constructive_subsumption_lean4;
use sroiq_tableau::justification::{
    EntailmentQuery, find_one_minimal_justification, render_justification,
};
use sroiq_tableau::reasoner::Consistency;
use sroiq_tableau::services::{QueryValue, ReasonerSession, SparqlResult};
use std::path::Path;

const NS: &str = "http://example.org/family#";

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let ontology_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../ontologies/family.ofn");

    // 1. Stream-load the ontology from disk
    let ontology = load_path_streaming(&ontology_path)?;
    let session = ReasonerSession::from_ontology(ontology)?;
    let source = &session.compiled().source_ontology;
    let interner = source.interner();

    // 2. Consistency & Classification
    assert_eq!(session.check_consistency(), Consistency::Consistent);
    let hierarchy = session.classify()?;
    println!("Consistent: true");
    println!("Direct subsumptions:");
    for (sub, sup) in &hierarchy.direct_subsumptions {
        if let (Some(sub_iri), Some(sup_iri)) = (
            interner.resolve_concept(*sub),
            interner.resolve_concept(*sup),
        ) {
            println!("  {sub_iri} ⊑ {sup_iri}");
        }
    }

    // 3. Inferred subsumption & realization (alice is inferred to be a PetOwner!)
    let dog = interner.get_concept(&format!("{NS}Dog")).unwrap();
    let animal = interner.get_concept(&format!("{NS}Animal")).unwrap();
    let pet_owner = interner.get_concept(&format!("{NS}PetOwner")).unwrap();
    assert!(session.is_named_subsumed_by(dog, animal)?.try_holds()?);

    let owners: Vec<&str> = session
        .instances_of(&Concept::Named(pet_owner))?
        .into_iter()
        .filter_map(|ind| interner.resolve_individual(ind))
        .collect();
    println!("Inferred PetOwners: {owners:?}");
    assert!(owners.contains(&"http://example.org/family#alice"));

    // 4. SPARQL 1.1 query under full OWL 2 DL entailment
    let sparql = "PREFIX : <http://example.org/family#> SELECT ?owner ?pet WHERE { ?owner a :PetOwner ; :ownsPet ?pet . ?pet a :Animal }";
    if let SparqlResult::Solutions { vars, rows } = session.query_sparql(sparql)? {
        println!("SPARQL 1.1 matches ({}):", rows.len());
        for row in rows {
            let formatted: Vec<String> = vars
                .iter()
                .filter_map(|(qv, name)| {
                    row.get(qv).map(|v| match v {
                        QueryValue::Individual(ind) => format!(
                            "?{name}={}",
                            interner.resolve_individual(*ind).unwrap_or("")
                        ),
                        QueryValue::Literal(lit) => format!("?{name}={}", lit.lexical),
                    })
                })
                .collect();
            println!("  {}", formatted.join(", "));
        }
    }

    // 5. Minimal justification for Dog ⊑ Animal
    if let Some(just) = find_one_minimal_justification(
        source,
        &EntailmentQuery::NamedSubsumption {
            sub: dog,
            sup: animal,
        },
    )? {
        println!("Minimal justification for Dog ⊑ Animal:\n{}", render_justification(source, &just));
    }

    // 6. Zero-sorry Lean 4 proof export
    let lean = export_constructive_subsumption_lean4(source, dog, animal, "dog_is_animal")
        .expect("Lean 4 subsumption proof");
    assert!(!lean.contains("sorry"));
    println!("Exported Lean 4 proof ({} bytes):\n{lean}", lean.len());

    Ok(())
}
