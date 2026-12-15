//! Extract a syntactic locality module around one or more named classes.
//! Diagnostic only: the emitted ontology preserves the selected signature's
//! entailments but is not itself an accepted conformance artifact.

use sroiq_tableau::{Signature, extract_module};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let input = args
        .next()
        .ok_or("usage: extract-module INPUT.ofn OUTPUT.ofn CLASS_IRI [CLASS_IRI ...]")?;
    let output = args
        .next()
        .ok_or("usage: extract-module INPUT.ofn OUTPUT.ofn CLASS_IRI [CLASS_IRI ...]")?;
    let iris = args.collect::<Vec<_>>();
    if iris.is_empty() {
        return Err("at least one CLASS_IRI is required".into());
    }

    let text = std::fs::read_to_string(&input)?;
    let trimmed = text.trim_start();
    let ontology = if trimmed.starts_with("<?xml") || trimmed.starts_with("<Ontology") {
        sroiq_io::xml::parse_owlxml(&text).map_err(|errors| format!("{errors:?}"))?
    } else {
        sroiq_io::ofn::parse(&text).map_err(|errors| format!("{errors:?}"))?
    };
    if !ontology.imports().is_empty() {
        return Err("resolve imports before extracting a module".into());
    }
    let mut signature = Signature::new();
    for iri in &iris {
        let concept = ontology
            .interner()
            .get_concept(iri)
            .ok_or_else(|| format!("unknown class {iri}"))?;
        signature = signature.with_concept(concept);
    }
    let module = extract_module(&ontology, signature);
    let extracted = sroiq_tableau::shif::reinterned_module(&ontology, &module);
    std::fs::write(&output, sroiq_io::emit::emit(&extracted))?;
    eprintln!(
        "module: {} / {} axioms; output={output}",
        module.axioms.len(),
        ontology.len()
    );
    Ok(())
}
