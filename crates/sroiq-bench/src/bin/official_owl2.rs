//! Isolated semantic worker for the authenticated original W3C suite.
//! Use corpus/scripts/official-owl2/run.py for coverage, identity and deadlines.
use serde_json::{Value, json};
use sroiq_conformance::owl2::{TestType, check_entailment};
use sroiq_syntax::{FxSet, Ontology};
use sroiq_tableau::{Consistency, ReasonerSession};
use std::path::{Path, PathBuf};

fn parse(path: &Path) -> Result<Ontology, String> {
    let bytes = std::fs::read(path).map_err(|error| error.to_string())?;
    match path.extension().and_then(|extension| extension.to_str()) {
        Some("ofn") => {
            sroiq_io::ofn::parse(std::str::from_utf8(&bytes).map_err(|error| error.to_string())?)
                .map_err(|error| format!("{error:?}"))
        }
        Some("rdf") => sroiq_io::rdf::parse_rdfxml(&bytes).map_err(|error| format!("{error:?}")),
        Some("owx") => sroiq_io::xml::parse_owlxml(
            std::str::from_utf8(&bytes).map_err(|error| error.to_string())?,
        )
        .map_err(|error| format!("{error:?}")),
        _ => Err("unsupported serialization".into()),
    }
}

fn outcome(status: &str, detail: impl Into<String>) -> Value {
    json!({"status": status, "detail": detail.into()})
}

fn text_field<'a>(job: &'a Value, key: &str) -> Result<&'a str, String> {
    job[key]
        .as_str()
        .ok_or_else(|| format!("missing string field: {key}"))
}

/// Parse an authenticated corpus document and recursively merge every import
/// through the archive's exact IRI map.  Network resolution is deliberately
/// impossible here: an import is usable only when the pinned preparation
/// step supplied a local document for the exact declared IRI.
fn parse_with_offline_imports(path: &Path, job: &Value) -> Result<Ontology, String> {
    let mut merged = parse(path)?;
    if merged.imports().is_empty() {
        return Ok(merged);
    }
    let map_path = Path::new(
        job["import_map_path"]
            .as_str()
            .ok_or("missing import_map_path")?,
    );
    let map: Value = serde_json::from_slice(
        &std::fs::read(map_path).map_err(|error| format!("import map: {error}"))?,
    )
    .map_err(|error| format!("import map JSON: {error}"))?;
    if map["archive_sha256"] != job["archive_sha256"] {
        return Err("offline import map is for a different approved archive".into());
    }
    let documents = map["documents"]
        .as_object()
        .ok_or("import map is missing documents")?;
    let mut visited = FxSet::default();
    let imports = merged.imports().to_vec();
    for iri in imports {
        load_import(&iri, documents, &mut visited, &mut merged)?;
    }
    Ok(merged)
}

fn load_import(
    iri: &str,
    documents: &serde_json::Map<String, Value>,
    visited: &mut FxSet<String>,
    merged: &mut Ontology,
) -> Result<(), String> {
    if !visited.insert(iri.to_owned()) {
        return Ok(());
    }
    let document = documents
        .get(iri)
        .and_then(Value::as_object)
        .ok_or_else(|| format!("unresolved offline import IRI: {iri}"))?;
    let path = document["path"]
        .as_str()
        .ok_or_else(|| format!("offline import has no path: {iri}"))?;
    let imported = parse(Path::new(path))?;
    let nested = imported.imports().to_vec();
    sroiq_io::merge_ontology_into(merged, imported);
    // Record the authenticated document actually merged. The model validator
    // requires every transitively declared import to have this attestation.
    merged.mark_import_resolved(iri);
    for nested_iri in nested {
        load_import(&nested_iri, documents, visited, merged)?;
    }
    Ok(())
}

fn run(job: &Value, dir: &Path) -> Result<Value, String> {
    let kind = match text_field(job, "test_type")? {
        "CONSISTENCY" => TestType::Consistency,
        "INCONSISTENCY" => TestType::Inconsistency,
        "POSITIVE_ENTAILMENT" => TestType::PositiveEntailment,
        "NEGATIVE_ENTAILMENT" => TestType::NegativeEntailment,
        other => return Err(format!("invalid test type: {other}")),
    };
    let premise = match parse_with_offline_imports(Path::new(text_field(job, "premise_path")?), job)
    {
        Ok(ontology) => ontology,
        Err(error) if error.contains("unresolved offline import IRI") => {
            return Ok(outcome("unsupported", format!("premise: {error}")));
        }
        Err(error) => return Ok(outcome("parse_error", format!("premise: {error}"))),
    };
    let mut parsed = json!({"premise_axioms": premise.len(), "premise_classes": premise.interner().concept_count(),
        "premise_individuals": premise.interner().individual_count()});
    std::fs::write(
        dir.join("parsed-premise.ofn"),
        sroiq_io::emit::emit(&premise),
    )
    .map_err(|error| error.to_string())?;
    let mut result = if matches!(kind, TestType::Consistency | TestType::Inconsistency) {
        match ReasonerSession::from_ontology(premise) {
            Err(error) => outcome("engine_rejected", format!("construction: {error:?}")),
            Ok(reasoner) => match reasoner.check_consistency() {
                Consistency::Unknown => outcome("unknown", "consistency returned Unknown"),
                verdict => {
                    let consistent = verdict == Consistency::Consistent;
                    let expected = kind == TestType::Consistency;
                    let mut result = outcome(
                        if consistent == expected {
                            "pass"
                        } else {
                            "wrong_answer"
                        },
                        format!("verdict: {verdict:?}"),
                    );
                    result["actual"] = json!(if consistent {
                        "consistent"
                    } else {
                        "inconsistent"
                    });
                    result
                }
            },
        }
    } else {
        let conclusion =
            match parse_with_offline_imports(Path::new(text_field(job, "conclusion_path")?), job) {
                Ok(ontology) => ontology,
                Err(error) if error.contains("unresolved offline import IRI") => {
                    return Ok(outcome("unsupported", format!("conclusion: {error}")));
                }
                Err(error) => return Ok(outcome("parse_error", format!("conclusion: {error}"))),
            };
        parsed["conclusion_axioms"] = json!(conclusion.len());
        std::fs::write(
            dir.join("parsed-conclusion.ofn"),
            sroiq_io::emit::emit(&conclusion),
        )
        .map_err(|error| error.to_string())?;
        // Pass the already parsed originals directly. Directory search priorities must
        // not select an unauthenticated file or an emitted diagnostic translation.
        let run = check_entailment(
            text_field(job, "identifier")?.into(),
            kind,
            premise,
            conclusion,
        );
        let status = if run.passed {
            "pass"
        } else if run.detail.contains("unsupported conclusion")
            || run.detail.contains("unsupported anonymous")
            || run.detail.contains("empty conclusion")
        {
            "unsupported"
        } else if run.detail.contains("unknown") {
            "unknown"
        } else if run.detail.contains("construction failed") {
            "engine_rejected"
        } else if run.detail.contains("negated→consistent")
            || run.detail.contains("negated→inconsistent")
        {
            "wrong_answer"
        } else {
            return Err(format!(
                "unrecognized entailment adapter result: {}",
                run.detail
            ));
        };
        let mut result = outcome(status, run.detail);
        if matches!(status, "pass" | "wrong_answer") {
            let entailed = (kind == TestType::PositiveEntailment) == run.passed;
            result["actual"] = json!(if entailed { "entailed" } else { "not_entailed" });
        }
        result["adapter"] = json!(
            "sroiq_conformance::owl2::check_entailment; mismatches require adapter validation"
        );
        result
    };
    result["parsed"] = parsed;
    Ok(result)
}

fn execute() -> Result<Value, String> {
    let mut args = std::env::args_os().skip(1);
    let path = PathBuf::from(
        args.next()
            .ok_or("usage: official-owl2 /path/to/job.json")?,
    );
    if args.next().is_some() {
        return Err("usage: official-owl2 /path/to/job.json".into());
    }
    let job: Value =
        serde_json::from_slice(&std::fs::read(&path).map_err(|error| error.to_string())?)
            .map_err(|error| error.to_string())?;
    run(&job, path.parent().ok_or("job has no parent directory")?)
}

fn main() {
    match execute() {
        Ok(result) => println!("{result}"),
        Err(error) => {
            eprintln!("official-owl2: {error}");
            std::process::exit(2);
        }
    }
}
