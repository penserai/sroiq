//! Standalone source-conditioned witness diagnostics. No classification claim.
use serde_json::json;
use sroiq_syntax::{Concept, ConceptName, DataPropertyName, IndividualName, RoleName};
use sroiq_tableau::finite_model::{CandidateLimits, ModelQuery, PreparedCandidate};
use std::sync::Arc;
use std::time::Instant;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if !(4..=5).contains(&args.len()) {
        return Err("usage: conditioned-query INPUT.ofn REPORT.json sat|not-sub|not-instance CLASS_IRI [SUPERCLASS_IRI|INDIVIDUAL_IRI]".into());
    }
    let source = Arc::new(
        sroiq_io::ofn::parse(&std::fs::read_to_string(&args[0])?).map_err(|e| format!("{e:?}"))?,
    );
    let named = |iri: &str| {
        source
            .interner()
            .get_concept(iri)
            .map(Concept::Named)
            .ok_or_else(|| format!("unknown source class {iri}"))
    };
    let c = named(&args[3])?;
    let d = if args[2] == "not-sub" {
        Some(named(args.get(4).ok_or("missing superclass")?)?)
    } else {
        None
    };
    let query = match args[2].as_str() {
        "sat" if args.len() == 4 => ModelQuery::Satisfiable(&c),
        "not-sub" => ModelQuery::NotSubsumed(&c, d.as_ref().unwrap()),
        "not-instance" => ModelQuery::NotInstance(
            source
                .interner()
                .get_individual(args.get(4).ok_or("missing individual")?)
                .ok_or("unknown source individual")?,
            &c,
        ),
        _ => return Err("unknown query or arguments".into()),
    };
    let limits = CandidateLimits::default();
    let started = Instant::now();
    let program = PreparedCandidate::prepare(Arc::clone(&source), &limits, None);
    let preparation_ms = started.elapsed().as_secs_f64() * 1000.0;
    let mut report = json!({"input":args[0],"query":args[2..],"preparation_ms":preparation_ms,
    "signature": {
        "classes":(0..source.interner().concept_count()).map(|n|source.interner().resolve_concept(ConceptName::from_raw(n as u32)).unwrap()).collect::<Vec<_>>(),
        "individuals":(0..source.interner().individual_count()).map(|n|source.interner().resolve_individual(IndividualName::from_raw(n as u32)).unwrap()).collect::<Vec<_>>(),
        "roles":(0..source.interner().role_count()).map(|n|source.interner().resolve_role(RoleName::from_raw(n as u32)).unwrap()).collect::<Vec<_>>(),
        "data":(0..source.interner().data_property_count()).map(|n|source.interner().resolve_data_property(DataPropertyName::from_raw(n as u32)).unwrap()).collect::<Vec<_>>()
    }});
    match program {
        Err(miss) => report["miss"] = json!(format!("{miss:?}")),
        Ok(program) => {
            report["retained_program_bytes"] = json!(program.estimated_bytes());
            let started = Instant::now();
            match program.find_witness(&source, query, &limits, None) {
                Err(miss) => report["miss"] = json!(format!("{miss:?}")),
                Ok(witness) => {
                    let m = witness.model().interpretation();
                    report["object"] = json!(witness.object());
                    report["copied_cnf_bytes"] = json!(witness.model().stats().copied_cnf_bytes);
                    report["operations"] = json!(witness.model().stats().operations);
                    report["model"] = json!({"objects":m.objects,"individuals":m.individuals,"classes":m.classes,
                        "roles":m.roles,"data":m.data.iter().map(|r|r.iter().map(|(x,v)|(*x,v.to_string())).collect::<Vec<_>>()).collect::<Vec<_>>()});
                }
            }
            report["query_ms"] = json!(started.elapsed().as_secs_f64() * 1000.0);
        }
    }
    std::fs::write(&args[1], serde_json::to_vec_pretty(&report)?)?;
    println!(
        "{}",
        json!({"report":args[1],"found":report.get("model").is_some(),"miss":report.get("miss")})
    );
    Ok(())
}
