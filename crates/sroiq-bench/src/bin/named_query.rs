//! Exercise the public named-subsumption API and export a retained checked witness.
use serde_json::json;
use sroiq_syntax::{Concept, ConceptName, DataPropertyName, IndividualName, RoleName};
use sroiq_tableau::ReasonerSession;
use sroiq_tableau::finite_model::{ModelQuery, QueryLimits};
use std::time::Instant;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let _ = tracing_subscriber::fmt()
        .with_env_filter(
            tracing_subscriber::EnvFilter::try_from_default_env()
                .unwrap_or_else(|_| tracing_subscriber::EnvFilter::new("warn")),
        )
        .with_writer(std::io::stderr)
        .with_ansi(false)
        .try_init();
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    if args.len() != 4 {
        return Err("usage: named-query INPUT.ofn REPORT.json SUBCLASS_IRI SUPERCLASS_IRI".into());
    }
    let source = sroiq_io::ofn::parse(&std::fs::read_to_string(&args[0])?)
        .map_err(|errors| format!("{errors:?}"))?;
    let sub = source
        .interner()
        .get_concept(&args[2])
        .ok_or("unknown subclass")?;
    let sup = source
        .interner()
        .get_concept(&args[3])
        .ok_or("unknown superclass")?;
    let started = Instant::now();
    let session = ReasonerSession::from_ontology(source)?;
    let preparation_ms = started.elapsed().as_secs_f64() * 1000.0;
    let started = Instant::now();
    let result = session.is_named_subsumed_by(sub, sup)?;
    let query_ms = started.elapsed().as_secs_f64() * 1000.0;
    let stats = session.countermodel_stats();
    let source = &session.compiled().source_ontology;
    let i = source.interner();
    let mut report = json!({
        "input": args[0], "query": ["not-sub", args[2], args[3]],
        "verdict": format!("{result:?}"), "preparation_ms": preparation_ms, "query_ms": query_ms,
        "source_axioms": source.len(),
        "counters": {"program_builds": stats.program_builds,
            "conditioned_attempts": stats.conditioned_attempts,
            "conditioned_witnesses": stats.conditioned_witnesses, "sub_fallbacks": stats.sub_fallbacks},
        "signature": {
            "classes": (0..i.concept_count()).map(|n| i.resolve_concept(ConceptName::from_raw(n as u32)).unwrap()).collect::<Vec<_>>(),
            "roles": (0..i.role_count()).map(|n| i.resolve_role(RoleName::from_raw(n as u32)).unwrap()).collect::<Vec<_>>(),
            "individuals": (0..i.individual_count()).map(|n| i.resolve_individual(IndividualName::from_raw(n as u32)).unwrap()).collect::<Vec<_>>(),
            "data": (0..i.data_property_count()).map(|n| i.resolve_data_property(DataPropertyName::from_raw(n as u32)).unwrap()).collect::<Vec<_>>()
        }
    });
    if let Some(witness) = session.countermodel_witness(
        ModelQuery::NotSubsumed(&Concept::Named(sub), &Concept::Named(sup)),
        &QueryLimits::default(),
        None,
    )? {
        let model = witness.model().interpretation();
        report["object"] = json!(witness.object());
        report["model"] = json!({"objects": model.objects, "individuals": model.individuals,
            "classes": model.classes, "roles": model.roles,
            "data": model.data.iter().map(|r| r.iter().map(|(x,v)| (*x,v.to_string())).collect::<Vec<_>>()).collect::<Vec<_>>()});
    }
    std::fs::write(&args[1], serde_json::to_vec_pretty(&report)?)?;
    println!(
        "{}",
        json!({"report":args[1], "verdict":report["verdict"],
        "preparation_ms":preparation_ms, "query_ms":query_ms, "checked_model":report.get("model").is_some()})
    );
    Ok(())
}
