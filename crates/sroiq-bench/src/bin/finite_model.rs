//! Candidate diagnostics on an expanded OFN source. Not a conformance worker.
use serde_json::json;
use sroiq_syntax::{Concept, ConceptName, DataPropertyName, IndividualName, RoleName};
use sroiq_tableau::ReasonerSession;
use sroiq_tableau::finite_model::{
    CandidateLimits, CandidateResult, ModelQuery, PreparedCandidate, find_model,
    find_primary_quotient_model_with_fresh_objects, find_quotient_model, propose, validate_model,
};
use std::sync::Arc;
use std::time::Duration;
use std::time::Instant;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let input = args.next().ok_or(
        "usage: finite-model INPUT.ofn [MODEL.json] [--satisfiable-raw ID] \
             [--deny-raw ID] [--satisfiable-fresh N]",
    )?;
    let mut output = None;
    let mut scale = 1usize;
    let mut diagnose_rejection = false;
    let mut fresh_objects = 0usize;
    let mut quotient = false;
    let mut quotient_fresh = None;
    let mut satisfiable_raw = None;
    let mut satisfiable_fresh = None;
    let mut deny_raw = None;
    let mut sat_mib = None;
    while let Some(arg) = args.next() {
        if arg == "--scale" {
            scale = args
                .next()
                .ok_or("--scale requires a positive integer")?
                .parse::<usize>()?
                .max(1);
        } else if arg == "--diagnose-rejection" {
            diagnose_rejection = true;
        } else if arg == "--fresh" {
            fresh_objects = args
                .next()
                .ok_or("--fresh requires a non-negative integer")?
                .parse::<usize>()?;
        } else if arg == "--quotient" {
            quotient = true;
        } else if arg == "--quotient-fresh" {
            quotient_fresh = Some(
                args.next()
                    .ok_or("--quotient-fresh requires a non-negative integer")?
                    .parse::<usize>()?,
            );
        } else if arg == "--satisfiable-raw" {
            satisfiable_raw = Some(
                args.next()
                    .ok_or("--satisfiable-raw requires a concept id")?
                    .parse::<u32>()?,
            );
        } else if arg == "--satisfiable-fresh" {
            satisfiable_fresh = Some(
                args.next()
                    .ok_or("--satisfiable-fresh requires a non-negative integer")?
                    .parse::<usize>()?,
            );
        } else if arg == "--deny-raw" {
            deny_raw = Some(
                args.next()
                    .ok_or("--deny-raw requires a concept id")?
                    .parse::<u32>()?,
            );
        } else if arg == "--sat-mib" {
            sat_mib = Some(
                args.next()
                    .ok_or("--sat-mib requires a positive integer")?
                    .parse::<usize>()?
                    .max(1),
            );
        } else if output.replace(arg).is_some() {
            return Err("too many output paths".into());
        }
    }
    let started = Instant::now();
    let source = Arc::new(
        sroiq_io::ofn::parse(&std::fs::read_to_string(&input)?).map_err(|e| format!("{e:?}"))?,
    );
    let mut limits = CandidateLimits::default();
    if scale > 1 {
        limits.individual_names = limits.individual_names.saturating_mul(scale);
        limits.axioms = limits.axioms.saturating_mul(scale);
        limits.source_nodes = limits.source_nodes.saturating_mul(scale);
        limits.edges = limits.edges.saturating_mul(scale);
        limits.variables = limits.variables.saturating_mul(scale);
        limits.clauses = limits.clauses.saturating_mul(scale);
        limits.cnf_literals = limits.cnf_literals.saturating_mul(scale);
        limits.expression_cells = limits.expression_cells.saturating_mul(scale);
        limits.operations = limits.operations.saturating_mul(scale);
        // Keep the diagnostic request within the native solver's default
        // process-wide admission authority. Larger logical limits should not
        // fail before solving merely because their reservation exceeds it.
        limits.sat_bytes = limits
            .sat_bytes
            .saturating_mul(scale)
            .min(2 * 1024 * 1024 * 1024);
        limits.rust_bytes = limits.rust_bytes.saturating_mul(scale);
        limits.propagations = limits.propagations.saturating_mul(scale as u64);
        limits.time = Duration::from_millis(2_000u64.saturating_mul(scale as u64));
    }
    if let Some(mib) = sat_mib {
        limits.sat_bytes = mib.saturating_mul(1024 * 1024);
    }
    if let Some(raw) = satisfiable_raw {
        let name = ConceptName::from_raw(raw);
        let iri = source
            .interner()
            .resolve_concept(name)
            .ok_or("concept id is outside the source signature")?;
        let root = Concept::Named(name);
        let denied = deny_raw.map(ConceptName::from_raw);
        let denied_concept = denied.map(Concept::Named);
        let denied_iri = denied
            .map(|candidate| {
                source
                    .interner()
                    .resolve_concept(candidate)
                    .ok_or("denied concept id is outside the source signature")
            })
            .transpose()?;
        let query = denied_concept
            .as_ref()
            .map_or(ModelQuery::Satisfiable(&root), |candidate| {
                ModelQuery::NotSubsumed(&root, candidate)
            });
        let result = if let Some(fresh) = satisfiable_fresh {
            PreparedCandidate::prepare_with_fresh_objects(Arc::clone(&source), fresh, &limits, None)
                .and_then(|candidate| candidate.find_witness(&source, query, &limits, None))
        } else {
            let session = ReasonerSession::from_ontology((*source).clone())?
                .with_finite_models(true)
                .with_countermodel_reuse(true)
                .with_conditioned_models(true)
                .with_positive_implications(true);
            session.prepare_query_countermodel(query, &limits, None)
        };
        match result {
            Ok(witness) => println!(
                "{}",
                json!({"status":"validated-witness", "input":input, "concept_raw":raw,
                    "concept":iri, "objects":witness.model().object_count(),
                    "denied_concept_raw":deny_raw, "denied_concept":denied_iri,
                    "requested_fresh_objects":satisfiable_fresh,
                    "witness_object":witness.object(), "total_ms":started.elapsed().as_secs_f64()*1000.0})
            ),
            Err(miss) => println!(
                "{}",
                json!({"status":"miss", "reason":format!("{miss:?}"), "input":input,
                    "concept_raw":raw, "concept":iri,
                    "denied_concept_raw":deny_raw, "denied_concept":denied_iri,
                    "requested_fresh_objects":satisfiable_fresh,
                    "total_ms":started.elapsed().as_secs_f64()*1000.0})
            ),
        }
        return Ok(());
    }
    let result = if let Some(fresh) = quotient_fresh {
        find_primary_quotient_model_with_fresh_objects(Arc::clone(&source), fresh, &limits, None)
            .map_err(|miss| format!("{miss:?}"))
            .map(|model| Arc::try_unwrap(model).expect("sole diagnostic model owner"))
    } else if quotient {
        find_quotient_model(Arc::clone(&source), &limits, None)
            .map_err(|miss| format!("{miss:?}"))
            .map(|model| Arc::try_unwrap(model).expect("sole diagnostic model owner"))
    } else if fresh_objects > 0 {
        PreparedCandidate::prepare_with_fresh_objects(
            Arc::clone(&source),
            fresh_objects,
            &limits,
            None,
        )
        .and_then(|candidate| candidate.find_model(&source, &limits, None))
        .map_err(|miss| format!("{miss:?}"))
        .map(|model| Arc::try_unwrap(model).expect("sole diagnostic model owner"))
    } else if diagnose_rejection {
        match propose(&source, &limits, None) {
            CandidateResult::Found(model) => validate_model(&source, *model, &limits, None)
                .and_then(|model| model.into_owned(Arc::clone(&source)))
                .map_err(|rejection| format!("{rejection:?}")),
            CandidateResult::Miss(miss) => Err(format!("{miss:?}")),
        }
    } else {
        find_model(&source, &limits, None)
            .and_then(|model| {
                model
                    .into_owned(Arc::clone(&source))
                    .map_err(|_| sroiq_tableau::finite_model::CandidateMiss::Rejected)
            })
            .map_err(|miss| format!("{miss:?}"))
    };
    match result {
        Ok(model) => {
            let m = model.interpretation();
            let s = model.stats();
            println!(
                "{}",
                json!({"status":"validated", "input":input, "objects":m.objects,
                "variables":s.variables,"clauses":s.clauses,"candidate_edges":s.edges,
                "expression_nodes":s.expression_nodes,"expression_edges":s.expression_edges,
                "expression_intern_hits":s.expression_intern_hits,"expression_cache_hits":s.expression_cache_hits,
                "expression_work":s.expression_work,"expression_charged_bytes":s.expression_bytes,
                "preparation_ms":s.preparation.as_secs_f64()*1000.0,"solve_ms":s.solving.as_secs_f64()*1000.0,
                "validation_ms":s.validation.as_secs_f64()*1000.0,"total_ms":started.elapsed().as_secs_f64()*1000.0})
            );
            if let Some(path) = output {
                std::fs::write(
                    path,
                    serde_json::to_vec_pretty(&json!({"schema":1,"input":input,
                    "objects":m.objects,"individuals":m.individuals,"classes":m.classes,"roles":m.roles,
                    "data":m.data.iter().map(|row| row.iter().map(|(object,value)| (*object,value.to_string())).collect::<Vec<_>>()).collect::<Vec<_>>(),
                    "signature": {
                        "individuals": (0..m.individuals.len()).map(|i| source.interner().resolve_individual(IndividualName::from_raw(i as u32)).unwrap()).collect::<Vec<_>>(),
                        "classes": (0..m.classes.len()).map(|i| source.interner().resolve_concept(ConceptName::from_raw(i as u32)).unwrap()).collect::<Vec<_>>(),
                        "roles": (0..m.roles.len()).map(|i| source.interner().resolve_role(RoleName::from_raw(i as u32)).unwrap()).collect::<Vec<_>>(),
                        "data": (0..m.data.len()).map(|i| source.interner().resolve_data_property(DataPropertyName::from_raw(i as u32)).unwrap()).collect::<Vec<_>>()
                    }}))?,
                )?;
            }
        }
        Err(miss) => println!(
            "{}",
            json!({"status":"miss","reason":miss,"input":input,
            "total_ms":started.elapsed().as_secs_f64()*1000.0})
        ),
    }
    Ok(())
}
