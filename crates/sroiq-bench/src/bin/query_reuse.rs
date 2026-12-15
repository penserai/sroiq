//! Full-task paired diagnostics. An external controller supplies wall/RSS
//! limits and hashes; this worker reports all results and snapshot counters.
use serde_json::{Value, json};
use sroiq_syntax::{ConceptName, IndividualName};
use sroiq_tableau::closure_discovery::{DiscoveryOptions, NamedConsequence};
use sroiq_tableau::finite_model::OwnedValidatedModel;
use sroiq_tableau::services::{ConditionedQueryStats, CountermodelStats, ReasonerSession};
use sroiq_tableau::{Consistency, ForallMode};
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;

#[path = "query_reuse/edits.rs"]
mod edits;

fn query_shape(s: ConditionedQueryStats) -> Value {
    json!({"queries":s.queries,"attempts":s.attempts,"witnesses":s.witnesses,
        "misses":s.misses,"bounded_unsat":s.bounded_unsat,"ns":s.ns,
        "work":s.work,"copied_cnf_bytes":s.copied_cnf_bytes,
        "costs":{"program_ns":s.costs.program_ns,"overlay_ns":s.costs.overlay_ns,"sat_input_ns":s.costs.sat_input_ns,"native_load_ns":s.costs.native_load_ns,"native_search_ns":s.costs.native_search_ns,"native_extract_ns":s.costs.native_extract_ns,"native_teardown_ns":s.costs.native_teardown_ns,"model_extract_ns":s.costs.model_extract_ns,"validation_ns":s.costs.validation_ns,"query_check_ns":s.costs.query_check_ns,"packing_ns":s.costs.packing_ns,"other_ns":s.other_ns}})
}

fn stats(s: CountermodelStats) -> Value {
    let batch = json!({"runs":s.batch_runs,
        "considered":s.batch_considered,
        "denials":s.batch_denials,
        "duplicates":s.batch_duplicates,
        "positive_skipped":s.batch_positive_skipped,
        "cached_skipped":s.batch_cached_skipped,
        "attempts":s.batch_attempts,
        "model_admissions":s.batch_model_admissions,
        "witnesses":s.batch_witnesses,
        "unsat":s.batch_unsat,
        "splits":s.batch_splits,
        "budget_misses":s.batch_budget_misses,
        "unsupported":s.batch_unsupported,
        "busy":s.batch_busy,
        "solver_unknown":s.batch_solver_unknown,
        "rejected":s.batch_rejected,
        "cancelled":s.batch_cancelled,
        "work":s.batch_work,
        "bytes":s.batch_bytes,
        "copied_cnf_bytes":s.batch_copied_cnf_bytes,
        "propagations_reserved":s.batch_propagations_reserved,
        "ns":s.batch_ns});
    let mut result = json!({"program_attempts":s.program_attempts,"program_builds":s.program_builds,
        "program_hits":s.program_hits,"conditioned_attempts":s.conditioned_attempts,
        "conditioned_witnesses":s.conditioned_witnesses,"conditioned_misses":s.conditioned_misses,
        "bounded_unsat_misses":s.bounded_unsat_misses,"cancellations":s.cancellations,
        "clause_reductions":s.clause_reductions,"prefix_builds":s.prefix_builds,"prefix_misses":s.prefix_misses,"prefix_witnesses":s.prefix_witnesses,
        "copied_cnf_bytes":s.copied_cnf_bytes,"conditioned_ns":s.conditioned_ns,
        "conditioned_work":s.conditioned_work,"evictions":s.evictions,
        "packing_attempts":s.packing_attempts,"packing_misses":s.packing_misses,
        "packing_ns":s.packing_ns,"compact_models":s.compact_models,"model_capacity":s.model_capacity,
        "retained_models":s.retained_models,"retained_program_bytes":s.retained_program_bytes,
        "attempts":s.attempts,"found":s.found,"misses":s.misses,
        "preparation_ns":s.preparation_ns,"retained_bytes":s.retained_bytes,
        "consistency_hits":s.consistency_hits,"query_checks":s.query_checks,
        "satisfiable_hits":s.satisfiable_hits,"subsumption_hits":s.subsumption_hits,
        "instance_hits":s.instance_hits,"inconclusive":s.inconclusive,
        "query_rejections":s.query_rejections,"sat_fallbacks":s.sat_fallbacks,
        "sub_fallbacks":s.sub_fallbacks,"instance_fallbacks":s.instance_fallbacks,
        "pseudo_model_builds":s.pseudo_model_builds,"completion_builds":s.completion_builds});
    result["post_wait_rechecks"] = json!(s.post_wait_rechecks);
    result["post_wait_witnesses"] = json!(s.post_wait_witnesses);
    result["joint_refinement"] = json!({
        "scans": s.joint_refinement_scans,
        "targets": s.joint_refinement_targets,
        "attempts": s.joint_refinement_attempts,
        "models": s.joint_refinement_models,
        "fallbacks": s.joint_refinement_fallbacks,
        "waits": s.joint_refinement_waits,
        "reuses": s.joint_refinement_reuses,
    });
    result["conditioned_by_program"] = json!({"prefix":query_shape(s.conditioned_programs[0]),"base":query_shape(s.conditioned_programs[1]),"extended":query_shape(s.conditioned_programs[2]),"other":query_shape(s.conditioned_programs[3])});
    let c = s.coverage;
    result["coverage"] = json!({"enabled":c.enabled,"attempts":c.attempts,"accepted":c.accepted,
        "rejected":c.rejected,"duplicates":c.duplicates,"evictions":c.evictions,"fifo_evictions":c.fifo_evictions,
        "signature_misses":c.signature_misses,"resource_misses":c.resource_misses,
        "projection_misses":c.projection_misses,"selection_misses":c.selection_misses,
        "source_rejections":c.source_rejections,"lookups":c.lookups,"hits":c.hits,"misses":c.misses,
        "fallback_lookups":c.fallback_lookups,"work":c.work,"ns":c.ns,"index_bytes":c.index_bytes,
        "indexed_models":c.indexed_models,"peak_estimated_bytes":c.peak_estimated_bytes});
    let f = s.checked_counterexamples;
    result["checked_counterexamples"] = json!({"enabled":f.enabled,"observations":f.observations,
        "derived_facts":f.derived_facts,"queries":f.queries,"hits":f.hits,
        "source_rejections":f.source_rejections,"budget_misses":f.budget_misses,
        "cancellations":f.cancellations,"work":f.work,"bytes":f.bytes});
    let native = s.retained_sat;
    result["retained_sat"] = json!({"created":native.created,"reused":native.reused,"solves":native.solves,"witnesses":native.witnesses,"bounded_unsat":native.bounded_unsat,"discarded":native.discarded,"busy":native.busy,"process_busy":native.process_busy,"process_idle_evicted":native.process_idle_evicted,"process_waiting":native.process_waiting,"process_wait_limit_ms":native.process_wait_limit_ms,"process_waiter_limit":native.process_waiter_limit,"process_queued":native.process_queued,"process_wait_admitted":native.process_wait_admitted,"process_wait_timed_out":native.process_wait_timed_out,"process_wait_cancelled":native.process_wait_cancelled,"process_wait_budget_exhausted":native.process_wait_budget_exhausted,"process_wait_lineage_busy":native.process_wait_lineage_busy,"process_wait_queue_full":native.process_wait_queue_full,"process_wait_ns":native.process_wait_ns,"stale":native.stale,"evicted":native.evicted,"rebuilt":native.rebuilt,"owners":native.owners,"reserved_bytes":native.reserved_bytes,"process_owners":native.process_owners,"process_reserved_bytes":native.process_reserved_bytes,"process_peak_owners":native.process_peak_owners,"process_peak_reserved_bytes":native.process_peak_reserved_bytes,"process_owner_limit":native.process_owner_limit,"process_byte_limit":native.process_byte_limit,"idle":native.idle});
    result["conditioned_by_query"] = json!({
        "satisfiable":query_shape(s.conditioned_satisfiable),
        "subsumption":query_shape(s.conditioned_subsumption),
        "instance":query_shape(s.conditioned_instance)});
    let s = s.classification_batch;
    result["classification_batch"] = json!({"runs":s.runs,"considered":s.considered,"selected":s.selected,"duplicates":s.duplicates,"known_skipped":s.known_skipped,"cached_skipped":s.cached_skipped,"attempts":s.attempts,"models":s.models,"witnesses":s.witnesses,"unsat":s.unsat,"unknown":s.unknown,"splits":s.splits,"budget_misses":s.budget_misses,"cancelled":s.cancelled,"rejected":s.rejected,"unsupported":s.unsupported,"busy":s.busy,"work":s.work,"bytes":s.bytes,"copied_cnf_bytes":s.copied_cnf_bytes,"propagations_reserved":s.propagations_reserved,"ns":s.ns});
    result["batch"] = batch;
    result
}

fn extension_stats(session: &ReasonerSession) -> Value {
    let stats = session.type_extension_stats();
    json!({"source_checks":stats.source_checks,"source_rejections":stats.source_rejections,
        "attempts":stats.attempts,"hits":stats.hits,"misses":stats.misses,
        "circuit_breaks":stats.circuit_breaks,
        "transaction_work":stats.transaction_work,"transaction_bytes":stats.transaction_bytes,
        "transaction_budget_misses":stats.transaction_budget_misses,
        "transaction_cancellations":stats.transaction_cancellations,
        "prepublication_cancellations":stats.prepublication_cancellations,
        "fact_observations":stats.fact_observations,"derived_facts":stats.derived_facts,
        "fact_queries":stats.fact_queries,"fact_hits":stats.fact_hits,"fact_bytes":stats.fact_bytes,
        "frontier_runs":stats.frontier_runs,"frontier_candidates":stats.frontier_candidates,
        "frontier_certificates":stats.frontier_certificates,"frontier_facts":stats.frontier_facts,
        "frontier_cancellations":stats.frontier_cancellations,"frontier_skips":stats.frontier_skips,
        "frontier_work":stats.frontier_work,"frontier_bytes":stats.frontier_bytes,
        "frontier_budget_misses":stats.frontier_budget_misses,
        "result_cache_entries":stats.result_cache_entries,"result_cache_bytes":stats.result_cache_bytes,
        "result_cache_limit_entries":stats.result_cache_limit_entries,
        "result_cache_limit_bytes":stats.result_cache_limit_bytes,
        "result_cache_admission_skips":stats.result_cache_admission_skips})
}

fn orbit_stats(session: &ReasonerSession) -> Value {
    let stats = session.instance_orbit_stats();
    json!({"enabled":stats.enabled,"queries":stats.queries,"hits":stats.hits,"frontier_runs":stats.frontier_runs,
        "candidates":stats.candidates,"verified_swaps":stats.verified_swaps,
        "derived_facts":stats.derived_facts,"frontier_bytes":stats.frontier_bytes,
        "verification_work":stats.verification_work,"verification_bytes":stats.verification_bytes,
        "budget_misses":stats.budget_misses,"rejected_swaps":stats.rejected_swaps,
        "cancellations":stats.cancellations,"skips":stats.skips})
}

fn symmetry_stats(session: &ReasonerSession) -> Value {
    let stats = session.symmetry_query_stats();
    json!({"queries":stats.queries,"verification_work":stats.verification_work,
        "verification_bytes":stats.verification_bytes,"budget_misses":stats.budget_misses,
        "cancellations":stats.cancellations,
        "verified_full_swaps":stats.verified_full_swaps,
        "rejected_full_swaps":stats.rejected_full_swaps,
        "verified_schema_swaps":stats.verified_schema_swaps,
        "rejected_schema_swaps":stats.rejected_schema_swaps,
        "assertion_index_axioms":stats.assertion_index_axioms,
        "assertion_index_entries":stats.assertion_index_entries,
        "assertion_index_truncated":stats.assertion_index_truncated,
        "cache_limit_per_kind":stats.cache_limit_per_kind,
        "cache_admission_skips":stats.cache_admission_skips,
        "retained_index_bytes":stats.retained_index_bytes})
}

fn save(
    path: &Path,
    report: &Value,
    session: &ReasonerSession,
) -> Result<(), Box<dyn std::error::Error>> {
    let mut report = report.clone();
    report["counters"] = stats(session.countermodel_stats());
    report["type_extensions"] = extension_stats(session);
    report["instance_orbits"] = orbit_stats(session);
    report["symmetry_queries"] = symmetry_stats(session);
    let sat_cache = session.satisfiability_cache_stats();
    report["satisfiability_cache"] = json!({"entries":sat_cache.entries,
        "limit_entries":sat_cache.limit_entries,"admission_skips":sat_cache.admission_skips,
        "retained_bytes":sat_cache.retained_bytes});
    let sub_cache = session.subsumption_cache_stats();
    report["subsumption_cache"] = json!({"entries":sub_cache.entries,
        "limit_entries":sub_cache.limit_entries,"admission_skips":sub_cache.admission_skips,
        "retained_bytes":sub_cache.retained_bytes});
    let pseudo_models = session.pseudo_model_cache_stats();
    report["pseudo_model_cache"] = json!({"entries":pseudo_models.entries,
        "retained_bytes":pseudo_models.retained_bytes,"limit_entries":pseudo_models.limit_entries,
        "limit_bytes":pseudo_models.limit_bytes,"admission_skips":pseudo_models.admission_skips});
    let positive = session.positive_query_stats();
    report["positive"] = json!({"builds":positive.builds,"hits":positive.hits,"misses":positive.misses,
        "program":positive.program.map(|p|json!({"nodes":p.nodes,"edges":p.edges,"work":p.work,"charged_bytes":p.charged_bytes}))});
    let realize = sroiq_tableau::services::realize_call_counts();
    report["realize_calls"] = json!({"lower_bound":realize.lower_bound,
        "fallback":realize.fallback,
        "component_orbit_reuses":realize.component_orbit_reuses,
        "batch_denial_runs":realize.batch_denial_runs,
        "batch_denial_attempts":realize.batch_denial_attempts,
        "batch_denial_witnesses":realize.batch_denial_witnesses,
        "parallel_queries":sroiq_tableau::services::parallel_realize_queries_fired()});
    // Expanded diagnostics are caller-owned. Serialize one model at a time so
    // a larger compact portfolio does not materialize every expansion together.
    let mut writer = BufWriter::new(std::fs::File::create(path)?);
    writer.write_all(b"{")?;
    let mut first = true;
    for (key, value) in report.as_object().expect("report object") {
        write_field(&mut writer, &mut first, key, value)?;
    }
    if let Some(model) = session.cached_countermodel() {
        write_field(&mut writer, &mut first, "model", &model_json(&model))?;
    }
    if report["status"] == "complete" {
        writer.write_all(if first {
            b"\n\"models\": ["
        } else {
            b",\n\"models\": ["
        })?;
        for (i, model) in session.cached_countermodels().iter().enumerate() {
            if i != 0 {
                writer.write_all(b",")?;
            }
            serde_json::to_writer_pretty(&mut writer, &model_json(model))?;
        }
        writer.write_all(b"]")?;
    }
    writer.write_all(b"\n}\n")?;
    writer.flush()?;
    Ok(())
}

fn model_json(model: &OwnedValidatedModel) -> Value {
    let m = model.interpretation();
    json!({"objects":m.objects,"individuals":m.individuals,"classes":m.classes,"roles":m.roles,
        "data":m.data.iter().map(|row|row.iter().map(|(x,v)|(*x,v.to_string())).collect::<Vec<_>>()).collect::<Vec<_>>()})
}
fn write_field(
    writer: &mut impl Write,
    first: &mut bool,
    key: &str,
    value: &Value,
) -> Result<(), Box<dyn std::error::Error>> {
    writer.write_all(if *first { b"\n" } else { b",\n" })?;
    *first = false;
    serde_json::to_writer(&mut *writer, key)?;
    writer.write_all(b": ")?;
    serde_json::to_writer_pretty(writer, value)?;
    Ok(())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    sroiq_tableau::services::reset_realize_call_counts();
    sroiq_tableau::services::reset_parallel_realize_queries_fired();
    if std::env::var("SROIQ_QUERY_TRACE").as_deref() == Ok("1") {
        use tracing_subscriber::fmt::format::FmtSpan;
        let _ = tracing_subscriber::fmt()
            .json()
            .flatten_event(true)
            .with_span_events(FmtSpan::NEW | FmtSpan::CLOSE)
            .with_env_filter("sroiq::query_progress=debug")
            .with_writer(std::io::stderr)
            .try_init();
    }
    let args: Vec<_> = std::env::args().skip(1).collect();
    if !(3..=7).contains(&args.len()) {
        return Err("usage: query-reuse INPUT.ofn REPORT.json REUSE(0|1) [all|classification|realization|discovery|queries|edits] [THREADS] [bfs|incremental] [EDIT_PLAN.json]".into());
    }
    let reuse = match args[2].as_str() {
        "0" => false,
        "1" => true,
        _ => return Err("reuse must be 0 or 1".into()),
    };
    let task = args.get(3).map_or("all", String::as_str);
    if ![
        "all",
        "classification",
        "realization",
        "discovery",
        "queries",
        "edits",
    ]
    .contains(&task)
    {
        return Err("unknown task".into());
    }
    let threads: usize = args.get(4).map_or(Ok(2), |n| n.parse())?;
    if threads == 0 {
        return Err("threads must be positive".into());
    }
    let mode = match args.get(5).map_or("incremental", String::as_str) {
        "bfs" => ForallMode::FullBfs,
        "incremental" => ForallMode::Incremental,
        _ => return Err("forall mode must be bfs or incremental".into()),
    };
    let output = PathBuf::from(&args[1]);
    let bytes = std::fs::read(&args[0])?;
    let started = Instant::now();
    let source =
        sroiq_io::ofn::parse(std::str::from_utf8(&bytes)?).map_err(|e| format!("{e:?}"))?;
    if !source.imports().is_empty() {
        return Err("materialize imports first".into());
    }
    let parse_ms = started.elapsed().as_secs_f64() * 1000.0;
    let session = ReasonerSession::from_ontology(source)
        .map_err(|e| format!("{e:?}"))?
        .with_finite_models(true)
        .with_countermodel_reuse(reuse)
        .with_conditioned_models(reuse)
        .with_forall_mode(mode);
    let compile_ms = started.elapsed().as_secs_f64() * 1000.0 - parse_ms;
    let source = &session.compiled().source_ontology;
    let class = |c: ConceptName| source.interner().resolve_concept(c).unwrap().to_owned();
    let individual =
        |i: IndividualName| source.interner().resolve_individual(i).unwrap().to_owned();
    let mut report = json!({"schema":1,"input":args[0],"reuse":reuse,"task":task,"threads":threads,
        "forall":format!("{mode:?}"),"status":"running","parse_ms":parse_ms,"compile_ms":compile_ms,
        "source_axioms":source.len(),"classes":source.interner().concept_count(),
        "individuals":source.interner().individual_count()});
    let phase = Instant::now();
    let consistency = session.check_consistency();
    report["consistency"] = json!(format!("{consistency:?}"));
    report["consistency_ms"] = json!(phase.elapsed().as_secs_f64() * 1000.0);
    save(&output, &report, &session)?;
    if consistency != Consistency::Consistent {
        report["status"] = json!("base_not_consistent");
        save(&output, &report, &session)?;
        return Ok(());
    }
    if task == "edits" {
        let plan = args
            .get(6)
            .ok_or("edits requires an explicit EDIT_PLAN.json")?;
        return edits::run(
            session,
            threads,
            &output,
            &mut report,
            Path::new(plan),
            started,
        );
    }
    // Serial query localization, separately labelled from complete taxonomy
    // measurements. Retain the last started query even if the process times out.
    if task == "queries" {
        let concepts: Vec<_> = (0..source.interner().concept_count())
            .map(|n| ConceptName::from_raw(n as u32))
            .collect();
        for &c in &concepts {
            report["query_progress"] = json!({"kind":"sat","class":class(c),"status":"started"});
            report["counters"] = stats(session.countermodel_stats());
            std::fs::write(&output, serde_json::to_vec_pretty(&report)?)?;
            let verdict = session
                .is_satisfiable(&sroiq_syntax::Concept::Named(c))
                .map_err(|e| format!("{e:?}"))?;
            report["query_progress"]["status"] = json!(format!("{verdict:?}"));
            if verdict == sroiq_tableau::services::SatisfiabilityResult::Unknown {
                report["status"] = json!("incomplete");
                save(&output, &report, &session)?;
                return Ok(());
            }
        }
        for &a in &concepts {
            for &b in &concepts {
                if a == b {
                    continue;
                }
                report["query_progress"] =
                    json!({"kind":"subsumption","sub":class(a),"sup":class(b),"status":"started"});
                report["counters"] = stats(session.countermodel_stats());
                std::fs::write(&output, serde_json::to_vec_pretty(&report)?)?;
                let verdict = session
                    .is_named_subsumed_by(a, b)
                    .map_err(|e| format!("{e:?}"))?;
                report["query_progress"]["status"] = json!(format!("{verdict:?}"));
                if verdict == sroiq_tableau::services::SubsumptionResult::Unknown {
                    report["status"] = json!("incomplete");
                    save(&output, &report, &session)?;
                    return Ok(());
                }
            }
        }
    }
    if task == "all" || task == "classification" {
        let phase = Instant::now();
        let hierarchy = match session.classify_with_threads(threads) {
            Ok(h) => h,
            Err(error) => {
                report["status"] = json!("incomplete");
                report["error"] = json!(format!("{error:?}"));
                save(&output, &report, &session)?;
                return Err(format!("{error:?}").into());
            }
        };
        report["classification"] = json!({
            "concepts":hierarchy.concepts.iter().map(|&c|class(c)).collect::<Vec<_>>(),
            "direct_subsumptions":hierarchy.direct_subsumptions.iter().map(|&(a,b)|(class(a),class(b))).collect::<Vec<_>>(),
            "equivalence_classes":hierarchy.equivalence_classes.iter().map(|cs|cs.iter().map(|&c|class(c)).collect::<Vec<_>>()).collect::<Vec<_>>(),
            "unsatisfiable":hierarchy.unsatisfiable.iter().map(|&c|class(c)).collect::<Vec<_>>()});
        report["classification_ms"] = json!(phase.elapsed().as_secs_f64() * 1000.0);
        save(&output, &report, &session)?;
    }
    if task == "all" || task == "realization" {
        let phase = Instant::now();
        let realization = match session.realize_with_threads(threads) {
            Ok(value) => value,
            Err(error) => {
                report["status"] = json!("incomplete");
                report["phase"] = json!("realization");
                report["error"] = json!(format!("{error:?}"));
                save(&output, &report, &session)?;
                return Err(format!("{error:?}").into());
            }
        };
        report["realization"] = json!(
            realization
                .assertions
                .iter()
                .map(|&(c, i)| (class(c), individual(i)))
                .collect::<Vec<_>>()
        );
        report["realization_ms"] = json!(phase.elapsed().as_secs_f64() * 1000.0);
        save(&output, &report, &session)?;
    }
    if task == "all" || task == "discovery" {
        let phase = Instant::now();
        let discovery = match session.discover_closures(DiscoveryOptions::default()) {
            Ok(value) => value,
            Err(error) => {
                report["status"] = json!("incomplete");
                report["phase"] = json!("discovery");
                report["error"] = json!(format!("{error:?}"));
                save(&output, &report, &session)?;
                return Err(format!("{error:?}").into());
            }
        };
        report["discovery"] = json!({"complete":discovery.complete(),"candidates":discovery.candidates_considered,
            "non_entailments":discovery.non_entailments,"countermodel_non_entailments":discovery.countermodel_non_entailments,
            "source_refutations":discovery.source_refutations,"unknown_candidates":discovery.unknown_candidates,
            "unknown_antecedents":discovery.unknown_antecedents,"missing_proofs":discovery.missing_proofs,
            "replay_failures":discovery.replay_failures,"unsatisfiable_antecedents":discovery.unsatisfiable_antecedents,
            "candidate_limit_reached":discovery.candidate_limit_reached,"result_limit_reached":discovery.result_limit_reached,
            "closures":discovery.closures.iter().map(|c|json!({
                "consequence": match c.consequence {
                    NamedConsequence::Subsumption{sub,sup} => json!({"sub":class(sub),"sup":class(sup)}),
                    NamedConsequence::Instance{individual:i,class:c} => json!({"individual":individual(i),"class":class(c)})},
                "support":c.support.iter().map(|id|id.as_u32()).collect::<Vec<_>>()
            })).collect::<Vec<_>>()});
        report["discovery_ms"] = json!(phase.elapsed().as_secs_f64() * 1000.0);
        save(&output, &report, &session)?;
    }
    report["status"] = json!("complete");
    report["total_ms"] = json!(started.elapsed().as_secs_f64() * 1000.0);
    save(&output, &report, &session)?;
    println!(
        "{}",
        json!({"status":"complete","report":output,"total_ms":report["total_ms"],"counters":stats(session.countermodel_stats())})
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn retained_sat_report_exposes_every_admission_queue_metric() {
        let report = stats(CountermodelStats::default());
        let retained = report["retained_sat"].as_object().unwrap();
        for field in [
            "process_waiting",
            "process_wait_limit_ms",
            "process_waiter_limit",
            "process_queued",
            "process_wait_admitted",
            "process_wait_timed_out",
            "process_wait_cancelled",
            "process_wait_budget_exhausted",
            "process_wait_lineage_busy",
            "process_wait_queue_full",
            "process_wait_ns",
        ] {
            assert_eq!(retained.get(field), Some(&json!(0)), "missing {field}");
        }
    }
}
