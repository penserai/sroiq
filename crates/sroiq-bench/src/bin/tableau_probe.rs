//! Tableau-only diagnostics for an import-free OFN source. This deliberately
//! bypasses finite-model dispatch and is not an official conformance worker.
#![recursion_limit = "256"]

use serde_json::json;
use sroiq_syntax::{Concept, ConceptName, Ontology};
use sroiq_tableau::{
    AlchReasoner, CompiledOntology, Consistency, ConsistencyReport, DefinitionPreparation, Proof,
    ReasonerSession, SatisfiabilityResult, explain_unsatisfiability,
};
use std::collections::BTreeMap;
use std::sync::Arc;
use std::time::Instant;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let input = args.next().ok_or(
        "usage: tableau-probe INPUT.ofn [SUPPORT.ofn|-] [original|legacy|shared|adaptive] [CONCEPT_RAW]",
    )?;
    let support_path = args.next().filter(|path| path != "-");
    let preparation_name = args.next();
    let preparation = match preparation_name.as_deref() {
        None => None,
        Some("original") => Some(DefinitionPreparation::Original),
        Some("legacy") => Some(DefinitionPreparation::BoundedExpansion),
        Some("shared") => Some(DefinitionPreparation::Shared),
        Some("adaptive") => Some(DefinitionPreparation::Adaptive),
        Some(_) => return Err("unknown preparation policy".into()),
    };
    let concept_raw = args.next().map(|raw| raw.parse::<u32>()).transpose()?;
    if args.next().is_some() {
        return Err("too many arguments".into());
    }
    let source =
        sroiq_io::ofn::parse(&std::fs::read_to_string(&input)?).map_err(|e| format!("{e:?}"))?;
    if !source.imports().is_empty() {
        return Err("resolve imports before probing the tableau".into());
    }
    let started = Instant::now();
    let mut reasoner = if let Some(policy) = preparation {
        let compiled =
            CompiledOntology::compile_with_definition_preparation(source.clone(), policy)
                .map_err(|e| format!("{e:?}"))?;
        AlchReasoner::for_compiled(Arc::new(compiled))
    } else {
        AlchReasoner::new(source.clone()).map_err(|e| format!("{e:?}"))?
    };
    let compiled_ms = started.elapsed().as_secs_f64() * 1000.0;
    let agenda_policy = reasoner.agenda_policy();
    let concept = concept_raw.map(ConceptName::from_raw);
    if let Some(concept) = concept
        && source.interner().resolve_concept(concept).is_none()
    {
        return Err(format!(
            "concept id {} is outside the source interner",
            concept.as_u32()
        )
        .into());
    }
    let mut body_widths = BTreeMap::<usize, u64>::new();
    let mut head_widths = BTreeMap::<usize, u64>::new();
    let mut disjunctive_sources = BTreeMap::<u32, u64>::new();
    for clause in &reasoner.compiled.absorbed {
        *body_widths.entry(clause.body.len()).or_default() += 1;
        *head_widths.entry(clause.head.len()).or_default() += 1;
        if clause.head.len() > 1 {
            *disjunctive_sources
                .entry(clause.source_axiom.as_u32())
                .or_default() += 1;
        }
    }
    let mut top_disjunctive_sources = disjunctive_sources.into_iter().collect::<Vec<_>>();
    top_disjunctive_sources.sort_by_key(|&(source, count)| (std::cmp::Reverse(count), source));
    top_disjunctive_sources.truncate(16);
    let report = match concept {
        Some(concept) => {
            let session = ReasonerSession::from_compiled(Arc::clone(&reasoner.compiled));
            let report = session.is_satisfiable_report(&Concept::Named(concept))?;
            ConsistencyReport {
                verdict: match report.verdict {
                    SatisfiabilityResult::Satisfiable => Consistency::Consistent,
                    SatisfiabilityResult::Unsatisfiable => Consistency::Inconsistent,
                    SatisfiabilityResult::Unknown => Consistency::Unknown,
                },
                incompleteness_reasons: report.incompleteness_reasons,
                search_profile: report.search_profile,
            }
        }
        None => reasoner.check_consistency_report(),
    };
    let verdict = report.verdict;
    let elapsed_ms = started.elapsed().as_secs_f64() * 1000.0;
    let profile = report.search_profile;
    let mut top_clause_firing_counts = profile
        .clause_firings
        .iter()
        .map(|(&clause, &firings)| (firings, clause))
        .collect::<Vec<_>>();
    top_clause_firing_counts.sort_unstable_by(|left, right| right.cmp(left));
    top_clause_firing_counts.truncate(20);
    let top_clause_firings = top_clause_firing_counts
        .iter()
        .filter_map(|&(firings, clause)| {
            let normalized = reasoner.compiled.absorbed.get(clause as usize)?;
            let source_axiom = normalized.source_axiom.as_u32();
            Some(json!({
                "clause":clause,
                "firings":firings,
                "source_axiom":source_axiom,
                "body":format!("{:?}", normalized.body),
                "head":format!("{:?}", normalized.head),
                "source":source.axiom(sroiq_syntax::AxiomId::from_raw(source_axiom))
                    .map(|axiom| format!("{axiom:?}")),
            }))
        })
        .collect::<Vec<_>>();
    let mut top_witness_definitions = profile
        .witness_nodes_by_definition
        .iter()
        .map(|(&concept, &nodes)| (nodes, concept))
        .collect::<Vec<_>>();
    top_witness_definitions.sort_unstable_by(|left, right| right.cmp(left));
    top_witness_definitions.truncate(20);
    let top_witness_definitions = top_witness_definitions
        .iter()
        .map(|&(nodes, concept)| {
            let concept = ConceptName::from_raw(concept);
            json!({
                "concept":concept.as_u32(),
                "iri":source.interner().resolve_concept(concept),
                "nodes":nodes,
                "definition":reasoner.compiled.definitions.get(&concept).map(|d| format!("{d:?}")),
            })
        })
        .collect::<Vec<_>>();
    let mut top_branch_clauses = profile
        .branch_clause_firings
        .iter()
        .map(|(&clause, &count)| {
            let source_axiom = reasoner
                .compiled
                .absorbed
                .get(clause as usize)
                .map(|normalized| normalized.source_axiom.as_u32());
            (clause, count, source_axiom)
        })
        .collect::<Vec<_>>();
    top_branch_clauses.sort_by_key(|&(clause, count, _)| (std::cmp::Reverse(count), clause));
    top_branch_clauses.truncate(16);
    let top_branch_clause_shapes = top_branch_clauses
        .iter()
        .filter_map(|&(clause, count, source_axiom)| {
            let normalized = reasoner.compiled.absorbed.get(clause as usize)?;
            Some(json!({
                "clause": clause,
                "count": count,
                "source_axiom": source_axiom,
                "body": format!("{:?}", normalized.body),
                "head": format!("{:?}", normalized.head),
                "source": source_axiom
                    .and_then(|id| source.axiom(sroiq_syntax::AxiomId::from_raw(id)))
                    .map(|axiom| format!("{axiom:?}")),
            }))
        })
        .collect::<Vec<_>>();
    let incompleteness_reasons = report
        .incompleteness_reasons
        .iter()
        .map(|reason| format!("{reason:?}"))
        .collect::<Vec<_>>();
    let mut used_axioms = Vec::new();
    if verdict == Consistency::Inconsistent {
        let root = reasoner
            .witness_clash
            .or_else(|| reasoner.tableau.clashes.last().copied());
        let proof = if let Some(root) = root {
            Some(Proof {
                root,
                graph: reasoner.tableau.proof.clone(),
                ontology: source.clone(),
                clause_sources: reasoner
                    .compiled
                    .absorbed
                    .iter()
                    .map(|c| c.source_axiom)
                    .collect(),
                source_origins: reasoner.compiled.source_origins.clone(),
            })
        } else if support_path.is_some()
            && let Some(concept) = concept
        {
            explain_unsatisfiability(&source, &Concept::Named(concept))?
        } else {
            None
        };
        if let Some(proof) = proof {
            let used = proof.used_axioms();
            used_axioms = used.iter().map(|id| id.as_u32()).collect();
            if let Some(path) = support_path {
                let mut support = Ontology::with_interner(source.interner().clone());
                for (id, axiom) in source.axioms() {
                    if used.contains(&id) {
                        support.add_axiom(axiom.clone());
                    }
                }
                std::fs::write(path, sroiq_io::emit::emit(&support))?;
            }
        }
    }
    let agenda = json!({
        "snapshot_attempts":profile.agenda_snapshot_attempts,
        "snapshot_completions":profile.agenda_snapshot_completions,
        "snapshot_cancellations":profile.agenda_snapshot_cancellations,
        "snapshot_handles_copied":profile.agenda_snapshot_handles_copied,
        "snapshot_handle_bytes_copied":profile.agenda_snapshot_handle_bytes_copied,
        "snapshot_restores":profile.agenda_snapshot_restores,
        "max_snapshot_entries":profile.max_agenda_snapshot_entries,
        "selected_payload_clones":profile.agenda_selected_payload_clones,
        "selected_payload_clone_records":profile.agenda_selected_payload_clone_records,
        "mutations":profile.agenda_mutations,
        "journal_entries_recorded":profile.agenda_journal_entries_recorded,
        "journal_undo_operations":profile.agenda_journal_undo_operations,
        "checkpoints_created":profile.agenda_checkpoints_created,
        "checkpoints_restored":profile.agenda_checkpoints_restored,
        "checkpoints_released":profile.agenda_checkpoints_released,
        "reclamation_candidates_examined":profile.agenda_reclamation_candidates_examined,
        "max_live_entries":profile.max_agenda_live_entries,
        "max_retained_entries":profile.max_agenda_retained_entries,
        "max_retained_payload_bytes_estimate":profile.max_agenda_retained_payload_bytes_estimate,
        "max_journal_entries":profile.max_agenda_journal_entries,
        "max_active_checkpoints":profile.max_agenda_active_checkpoints,
        "max_arena_slots":profile.max_agenda_arena_slots,
    });
    println!(
        "{}",
        json!({
            "schema":1,"input":input,"status":format!("{verdict:?}"),
            "concept":concept.map(|c| json!({
                "raw":c.as_u32(),
                "iri":source.interner().resolve_concept(c),
            })),
            "incompleteness_reasons":incompleteness_reasons,
            "preparation":preparation_name.as_deref().unwrap_or("environment"),
            "agenda_policy":format!("{agenda_policy:?}"),
            "shared_graph":reasoner.compiled.definition_plan.shared_stats().is_some(),
            "compiled_clauses":reasoner.compiled.absorbed.len(),
            "clause_body_widths":body_widths,
            "clause_head_widths":head_widths,
            "top_disjunctive_sources":top_disjunctive_sources,
            "compile_ms":compiled_ms,"total_ms":elapsed_ms,"source_axioms":source.len(),
            "support_axioms":used_axioms,
            "saturation_iterations":profile.saturation_iterations,
            "top_clause_firings":top_clause_firings,
            "absorption_firings":profile.absorption_firings,
            "rule_expansion_firings":profile.rule_expansion_firings,
            "top_witness_definitions":top_witness_definitions,
            "branch_points":profile.branch_points,"alternatives_tried":profile.alternatives_tried,
            "top_branch_clauses":top_branch_clauses,
            "top_branch_clause_shapes":top_branch_clause_shapes,
            "cdbj_retries":profile.cdbj_retries,"cdbj_skips":profile.cdbj_skips,
            "branch_exhaustions":profile.branch_exhaustions,"resource_halts":profile.resource_halts,
            "number_completion_attempts":profile.number_completion_attempts,
            "number_choice_publication_attempts":profile.number_choice_publication_attempts,
            "number_merge_publication_attempts":profile.number_merge_publication_attempts,
            "number_clash_publication_attempts":profile.number_clash_publication_attempts,
            "reactive_atmost_publication_attempts":profile.reactive_atmost_publication_attempts,
            "max_ni_nominal_count":profile.max_ni_nominal_count,
            "data_witness_extensions":profile.data_witness_extensions,
            "data_witness_extension_attempts":profile.data_witness_extension_attempts,
            "data_witness_extension_alternative_rollbacks":profile.data_witness_extension_alternative_rollbacks,
            "data_witness_rejection_publications":profile.data_witness_rejection_publications,
            "population_clashes":profile.population_clashes,
            "successor_cover_clashes":profile.successor_cover_clashes,
            "population_lemmas":reasoner.compiled.population.empty.len(),
            "population_extract_ns":reasoner.compiled.population.statistics.extraction_ns,
            "population_propose_ns":reasoner.compiled.population.statistics.proposal_ns,
            "population_verify_ns":reasoner.compiled.population.statistics.verification_ns,
            "population_budget_miss":reasoner.compiled.population.statistics.budget_miss,
            "population_fibre_certificate":reasoner.compiled.population.divisibility.is_some(),
            "population_fibre_extract_propose_ns":reasoner.compiled.population.statistics.fibre_extract_propose_ns,
            "population_fibre_verify_ns":reasoner.compiled.population.statistics.fibre_verify_ns,
            "population_fibre_budget_miss":reasoner.compiled.population.statistics.fibre_budget_miss,
            "agenda":agenda,
            "max_branch_depth":profile.max_branch_depth,"max_queue_len":profile.max_queue_len,
            "max_node_count":profile.max_node_count,
            "max_proof_node_count":profile.max_proof_node_count,
            "max_retained_firing_count":profile.max_retained_firing_count,
            "max_forall_token_count":profile.max_forall_token_count,
            "max_synthetic_individual_offset":profile.max_synthetic_individual_offset,
            "live_nodes":reasoner.tableau.abox.node_count(),"allocated_nodes":reasoner.tableau.abox.raw_node_count()
        })
    );
    Ok(())
}
