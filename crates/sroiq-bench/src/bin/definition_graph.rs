//! Complete-task definition-preparation comparison, driven by an external
//! controller that enforces deadlines, captures process RSS and freezes inputs.
use serde_json::{Value, json};
use sroiq_tableau::{CompiledOntology, DefinitionPreparation, ForallMode, ReasonerSession};
use std::sync::Arc;
use std::time::Instant;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if !(4..=5).contains(&args.len()) {
        return Err("usage: definition-graph INPUT.ofn REPORT.json original|legacy|shared|adaptive compile|classification|realization|all [bfs|incremental]".into());
    }
    let preparation = match args[2].as_str() {
        "adaptive" => DefinitionPreparation::Adaptive,
        "original" => DefinitionPreparation::Original,
        "legacy" => DefinitionPreparation::BoundedExpansion,
        "shared" => DefinitionPreparation::Shared,
        _ => return Err("unknown preparation policy".into()),
    };
    let task = args[3].as_str();
    if !["compile", "classification", "realization", "all"].contains(&task) {
        return Err("unknown task".into());
    }
    let mode = match args.get(4).map_or("incremental", String::as_str) {
        "bfs" => ForallMode::FullBfs,
        "incremental" => ForallMode::Incremental,
        _ => return Err("unknown universal mode".into()),
    };
    let started = Instant::now();
    let source =
        sroiq_io::ofn::parse(&std::fs::read_to_string(&args[0])?).map_err(|e| format!("{e:?}"))?;
    if !source.imports().is_empty() {
        return Err("materialize imports before comparison".into());
    }
    let parse_ns = started.elapsed().as_nanos();
    let phase = Instant::now();
    let compiled = Arc::new(
        CompiledOntology::compile_with_definition_preparation(source, preparation)
            .map_err(|e| format!("{e:?}"))?,
    );
    let compile_ns = phase.elapsed().as_nanos();
    let source = compiled.source_ontology.clone();
    let class = |c| {
        source
            .interner()
            .resolve_concept(c)
            .expect("source class")
            .to_owned()
    };
    let graph = compiled.definition_plan.shared_stats().map(|s| json!({
        "expression_nodes":s.expression_nodes,"expression_edges":s.expression_edges,
        "source_nodes":s.source_nodes,"origin_nodes":s.origin_nodes,"origin_edges":s.origin_edges,
        "wrappers":s.wrappers,"wrapper_edges":s.wrapper_edges,"work":s.work,
        "charged_bytes":s.charged_bytes,"expanded_compatibility_nodes":s.expanded_compatibility_nodes
    }));
    let private_concepts: Vec<_> = (0..compiled.clausifier_state.interner.concept_count())
        .map(|raw| sroiq_syntax::ConceptName::from_raw(raw as u32))
        .filter(|&name| compiled.clausifier_state.interner.is_private_concept(name))
        .take(16)
        .map(|name| {
            compiled
                .clausifier_state
                .interner
                .resolve_concept(name)
                .unwrap()
                .to_owned()
        })
        .collect();
    let mut report = json!({"status":"started","preparation":args[2],"task":task,
        "private_concept_labels_sample":private_concepts,
        "parse_ns":parse_ns.to_string(),"compile_ns":compile_ns.to_string(),
        "source_axioms":source.len(),"selected_definitions":compiled.definition_plan.len(),
        "definitions":compiled.definitions.len(),"clauses":compiled.absorbed.len(),"graph":graph});
    std::fs::write(&args[1], serde_json::to_vec_pretty(&report)?)?;
    let session = ReasonerSession::from_compiled(compiled).with_forall_mode(mode);
    if task != "compile" {
        let phase = Instant::now();
        let consistency = session.check_consistency();
        report["consistency"] = json!(format!("{consistency:?}"));
        if consistency == sroiq_tableau::Consistency::Unknown {
            report["status"] = json!("incomplete");
            std::fs::write(&args[1], serde_json::to_vec_pretty(&report)?)?;
            return Err("consistency was not decided".into());
        }
        report["consistency_ns"] = json!(phase.elapsed().as_nanos().to_string());
    }
    if task == "classification" || task == "all" {
        let phase = Instant::now();
        match session.classify_with_threads(2) {
            Ok(h) => {
                report["classification"] = json!({"concepts":h.concepts.iter().map(|&c| class(c)).collect::<Vec<_>>(),
                    "direct_subsumptions":h.direct_subsumptions.iter().map(|&(a,b)|(class(a),class(b))).collect::<Vec<_>>(),
                    "equivalence_classes":h.equivalence_classes.iter().map(|cs|cs.iter().map(|&c|class(c)).collect::<Vec<_>>()).collect::<Vec<_>>(),
                    "unsatisfiable":h.unsatisfiable.iter().map(|&c|class(c)).collect::<Vec<_>>()});
                report["classification_ns"] = json!(phase.elapsed().as_nanos().to_string());
            }
            Err(e) => {
                report["status"] = json!("incomplete");
                report["error"] = json!(format!("{e:?}"));
                std::fs::write(&args[1], serde_json::to_vec_pretty(&report)?)?;
                return Err(format!("{e:?}").into());
            }
        }
    }
    if task == "realization" || task == "all" {
        let phase = Instant::now();
        match session.realize_with_threads(2) {
            Ok(r) => {
                report["realization"] = json!(
                    r.assertions
                        .iter()
                        .map(|&(c, i)| (
                            class(c),
                            source.interner().resolve_individual(i).unwrap().to_owned()
                        ))
                        .collect::<Vec<_>>()
                );
                report["realization_ns"] = json!(phase.elapsed().as_nanos().to_string());
            }
            Err(e) => {
                report["status"] = json!("incomplete");
                report["error"] = json!(format!("{e:?}"));
                std::fs::write(&args[1], serde_json::to_vec_pretty(&report)?)?;
                return Err(format!("{e:?}").into());
            }
        }
    }
    report["status"] = Value::String("complete".into());
    report["total_ns"] = json!(started.elapsed().as_nanos().to_string());
    std::fs::write(&args[1], serde_json::to_vec_pretty(&report)?)?;
    Ok(())
}
