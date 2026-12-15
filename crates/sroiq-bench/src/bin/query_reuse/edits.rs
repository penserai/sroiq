//! Explicit add/retract workloads; no ontology-specific behavior in the reasoner.
use super::*;
use sroiq_syntax::{Axiom, Concept};
use sroiq_tableau::precondition::AboxDelta;
use std::sync::Arc;

type Error = Box<dyn std::error::Error>;

fn answers(session: &ReasonerSession, threads: usize) -> Result<Value, Error> {
    let source = &session.compiled().source_ontology;
    let class = |c: ConceptName| source.interner().resolve_concept(c).unwrap().to_owned();
    let individual =
        |i: IndividualName| source.interner().resolve_individual(i).unwrap().to_owned();
    let hierarchy = session
        .classify_with_threads(threads)
        .map_err(|e| format!("{e:?}"))?;
    let realization = session
        .realize_with_threads(threads)
        .map_err(|e| format!("{e:?}"))?;
    Ok(json!({"classification": {
        "concepts":hierarchy.concepts.iter().map(|&c|class(c)).collect::<Vec<_>>(),
        "direct_subsumptions":hierarchy.direct_subsumptions.iter().map(|&(a,b)|(class(a),class(b))).collect::<Vec<_>>(),
        "equivalence_classes":hierarchy.equivalence_classes.iter().map(|cs|cs.iter().map(|&c|class(c)).collect::<Vec<_>>()).collect::<Vec<_>>(),
        "unsatisfiable":hierarchy.unsatisfiable.iter().map(|&c|class(c)).collect::<Vec<_>>()},
        "realization":realization.assertions.iter().map(|&(c,i)|(class(c),individual(i))).collect::<Vec<_>>() }))
}

// Keep the complete validated portfolio for every edit generation. A final
// retracted snapshot alone cannot audit an earlier asserted source.
fn snapshot(
    output: &Path,
    report: &Value,
    session: &ReasonerSession,
    cycle: u64,
    state: &str,
) -> Result<(), Error> {
    let directory = output.with_extension("states");
    std::fs::create_dir_all(&directory)?;
    let mut certificate = report.clone();
    certificate["status"] = json!("complete");
    certificate["certificate_state"] = json!({"cycle":cycle,"state":state});
    save(
        &directory.join(format!("{cycle}-{state}.json")),
        &certificate,
        session,
    )
}

pub(super) fn run(
    mut session: ReasonerSession,
    threads: usize,
    output: &Path,
    report: &mut Value,
    path: &Path,
    started: Instant,
) -> Result<(), Error> {
    let plan: Value = serde_json::from_slice(&std::fs::read(path)?)?;
    let cycles = plan["cycles"]
        .as_u64()
        .filter(|n| (1..=16).contains(n))
        .ok_or("cycles must be 1..16")?;
    let source = Arc::clone(&session.compiled().source_ontology);
    let mut adds = Vec::new();
    for pair in plan["assertions"]
        .as_array()
        .filter(|a| !a.is_empty() && a.len() <= 64)
        .ok_or("assertions must contain 1..64 class/individual pairs")?
    {
        if pair.as_array().is_none_or(|p| p.len() != 2) {
            return Err("each assertion must have exactly two IRIs".into());
        }
        let c = pair[0].as_str().ok_or("class IRI required")?;
        let i = pair[1].as_str().ok_or("individual IRI required")?;
        let c = (0..source.interner().concept_count())
            .map(|k| ConceptName::from_raw(k as u32))
            .find(|&n| source.interner().resolve_concept(n) == Some(c))
            .ok_or("unknown class")?;
        let i = (0..source.interner().individual_count())
            .map(|k| IndividualName::from_raw(k as u32))
            .find(|&n| source.interner().resolve_individual(n) == Some(i))
            .ok_or("unknown individual")?;
        let ax = Axiom::ClassAssertion(Concept::Named(c), i);
        if source.axioms_slice().contains(&ax) || adds.contains(&ax) {
            return Err("assertion already present or repeated".into());
        }
        adds.push(ax);
    }
    report["edit_plan"] = plan;
    report["edit_states"] = json!([]);
    report["edits"] = json!([]);
    let mut operation = || -> Result<(), Error> {
        let initial = answers(&session, threads)?;
        report["edits"]
            .as_array_mut()
            .unwrap()
            .push(json!({"cycle":0,"state":"base","answers":initial}));
        report["edit_states"]
            .as_array_mut()
            .unwrap()
            .push(json!({"state":"base","counters":stats(session.countermodel_stats()),"type_extensions":super::extension_stats(&session),"instance_orbits":super::orbit_stats(&session)}));
        snapshot(output, report, &session, 0, "base")?;
        save(output, report, &session)?;
        for cycle in 0..cycles {
            for (state, delta) in [
                (
                    "added",
                    AboxDelta {
                        adds: adds.clone(),
                        removes: vec![],
                    },
                ),
                (
                    "retracted",
                    AboxDelta {
                        adds: vec![],
                        removes: adds.clone(),
                    },
                ),
            ] {
                let phase = Instant::now();
                let before = Arc::clone(&session.compiled().source_ontology);
                session
                    .apply_abox_delta_with_threads(&delta, threads)
                    .map_err(|e| format!("{e:?}"))?;
                let current = answers(&session, threads)?;
                if state == "retracted" && current != initial {
                    return Err("retraction did not restore complete answers".into());
                }
                report["edits"]
                    .as_array_mut()
                    .unwrap()
                    .push(json!({"cycle":cycle+1,"state":state,"answers":current}));
                report["edit_states"].as_array_mut().unwrap().push(json!({"cycle":cycle+1,"state":state,"source_replaced":!Arc::ptr_eq(&before,&session.compiled().source_ontology),"ms":phase.elapsed().as_secs_f64()*1000.,"counters":stats(session.countermodel_stats()),"type_extensions":super::extension_stats(&session),"instance_orbits":super::orbit_stats(&session)}));
                snapshot(output, report, &session, cycle + 1, state)?;
                save(output, report, &session)?;
            }
        }
        Ok(())
    };
    if let Err(error) = operation() {
        report["status"] = json!("incomplete");
        report["error"] = json!(error.to_string());
        save(output, report, &session)?;
        return Err(error);
    }
    report["status"] = json!("complete");
    report["total_ms"] = json!(started.elapsed().as_secs_f64() * 1000.);
    save(output, report, &session)
}
