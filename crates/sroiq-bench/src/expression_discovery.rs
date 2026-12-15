//! Bounded expression discovery with independently frozen query workloads and
//! optional support-indexed retention onto an edited target ontology.

use crate::acceptance::digest;
use crate::discovery::{InputSnapshot, input_output_alias};
use crate::expression_format::{concept_json, consequence_json, definition_ofn, workload_queries};
use serde_json::{Value, json};
use sroiq_syntax::Ontology;
use sroiq_tableau::Consistency;
use sroiq_tableau::expression_discovery::{
    ExpressionBudget, ExpressionDiscoveryOptions, ExpressionOrigin, discover_expressions,
};
use sroiq_tableau::expression_naming::{NamingOptions, name_expressions_with_reserved_iris};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

const HELP: &str = "discover-expressions INPUT.ofn [--workload QUERIES.ofn] [--retain-onto TARGET.ofn]\n  [--json-output REPORT.json] [--definitions-output DEFINITIONS.ofn] [--check]\n  [--max-contexts N] [--max-features-per-context N] [--max-expressions N]\n  [--max-candidates N] [--max-reasoner-calls N] [--max-results N]\n  [--max-retained-proof-nodes N] [--max-expression-cost N] [--max-modal-depth N]\n  [--max-definitions N] [--max-output-bytes N]\n\nDiscover source-signature object expressions and replay original-source supports.\nAn optional, separately hashed workload contains SubClassOf/ClassAssertion queries;\nits axioms are never source premises. Fresh names are conservative abbreviations.\nAn optional --retain-onto TARGET.ofn builds the support index on INPUT.ofn and\nrebinds surviving certificates and conservative definitions onto TARGET.ofn.\nSupport replay uses the same reasoner, not an independent proof kernel. Completion\nonly exhausts the configured proposal procedure. Limits are counts, not deadlines.\n--check rejects incompleteness; Unknown or failed evidence always fails.\nOutput bytes (JSON plus definitions) default to 4194304, minimum 1024.\n";

struct Cli {
    input: PathBuf,
    workload: Option<PathBuf>,
    retain_onto: Option<PathBuf>,
    json_output: Option<PathBuf>,
    definitions_output: Option<PathBuf>,
    options: ExpressionDiscoveryOptions,
    max_definitions: usize,
    max_output_bytes: usize,
    check: bool,
}

fn parse_args(args: &[String]) -> Result<Option<Cli>, String> {
    if args == ["--help"] || args == ["-h"] {
        return Ok(None);
    }
    let mut cli = Cli {
        input: PathBuf::new(),
        workload: None,
        retain_onto: None,
        json_output: None,
        definitions_output: None,
        options: ExpressionDiscoveryOptions::default(),
        max_definitions: 8,
        max_output_bytes: 4 * 1024 * 1024,
        check: false,
    };
    let mut input = None;
    let mut seen = std::collections::BTreeSet::new();
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        if arg == "--check" {
            cli.check = true;
            continue;
        }
        if !arg.starts_with('-') {
            if input.replace(PathBuf::from(arg)).is_some() {
                return Err("multiple input paths".into());
            }
            continue;
        }
        if !seen.insert(arg.as_str()) {
            return Err(format!("duplicate option {arg}"));
        }
        if !matches!(
            arg.as_str(),
            "--workload"
                | "--retain-onto"
                | "--json-output"
                | "--definitions-output"
                | "--max-contexts"
                | "--max-features-per-context"
                | "--max-expressions"
                | "--max-candidates"
                | "--max-reasoner-calls"
                | "--max-results"
                | "--max-retained-proof-nodes"
                | "--max-expression-cost"
                | "--max-modal-depth"
                | "--max-definitions"
                | "--max-output-bytes"
        ) {
            return Err(format!("unknown option {arg}"));
        }
        let value = args
            .next()
            .filter(|value| !value.starts_with("--"))
            .ok_or_else(|| format!("missing value for {arg}"))?;
        match arg.as_str() {
            "--workload" => cli.workload = Some(PathBuf::from(value)),
            "--retain-onto" => cli.retain_onto = Some(PathBuf::from(value)),
            "--json-output" => cli.json_output = Some(PathBuf::from(value)),
            "--definitions-output" => cli.definitions_output = Some(PathBuf::from(value)),
            _ => {
                let count = value
                    .parse::<usize>()
                    .map_err(|_| format!("{arg} requires a nonnegative integer"))?;
                match arg.as_str() {
                    "--max-contexts" => cli.options.max_contexts = count,
                    "--max-features-per-context" => cli.options.max_features_per_context = count,
                    "--max-expressions" => cli.options.max_expressions = count,
                    "--max-candidates" => cli.options.max_candidates = count,
                    "--max-reasoner-calls" => cli.options.max_reasoner_calls = count,
                    "--max-results" => cli.options.max_results = count,
                    "--max-retained-proof-nodes" => cli.options.max_retained_proof_nodes = count,
                    "--max-expression-cost" => cli.options.max_expression_cost = count,
                    "--max-modal-depth" => cli.options.max_modal_depth = count,
                    "--max-definitions" => cli.max_definitions = count,
                    "--max-output-bytes" => cli.max_output_bytes = count,
                    _ => unreachable!(),
                }
            }
        }
    }
    cli.input = input.ok_or("missing OFN input path")?;
    if cli.definitions_output.is_some() && cli.workload.is_none() {
        return Err("definition export requires a separate --workload".into());
    }
    if cli.max_output_bytes < 1024 {
        return Err("--max-output-bytes must be at least 1024".into());
    }
    Ok(Some(cli))
}

fn parse_snapshot(path: &Path) -> Result<(Ontology, String, Vec<String>), String> {
    let bytes =
        std::fs::read(path).map_err(|error| format!("cannot read {}: {error}", path.display()))?;
    let snapshot = InputSnapshot::create(&bytes)?;
    let hash = digest(&snapshot.0)?;
    let text =
        std::str::from_utf8(&bytes).map_err(|error| format!("input is not UTF-8: {error}"))?;
    let (ontology, declarations) =
        sroiq_io::ofn::parse_with_declarations(text).map_err(|errors| {
            errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("\n")
        })?;
    if !ontology.imports().is_empty() {
        return Err("unresolved imports are not allowed".into());
    }
    Ok((ontology, hash, declarations))
}

fn run(cli: &Cli, output: &mut Value) -> Result<String, String> {
    let (source, source_hash, mut reserved_iris) = parse_snapshot(&cli.input)?;
    output["provenance"]["input_sha256"] = source_hash.into();
    output["provenance"]["source_axiom_count"] = json!(source.len());
    let worker = std::env::current_exe().map_err(|error| error.to_string())?;
    output["provenance"]["worker_sha256"] = digest(&worker)?.into();
    output["provenance"]["worker_path"] = json!(worker);
    // Freeze and resolve the independent workload before generating candidates.
    let raw_workload = if let Some(path) = &cli.workload {
        let (workload, hash, declarations) = parse_snapshot(path)?;
        reserved_iris.extend(declarations);
        output["provenance"]["workload_sha256"] = hash.into();
        Some(workload)
    } else {
        None
    };
    let workload = if let Some(workload) = &raw_workload {
        Some(workload_queries(&source, workload)?)
    } else {
        None
    };
    let target_snapshot = if let Some(path) = &cli.retain_onto {
        let (target, hash, declarations) = parse_snapshot(path)?;
        output["provenance"]["retain_target_path"] = json!(path);
        output["provenance"]["retain_target_sha256"] = hash.into();
        output["provenance"]["retain_target_axiom_count"] = json!(target.len());
        Some((target, declarations))
    } else {
        None
    };
    output["status"] = "reasoning-error".into();
    let mut report = discover_expressions(&source, cli.options)
        .map_err(|error| format!("discovery failed: {error:?}"))?;
    if !report.matches_source(&source) {
        return Err("discovery snapshot mismatch".into());
    }
    let naming_options = NamingOptions {
        max_definitions: cli.max_definitions,
        ..NamingOptions::default()
    };
    let naming = if let Some(workload) = &workload {
        Some(
            name_expressions_with_reserved_iris(
                &source,
                &mut report,
                workload,
                naming_options,
                reserved_iris.iter().map(String::as_str),
            )
            .map_err(|error| format!("conservative naming failed: {error:?}"))?,
        )
    } else {
        None
    };
    let base = match report.base_consistency {
        Consistency::Consistent => "consistent",
        Consistency::Inconsistent => "inconsistent",
        Consistency::Unknown => "unknown",
    };
    let mut incomplete = Vec::new();
    if !report.base_checked {
        incomplete.push("base-not-checked");
    }
    if report.base_checked && report.base_consistency != Consistency::Consistent {
        incomplete.push("base-rejected");
    }
    for (present, reason) in [
        (report.unknown_candidates > 0, "unknown-candidates"),
        (report.unknown_antecedents > 0, "unknown-antecedents"),
        (report.missing_proofs > 0, "missing-proofs"),
        (report.replay_failures > 0, "support-replay-failures"),
    ] {
        if present {
            incomplete.push(reason);
        }
    }
    let mut unresolved = (report.base_checked
        && report.base_consistency != Consistency::Consistent)
        || report.unknown_candidates > 0
        || report.unknown_antecedents > 0
        || report.missing_proofs > 0
        || report.replay_failures > 0
        || naming
            .as_ref()
            .is_some_and(|naming| naming.unknown_checks > 0);
    for (present, reason) in [
        (report.context_limit_reached, "context-limit"),
        (report.feature_limit_reached, "feature-limit"),
        (report.expression_limit_reached, "expression-limit"),
        (report.candidate_limit_reached, "candidate-limit"),
        (report.result_limit_reached, "result-limit"),
        (
            report.budget.reasoner_call_limit_reached,
            "reasoner-call-limit",
        ),
        (report.budget.proof_node_limit_reached, "proof-node-limit"),
    ] {
        if present {
            incomplete.push(reason);
        }
    }
    let closures = report
        .closures
        .iter()
        .map(|closure| {
            if closure.support.iter().any(|id| source.axiom(*id).is_none()) {
                return Err("support contains a non-source axiom".to_owned());
            }
            Ok(json!({
                "consequence":consequence_json(&source, &closure.consequence)?,
                "support_axiom_ids":closure.support.iter().map(|id| id.as_u32()).collect::<Vec<_>>(),
                "support_replay":"verified"
            }))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let expressions = report
        .expressions
        .iter()
        .map(|candidate| {
            Ok(json!({
                "expression":concept_json(&source, &candidate.expression)?,
                "cost":candidate.cost,
                "modal_depth":candidate.modal_depth,
                "origins":candidate.origins.iter().map(|origin| match origin {
                    ExpressionOrigin::Source => json!({"kind":"source"}),
                    ExpressionOrigin::RoleRewrite => json!({"kind":"role-rewrite"}),
                    ExpressionOrigin::ClassContext(name) => json!({"kind":"class-context", "class":source.interner().resolve_concept(*name)}),
                    ExpressionOrigin::IndividualContext(name) => json!({"kind":"individual-context", "individual":source.interner().resolve_individual(*name)}),
                }).collect::<Vec<_>>()
            }))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let mut definitions = String::new();
    if let Some(naming) = &naming {
        if naming.unknown_checks > 0 {
            incomplete.push("unknown-naming-checks");
        }
        if naming.definition_limit_reached {
            incomplete.push("definition-limit");
        }
        if naming.workload_limit_reached {
            incomplete.push("workload-limit");
        }
        output["definitions"] = json!(
            naming
                .definitions
                .iter()
                .map(|definition| Ok(json!({
                    "name_iri":definition.name_iri,
                    "expression":concept_json(&source, &definition.expression)?,
                    "cost":definition.cost,
                    "occurrences":definition.occurrences,
                    "contexts":definition.contexts,
                    "certified_contexts":definition.certified_contexts,
                    "ast_storage_gain":definition.gain,
                    "axiom_ofn":definition_ofn(&source, &definition.name_iri, &definition.expression)?
                })))
                .collect::<Result<Vec<_>, String>>()?
        );
        output["naming"] = json!({
            "complete":naming.complete(),
            "candidates_considered":naming.candidates_considered,
            "workload_contexts":naming.workload_contexts,
            "duplicate_workload_contexts":naming.duplicate_workload_contexts,
            "unknown_checks":naming.unknown_checks,
            "rejected_unsatisfiable":naming.rejected_unsatisfiable,
            "rejected_universal":naming.rejected_universal,
            "rejected_equivalent":naming.rejected_equivalent,
            "rejected_insufficient_contexts":naming.rejected_insufficient_contexts,
            "rejected_no_gain":naming.rejected_no_gain,
            "utility_scope":"Greedy nonoverlapping AST storage savings in the separately frozen workload; not a measured query speedup.",
            "semantics":"Each fresh name abbreviates an old-signature expression; definitions are separate and never proof premises."
        });
        if cli.definitions_output.is_some() && target_snapshot.is_none() {
            definitions.push_str("Ontology(\n");
            for definition in &naming.definitions {
                definitions.push_str(&definition_ofn(
                    &source,
                    &definition.name_iri,
                    &definition.expression,
                )?);
                definitions.push('\n');
            }
            definitions.push_str(")\n");
        }
    }

    let mut retention_complete = true;
    if let Some((target, mut target_decls)) = target_snapshot {
        target_decls.extend(reserved_iris.iter().cloned());
        let target_workload = if let Some(raw_wl) = &raw_workload {
            Some(workload_queries(&target, raw_wl)?)
        } else {
            None
        };
        let index = report
            .support_index()
            .map_err(|error| format!("support index failed: {error:?}"))?;
        let mut retain_budget = ExpressionBudget::new(
            cli.options.max_reasoner_calls,
            cli.options.max_retained_proof_nodes,
        );
        let initial_defs = naming
            .as_ref()
            .map_or(&[][..], |n| n.definitions.as_slice());
        let retained = index
            .retain_with_definitions(
                initial_defs,
                &target,
                target_workload.as_deref(),
                target_decls.iter().map(String::as_str),
                naming_options,
                &mut retain_budget,
                None,
            )
            .map_err(|error| format!("support-indexed retention failed: {error:?}"))?;
        retention_complete = retained.complete();
        if !retention_complete {
            incomplete.push("retention-incomplete");
        }
        if retained.base_checked && retained.base_consistency != Consistency::Consistent {
            unresolved = true;
        }
        if retained.unknown_antecedents > 0
            || retained.unknown_replays > 0
            || retained.unknown_definition_checks > 0
            || retained.invalidated_replay_failed > 0
        {
            unresolved = true;
        }
        let retained_closures = retained
            .retained_closures
            .iter()
            .map(|c| {
                Ok(json!({
                    "consequence":consequence_json(&target, &c.consequence)?,
                    "support_axiom_ids":c.support.iter().map(|id| id.as_u32()).collect::<Vec<_>>(),
                    "support_replay":"verified"
                }))
            })
            .collect::<Result<Vec<_>, String>>()?;
        let retained_defs = retained
            .retained_definitions
            .iter()
            .map(|d| {
                Ok(json!({
                    "name_iri":d.name_iri,
                    "expression":concept_json(&target, &d.expression)?,
                    "cost":d.cost,
                    "occurrences":d.occurrences,
                    "contexts":d.contexts,
                    "certified_contexts":d.certified_contexts,
                    "ast_storage_gain":d.gain,
                    "axiom_ofn":definition_ofn(&target, &d.name_iri, &d.expression)?
                }))
            })
            .collect::<Result<Vec<_>, String>>()?;
        if cli.definitions_output.is_some() {
            definitions.push_str("Ontology(\n");
            for definition in &retained.retained_definitions {
                definitions.push_str(&definition_ofn(
                    &target,
                    &definition.name_iri,
                    &definition.expression,
                )?);
                definitions.push('\n');
            }
            definitions.push_str(")\n");
        }
        let target_base = match retained.base_consistency {
            Consistency::Consistent => "consistent",
            Consistency::Inconsistent => "inconsistent",
            Consistency::Unknown => "unknown",
        };
        output["retention"] = json!({
            "complete":retained.complete(),
            "base_checked":retained.base_checked,
            "base_consistency":if retained.base_checked { Value::from(target_base) } else { Value::Null },
            "considered_closures":retained.considered_closures,
            "retained_closures_count":retained.retained_closures.len(),
            "invalidated_base":retained.invalidated_base,
            "invalidated_missing_support":retained.invalidated_missing_support,
            "invalidated_signature":retained.invalidated_signature,
            "invalidated_now_asserted":retained.invalidated_now_asserted,
            "invalidated_unsatisfiable_antecedent":retained.invalidated_unsatisfiable_antecedent,
            "invalidated_replay_failed":retained.invalidated_replay_failed,
            "considered_definitions":retained.considered_definitions,
            "retained_definitions_count":retained.retained_definitions.len(),
            "invalidated_definitions_base":retained.invalidated_definitions_base,
            "invalidated_definitions_collision":retained.invalidated_definitions_collision,
            "invalidated_definitions_signature":retained.invalidated_definitions_signature,
            "invalidated_definitions_insufficient_contexts":retained.invalidated_definitions_insufficient_contexts,
            "invalidated_definitions_no_gain":retained.invalidated_definitions_no_gain,
            "invalidated_definitions_unsatisfiable":retained.invalidated_definitions_unsatisfiable,
            "invalidated_definitions_universal":retained.invalidated_definitions_universal,
            "invalidated_definitions_equivalent":retained.invalidated_definitions_equivalent,
            "reasoner_calls":retain_budget.reasoner_calls,
            "retained_proof_nodes":retain_budget.retained_proof_nodes,
            "retained_closures":retained_closures,
            "retained_definitions":retained_defs
        });
    }

    let complete = report.complete()
        && naming.as_ref().is_none_or(|naming| naming.complete())
        && retention_complete;
    output["status"] = if !report.base_checked {
        "incomplete"
    } else if report.base_consistency != Consistency::Consistent {
        "base-rejected"
    } else if complete {
        "complete"
    } else {
        "incomplete"
    }
    .into();
    output["base_checked"] = report.base_checked.into();
    output["base_consistency"] = if report.base_checked {
        base.into()
    } else {
        Value::Null
    };
    output["complete"] = complete.into();
    output["passes"] = complete.into();
    output["fatal_unresolved"] = unresolved.into();
    output["incomplete_reasons"] = json!(incomplete);
    output["expressions"] = json!(expressions);
    output["closures"] = json!(closures);
    output["counts"] = json!({
        "accepted":report.closures.len(),
        "expressions":report.expressions.len(),
        "contexts_considered":report.contexts_considered,
        "candidates_considered":report.candidates_considered,
        "non_entailments":report.non_entailments,
        "unknown_candidates":report.unknown_candidates,
        "missing_proofs":report.missing_proofs,
        "replay_failures":report.replay_failures,
        "unsatisfiable_antecedents":report.unsatisfiable_antecedents,
        "unknown_antecedents":report.unknown_antecedents,
        "trivial_consequences":report.trivial_consequences,
        "reasoner_calls":report.budget.reasoner_calls,
        "retained_proof_nodes":report.budget.retained_proof_nodes
    });
    output["workload_query_count"] = json!(workload.as_ref().map_or(0, Vec::len));
    Ok(definitions)
}

struct BoundedOutput {
    bytes: Vec<u8>,
    limit: usize,
}
impl Write for BoundedOutput {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        if bytes.len() > self.limit.saturating_sub(self.bytes.len()) {
            return Err(std::io::Error::other(
                "serialized-output byte budget exceeded",
            ));
        }
        self.bytes.extend_from_slice(bytes);
        Ok(bytes.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

fn prospective_path(path: &Path) -> Option<PathBuf> {
    let parent = path
        .parent()
        .filter(|path| !path.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    Some(std::fs::canonicalize(parent).ok()?.join(path.file_name()?))
}

fn aliases(a: &Path, b: &Path) -> bool {
    input_output_alias(a, b)
        || matches!((prospective_path(a), prospective_path(b)), (Some(a), Some(b)) if a == b)
}

pub fn main_entry(args: Vec<String>) -> ExitCode {
    let cli = match parse_args(&args) {
        Ok(Some(cli)) => cli,
        Ok(None) => {
            print!("{HELP}");
            return ExitCode::SUCCESS;
        }
        Err(error) => {
            eprintln!("{error}\n\n{HELP}");
            return ExitCode::from(2);
        }
    };
    let inputs = std::iter::once(&cli.input)
        .chain(cli.workload.iter())
        .chain(cli.retain_onto.iter())
        .collect::<Vec<_>>();
    let outputs = cli
        .json_output
        .iter()
        .chain(cli.definitions_output.iter())
        .collect::<Vec<_>>();
    if inputs
        .iter()
        .any(|input| outputs.iter().any(|output| aliases(input, output)))
        || (outputs.len() == 2 && aliases(outputs[0], outputs[1]))
    {
        eprintln!("output paths must differ from all inputs and from each other");
        return ExitCode::from(2);
    }
    let mut output = json!({
        "schema_version":1,
        "status":"input-error",
        "passes":false,
        "complete":false,
        "scope":"bounded-object-expression-consequences",
        "no_claim_of_full_logical_closure":true,
        "support_verification":"Source-support semantic replay by the same reasoner, not an independent proof kernel.",
        "completeness_scope":"Exhaustion of the configured bounded harvesting and certification procedure only.",
        "support_id_semantics":"Zero-based logical source axiom IDs; appended query assumptions excluded; supports need not be minimal.",
        "provenance":{"input_path":cli.input, "workload_path":cli.workload},
        "budgets":{
            "max_contexts":cli.options.max_contexts,
            "max_features_per_context":cli.options.max_features_per_context,
            "max_expressions":cli.options.max_expressions,
            "max_candidates":cli.options.max_candidates,
            "max_reasoner_calls":cli.options.max_reasoner_calls,
            "max_results":cli.options.max_results,
            "max_retained_proof_nodes":cli.options.max_retained_proof_nodes,
            "max_expression_cost":cli.options.max_expression_cost,
            "max_modal_depth":cli.options.max_modal_depth,
            "max_definitions":cli.max_definitions,
            "max_output_bytes":cli.max_output_bytes
        },
        "counts":{"accepted":0},
        "closures":[],
        "expressions":[],
        "definitions":[],
        "incomplete_reasons":[]
    });
    let (mut failed, mut definitions) = match run(&cli, &mut output) {
        Ok(definitions) => (
            output["fatal_unresolved"] == true || (cli.check && output["passes"] != true),
            definitions,
        ),
        Err(error) => {
            eprintln!("{error}");
            output["error"] = error.into();
            output["passes"] = false.into();
            output["complete"] = false.into();
            (true, String::new())
        }
    };
    let mut serialized = BoundedOutput {
        bytes: Vec::new(),
        limit: cli.max_output_bytes.saturating_sub(definitions.len()),
    };
    if definitions.len() > cli.max_output_bytes
        || serde_json::to_writer_pretty(&mut serialized, &output).is_err()
        || serialized.write_all(b"\n").is_err()
    {
        failed = true;
        definitions.clear();
        let diagnostic = json!({
            "schema_version":1,
            "status":"output-limit",
            "passes":false,
            "complete":false,
            "error":"serialized JSON plus definitions exceed --max-output-bytes; no conclusions exported",
            "incomplete_reasons":["output-byte-limit"],
            "counts":{"accepted":0},
            "closures":[],
            "definitions":[]
        });
        serialized.bytes = serde_json::to_vec_pretty(&diagnostic).expect("serializable diagnostic");
        serialized.bytes.push(b'\n');
    }
    let result = if let Some(path) = &cli.json_output {
        std::fs::write(path, &serialized.bytes)
    } else {
        std::io::stdout().lock().write_all(&serialized.bytes)
    };
    if let Err(error) = result {
        eprintln!("cannot write JSON: {error}");
        return ExitCode::from(2);
    }
    if !definitions.is_empty()
        && let Some(path) = &cli.definitions_output
        && let Err(error) = std::fs::write(path, definitions)
    {
        eprintln!("cannot write definitions: {error}");
        return ExitCode::from(2);
    }
    if failed {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}
