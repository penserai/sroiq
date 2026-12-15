//! Bounded named-consequence discovery with machine-readable support evidence.

use crate::acceptance::digest;
use serde_json::{Value, json};
use sroiq_syntax::Ontology;
use sroiq_tableau::Consistency;
use sroiq_tableau::closure_discovery::{
    DiscoveryOptions, NamedConsequence, SupportVerification, discover_closures,
};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::atomic::{AtomicU64, Ordering};

const HELP: &str = "discover-closures INPUT.ofn [--max-candidates N] [--max-results N]\n  [--json-output REPORT.json] [--check]\n\nPropose named subclass and named individual class consequences, then accept\nonly conclusions with original-source support that replays successfully.\nFull source IRIs, support axiom IDs, budgets, incomplete reasons, and input/worker\nSHA256 identities are included in the JSON report. Without --json-output, JSON\nis written to stdout. Imports must be resolved into one OFN document first.\n\nSupport replay uses the same reasoner, not an independent proof kernel.\nA complete report exhausts this proposal procedure; it makes no claim of full\nlogical closure or completeness for arbitrary OWL consequences.\n--check fails on any incomplete search, unverified result, or rejected base.\nWithout --check, budget-truncated exploration may succeed with complete=false.\nParsing, input identity, reasoning errors, and Unknown results always fail.\nThese are phase budgets, not a wall-clock deadline.\n";
const REPLAY_SCOPE: &str =
    "Support replay uses the same reasoner, not an independent proof kernel.";
const COMPLETENESS_SCOPE: &str = "Completeness means exhaustion of this named subclass/instance proposal procedure; there is no claim of full logical closure or completeness for arbitrary OWL consequences.";

struct Cli {
    input: PathBuf,
    json_output: Option<PathBuf>,
    options: DiscoveryOptions,
    check: bool,
}

fn parse_args(args: &[String]) -> Result<Option<Cli>, String> {
    if args == ["--help"] || args == ["-h"] {
        return Ok(None);
    }
    let mut input = None;
    let mut json_output = None;
    let mut options = DiscoveryOptions::default();
    let mut check = false;
    let mut seen = std::collections::BTreeSet::new();
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--check" => check = true,
            "--max-candidates" | "--max-results" | "--json-output" => {
                if !seen.insert(arg.as_str()) {
                    return Err(format!("duplicate option {arg}"));
                }
                let value = args
                    .next()
                    .ok_or_else(|| format!("missing value for {arg}"))?;
                if value.starts_with("--") {
                    return Err(format!("missing value for {arg}"));
                }
                if arg == "--json-output" {
                    json_output = Some(PathBuf::from(value));
                } else {
                    let count = value
                        .parse::<usize>()
                        .map_err(|_| format!("{arg} requires a nonnegative integer"))?;
                    if arg == "--max-candidates" {
                        options.max_candidates = count;
                    } else {
                        options.max_results = count;
                    }
                }
            }
            _ if arg.starts_with('-') => return Err(format!("unknown option {arg}")),
            _ if input.is_none() => input = Some(PathBuf::from(arg)),
            _ => return Err(format!("unexpected positional argument {arg}")),
        }
    }
    Ok(Some(Cli {
        input: input.ok_or_else(|| "missing OFN input path".to_owned())?,
        json_output,
        options,
        check,
    }))
}

// Hash the exact bytes that will be parsed, rather than reopening a mutable
// source path later and attributing another file version to this run.
pub(crate) struct InputSnapshot(pub(crate) PathBuf);
impl InputSnapshot {
    pub(crate) fn create(bytes: &[u8]) -> Result<Self, String> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        for _ in 0..64 {
            let path = std::env::temp_dir().join(format!(
                "sroiq-closure-input-{}-{}.ofn",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            match std::fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&path)
            {
                Ok(mut file) => {
                    let snapshot = Self(path);
                    file.write_all(bytes)
                        .map_err(|error| format!("cannot snapshot input: {error}"))?;
                    return Ok(snapshot);
                }
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(format!("cannot create input snapshot: {error}")),
            }
        }
        Err("cannot allocate a unique input snapshot".into())
    }
}
impl Drop for InputSnapshot {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

fn consequence_json(ontology: &Ontology, consequence: &NamedConsequence) -> Result<Value, String> {
    let interner = ontology.interner();
    match consequence {
        NamedConsequence::Subsumption { sub, sup } => Ok(json!({
            "kind": "subclass",
            "sub": interner.resolve_concept(*sub).ok_or("unresolved source subclass IRI")?,
            "sup": interner.resolve_concept(*sup).ok_or("unresolved source superclass IRI")?,
        })),
        NamedConsequence::Instance { individual, class } => {
            if !interner.is_named_individual(*individual) {
                return Err("refusing to export an anonymous individual".into());
            }
            Ok(json!({
                "kind": "instance",
                "individual": interner.resolve_individual(*individual).ok_or("unresolved source individual IRI")?,
                "class": interner.resolve_concept(*class).ok_or("unresolved source class IRI")?,
            }))
        }
    }
}

fn base_report(cli: &Cli) -> Value {
    json!({
        "schema_version": 1,
        "status": "input-error",
        "passes": false,
        "complete": false,
        "base_consistency": null,
        "scope": "named-subclass-and-instance-consequences",
        "support_verification": REPLAY_SCOPE,
        "completeness_scope": COMPLETENESS_SCOPE,
        "no_claim_of_full_logical_closure": true,
        "counter_semantics": "Diagnostic counts can overlap: replay Unknown/missing proof also increments replay_failures. candidates_considered includes the first skipped proposal for each unsatisfiable or unknown antecedent.",
        "support_id_semantics": "Zero-based logical axiom IDs in the parsed source ontology; appended query assumptions are excluded. Supports need not be minimal.",
        "budgets": {
            "max_candidates": cli.options.max_candidates,
            "max_results": cli.options.max_results,
        },
        "provenance": { "input_path": cli.input },
        "counts": { "accepted": 0 },
        "incomplete_reasons": [],
        "closures": [],
    })
}

fn run(cli: &Cli, output: &mut Value) -> Result<(), String> {
    let input = std::fs::read(&cli.input)
        .map_err(|error| format!("cannot read {}: {error}", cli.input.display()))?;
    let snapshot = InputSnapshot::create(&input)?;
    output["provenance"]["input_sha256"] = digest(&snapshot.0)?.into();
    let worker =
        std::env::current_exe().map_err(|error| format!("cannot locate executable: {error}"))?;
    output["provenance"]["worker_sha256"] = digest(&worker)?.into();
    output["provenance"]["worker_path"] = json!(worker);
    let text =
        std::str::from_utf8(&input).map_err(|error| format!("input is not UTF-8: {error}"))?;
    let ontology = sroiq_io::ofn::parse(text).map_err(|errors| {
        errors
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("\n")
    })?;
    if !ontology.imports().is_empty() {
        return Err(format!(
            "unresolved imports: {}",
            ontology.imports().join(", ")
        ));
    }
    output["provenance"]["source_axiom_count"] = json!(ontology.len());
    output["status"] = "reasoning-error".into();
    let report = discover_closures(
        &ontology,
        DiscoveryOptions {
            max_candidates: cli.options.max_candidates,
            max_results: cli.options.max_results,
        },
    )
    .map_err(|error| format!("discovery failed: {error:?}"))?;
    let base = match report.base_consistency {
        Consistency::Consistent => "consistent",
        Consistency::Inconsistent => "inconsistent",
        Consistency::Unknown => "unknown",
    };
    output["base_consistency"] = base.into();
    let mut accepted = Vec::new();
    let mut verification_failures = Vec::new();
    for closure in &report.closures {
        match closure.verify_against(&ontology) {
            Ok(SupportVerification::Verified) => {
                let consequence = consequence_json(&ontology, &closure.consequence)?;
                if closure
                    .support
                    .iter()
                    .any(|id| id.as_u32() as usize >= ontology.len())
                {
                    verification_failures
                        .push("support contains an ID outside the source ontology".to_owned());
                    continue;
                }
                accepted.push(json!({
                    "consequence": consequence,
                    "support_axiom_ids": closure.support.iter().map(|id| id.as_u32()).collect::<Vec<_>>(),
                    "support_replay": "verified",
                }));
            }
            Ok(other) => verification_failures.push(format!("{other:?}")),
            Err(error) => verification_failures.push(format!("{error:?}")),
        }
    }
    let mut incomplete = Vec::new();
    if report.base_consistency != Consistency::Consistent {
        incomplete.push(format!("base-{base}"));
    }
    for (count, reason) in [
        (report.unknown_candidates, "unknown-candidates"),
        (report.missing_proofs, "missing-proofs"),
        (report.replay_failures, "support-replay-failures"),
        (report.unknown_antecedents, "unknown-antecedents"),
        (verification_failures.len(), "export-verification-failures"),
    ] {
        if count != 0 {
            incomplete.push(reason.into());
        }
    }
    let unresolved = !incomplete.is_empty();
    if report.candidate_limit_reached {
        incomplete.push("candidate-limit".into());
    }
    if report.result_limit_reached {
        incomplete.push("result-limit".into());
    }
    let complete = report.complete() && verification_failures.is_empty();
    if !complete && incomplete.is_empty() {
        incomplete.push("incomplete-proposal-procedure".into());
    }
    let passes = complete && report.base_consistency == Consistency::Consistent;
    output["counts"] = json!({
        "candidates_considered": report.candidates_considered,
        "accepted": accepted.len(),
        "non_entailments": report.non_entailments,
        "countermodel_non_entailments": report.countermodel_non_entailments,
        "source_refutations": report.source_refutations,
        "unknown_candidates": report.unknown_candidates,
        "missing_proofs": report.missing_proofs,
        "replay_failures": report.replay_failures,
        "unsatisfiable_antecedents": report.unsatisfiable_antecedents,
        "unknown_antecedents": report.unknown_antecedents,
        "export_verification_failures": verification_failures.len(),
    });
    output["candidate_limit_reached"] = report.candidate_limit_reached.into();
    output["result_limit_reached"] = report.result_limit_reached.into();
    output["verification_failures"] = json!(verification_failures);
    output["incomplete_reasons"] = json!(incomplete);
    output["complete"] = complete.into();
    output["passes"] = passes.into();
    output["closures"] = json!(accepted);
    output["status"] = if report.base_consistency != Consistency::Consistent {
        "base-rejected"
    } else if passes {
        "complete"
    } else {
        "incomplete"
    }
    .into();
    output["fatal_unresolved"] = unresolved.into();
    Ok(())
}

fn write_report(path: Option<&Path>, report: &Value) -> Result<(), String> {
    let mut serialized = serde_json::to_vec_pretty(report).map_err(|error| error.to_string())?;
    serialized.push(b'\n');
    if let Some(path) = path {
        std::fs::write(path, serialized)
            .map_err(|error| format!("cannot write {}: {error}", path.display()))
    } else {
        std::io::stdout()
            .lock()
            .write_all(&serialized)
            .map_err(|error| format!("cannot write JSON: {error}"))
    }
}

pub(crate) fn input_output_alias(input: &Path, output: &Path) -> bool {
    if input == output
        || matches!(
            (std::fs::canonicalize(input), std::fs::canonicalize(output)),
            (Ok(input), Ok(output)) if input == output
        )
    {
        return true;
    }
    // Canonical paths resolve symlinks, but distinct hardlink paths still
    // refer to the same file. Compare device and inode where the platform
    // exposes stable file identity, before any report write can truncate it.
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if let (Ok(input), Ok(output)) = (std::fs::metadata(input), std::fs::metadata(output)) {
            return input.dev() == output.dev() && input.ino() == output.ino();
        }
    }
    false
}

/// CLI entry point; every failure remains visible in the JSON report and exit
/// status. Budget-only truncation is permitted solely without `--check`.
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
    // Refuse to overwrite the ontology with its report, including symlink and
    // Unix hardlink aliases. Source identity must remain reproducible.
    if let Some(path) = &cli.json_output
        && input_output_alias(&cli.input, path)
    {
        eprintln!("JSON output must differ from the input ontology");
        return ExitCode::from(2);
    }
    let mut report = base_report(&cli);
    let failed = match run(&cli, &mut report) {
        Ok(()) => report["fatal_unresolved"] == true || (cli.check && report["passes"] != true),
        Err(error) => {
            eprintln!("{error}");
            report["error"] = error.into();
            report["passes"] = false.into();
            report["complete"] = false.into();
            true
        }
    };
    if let Err(error) = write_report(cli.json_output.as_deref(), &report) {
        eprintln!("{error}");
        return ExitCode::from(2);
    }
    if cli.json_output.is_some() {
        println!(
            "{}: accepted {}, complete={}",
            report["status"].as_str().unwrap_or("error"),
            report["counts"]["accepted"],
            report["complete"]
        );
    }
    if failed {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}
