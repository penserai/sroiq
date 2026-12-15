//! Fresh-process comparison of the reversible journal and snapshot reference.

use crate::acceptance::digest;
use crate::measure::{measure_to_files, median};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::{Command, ExitCode};
use std::time::Duration;

const HELP: &str = "agenda-policy-panel [--worker PATH] [--repeats N] [--timeout SECONDS] [--expectations MANIFEST.json] [--summary-only] INPUT.ofn...\n\
Runs every policy/input/sample in a fresh process, reverses policy order on odd\n\
samples, verifies source and worker SHA-256 before every run, and emits one JSON\n\
record containing wall time, wait4 peak RSS, semantic/search parity, and agenda\n\
telemetry. Unknown, timeout, mutation, malformed output, or parity failure rejects\n\
the panel.";

#[derive(Debug)]
struct Cli {
    worker: PathBuf,
    repeats: usize,
    timeout: Duration,
    include_samples: bool,
    expectations: Option<PathBuf>,
    inputs: Vec<PathBuf>,
}

#[derive(Debug)]
struct Sample {
    input: PathBuf,
    policy: &'static str,
    repeat: usize,
    order: usize,
    wall: Duration,
    peak_rss_bytes: u64,
    output: Value,
}

struct TempDir(PathBuf);

impl TempDir {
    fn create() -> Result<Self, String> {
        let path = std::env::temp_dir().join(format!(
            "sroiq-agenda-panel-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_err(|error| error.to_string())?
                .as_nanos()
        ));
        std::fs::create_dir(&path)
            .map_err(|error| format!("create {}: {error}", path.display()))?;
        Ok(Self(path))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn default_worker() -> Result<PathBuf, String> {
    let mut path = std::env::current_exe().map_err(|error| error.to_string())?;
    path.set_file_name(if cfg!(windows) {
        "tableau-probe.exe"
    } else {
        "tableau-probe"
    });
    Ok(path)
}

fn parse_cli(args: &[String]) -> Result<Option<Cli>, String> {
    if args.iter().any(|arg| arg == "-h" || arg == "--help") {
        return Ok(None);
    }
    let mut worker = None;
    let mut repeats = 3_usize;
    let mut timeout = Duration::from_secs(30);
    let mut include_samples = true;
    let mut expectations = None;
    let mut inputs = Vec::new();
    let mut index = 1;
    while index < args.len() {
        match args[index].as_str() {
            "--summary-only" => {
                include_samples = false;
                index += 1;
            }
            "--worker" | "--repeats" | "--timeout" | "--expectations" => {
                let flag = args[index].as_str();
                let value = args
                    .get(index + 1)
                    .ok_or_else(|| format!("missing value for {flag}"))?;
                match flag {
                    "--worker" => worker = Some(PathBuf::from(value)),
                    "--expectations" => expectations = Some(PathBuf::from(value)),
                    "--repeats" => {
                        repeats = value
                            .parse()
                            .map_err(|_| "repeats must be a positive integer")?;
                        if repeats < 3 {
                            return Err("repeats must be at least 3".into());
                        }
                    }
                    "--timeout" => {
                        let seconds: u64 = value
                            .parse()
                            .map_err(|_| "timeout must be a positive integer")?;
                        if seconds == 0 {
                            return Err("timeout must be positive".into());
                        }
                        timeout = Duration::from_secs(seconds);
                    }
                    _ => unreachable!(),
                }
                index += 2;
            }
            value if value.starts_with('-') => return Err(format!("unknown option {value}")),
            value => {
                inputs.push(PathBuf::from(value));
                index += 1;
            }
        }
    }
    if inputs.is_empty() {
        return Err("at least one input is required".into());
    }
    let worker = worker.map_or_else(default_worker, Ok)?;
    Ok(Some(Cli {
        worker,
        repeats,
        timeout,
        include_samples,
        expectations,
        inputs,
    }))
}

fn identity(output: &Value) -> Value {
    json!({
        "status": output["status"],
        "support_axioms": output["support_axioms"],
        "saturation_iterations": output["saturation_iterations"],
        "branch_points": output["branch_points"],
        "alternatives_tried": output["alternatives_tried"],
        "cdbj_retries": output["cdbj_retries"],
        "cdbj_skips": output["cdbj_skips"],
        "branch_exhaustions": output["branch_exhaustions"],
        "max_branch_depth": output["max_branch_depth"],
        "resource_halts": output["resource_halts"],
        "number_completion_attempts": output["number_completion_attempts"],
        "number_choice_publication_attempts": output["number_choice_publication_attempts"],
        "number_merge_publication_attempts": output["number_merge_publication_attempts"],
        "number_clash_publication_attempts": output["number_clash_publication_attempts"],
        "reactive_atmost_publication_attempts": output["reactive_atmost_publication_attempts"],
        "max_ni_nominal_count": output["max_ni_nominal_count"],
        "data_witness_extensions": output["data_witness_extensions"],
        "data_witness_extension_attempts": output["data_witness_extension_attempts"],
        "data_witness_extension_alternative_rollbacks": output["data_witness_extension_alternative_rollbacks"],
        "data_witness_rejection_publications": output["data_witness_rejection_publications"],
        "allocated_nodes": output["allocated_nodes"],
        "live_nodes": output["live_nodes"],
    })
}

fn load_expectations(path: &PathBuf) -> Result<(String, BTreeMap<PathBuf, Value>), String> {
    let hash = digest(path)?;
    let manifest: Value = serde_json::from_slice(
        &std::fs::read(path).map_err(|error| format!("read {}: {error}", path.display()))?,
    )
    .map_err(|error| format!("parse {}: {error}", path.display()))?;
    let parent = path
        .parent()
        .ok_or_else(|| "expectation manifest has no parent directory".to_owned())?;
    let cases = manifest["cases"]
        .as_array()
        .ok_or("expectation manifest requires a cases array")?;
    let mut expected = BTreeMap::new();
    for case in cases {
        let relative = case["path"]
            .as_str()
            .ok_or("expectation case requires a path")?;
        let case_path = std::fs::canonicalize(parent.join(relative))
            .map_err(|error| format!("resolve expectation {relative}: {error}"))?;
        if expected.insert(case_path, case.clone()).is_some() {
            return Err(format!("duplicate expectation path {relative}"));
        }
    }
    Ok((hash, expected))
}

fn expectation_mismatches(output: &Value, expected: &Value) -> Vec<&'static str> {
    let mut mismatches = Vec::new();
    for (output_field, expected_field) in [
        ("status", "expected"),
        ("source_axioms", "source_axioms"),
        ("saturation_iterations", "saturation_iterations"),
        ("branch_points", "branch_points"),
        ("alternatives_tried", "alternatives_tried"),
        ("support_axioms", "support_axioms"),
        ("max_branch_depth", "max_branch_depth"),
        ("resource_halts", "resource_halts"),
        ("number_completion_attempts", "number_completion_attempts"),
        (
            "number_choice_publication_attempts",
            "number_choice_publication_attempts",
        ),
        (
            "number_merge_publication_attempts",
            "number_merge_publication_attempts",
        ),
        (
            "number_clash_publication_attempts",
            "number_clash_publication_attempts",
        ),
        (
            "reactive_atmost_publication_attempts",
            "reactive_atmost_publication_attempts",
        ),
        ("max_ni_nominal_count", "max_ni_nominal_count"),
        ("data_witness_extensions", "data_witness_extensions"),
        (
            "data_witness_extension_attempts",
            "data_witness_extension_attempts",
        ),
        (
            "data_witness_extension_alternative_rollbacks",
            "data_witness_extension_alternative_rollbacks",
        ),
        (
            "data_witness_rejection_publications",
            "data_witness_rejection_publications",
        ),
    ] {
        if expected.get(expected_field).is_some()
            && output[output_field] != expected[expected_field]
        {
            mismatches.push(output_field);
        }
    }
    mismatches
}

fn run(cli: &Cli) -> Result<(Value, bool), String> {
    if !cli.worker.is_file() {
        return Err(format!("worker does not exist: {}", cli.worker.display()));
    }
    let worker_hash = digest(&cli.worker)?;
    let controller = std::env::current_exe().map_err(|error| error.to_string())?;
    let controller_hash = digest(&controller)?;
    let mut input_hashes = BTreeMap::new();
    for input in &cli.inputs {
        if !input.is_file() {
            return Err(format!("input does not exist: {}", input.display()));
        }
        input_hashes.insert(input.clone(), digest(input)?);
    }
    let (expectations_hash, expectations) = match &cli.expectations {
        Some(path) => {
            let (hash, expectations) = load_expectations(path)?;
            if expectations.len() != cli.inputs.len() {
                return Err(format!(
                    "expectation manifest selects {} cases but panel selects {} inputs",
                    expectations.len(),
                    cli.inputs.len()
                ));
            }
            for input in &cli.inputs {
                let canonical = std::fs::canonicalize(input)
                    .map_err(|error| format!("resolve {}: {error}", input.display()))?;
                let expected = expectations
                    .get(&canonical)
                    .ok_or_else(|| format!("no expectation for {}", input.display()))?;
                if expected["sha256"].as_str() != Some(input_hashes[input].as_str()) {
                    return Err(format!(
                        "expectation SHA-256 differs for {}",
                        input.display()
                    ));
                }
            }
            (Some(hash), expectations)
        }
        None => (None, BTreeMap::new()),
    };
    let temporary = TempDir::create()?;
    let mut samples = Vec::new();
    let mut failures = Vec::new();

    for repeat in 0..cli.repeats {
        let policies = if repeat.is_multiple_of(2) {
            [
                ("journal", "Journal"),
                ("snapshot-reference", "SnapshotReference"),
            ]
        } else {
            [
                ("snapshot-reference", "SnapshotReference"),
                ("journal", "Journal"),
            ]
        };
        for input in &cli.inputs {
            for (order, (environment_policy, reported_policy)) in policies.iter().enumerate() {
                if digest(&cli.worker)? != worker_hash {
                    return Err("worker identity changed during panel".into());
                }
                if digest(&controller)? != controller_hash {
                    return Err("controller identity changed during panel".into());
                }
                if digest(input)? != input_hashes[input] {
                    return Err(format!("input identity changed: {}", input.display()));
                }
                let stem = format!("{}-{repeat}-{order}", samples.len());
                let stdout_path = temporary.0.join(format!("{stem}.stdout"));
                let stderr_path = temporary.0.join(format!("{stem}.stderr"));
                let mut command = Command::new(&cli.worker);
                command
                    .arg(input)
                    .env("SROIQ_AGENDA_POLICY", environment_policy);
                let measured =
                    measure_to_files(&mut command, Some(cli.timeout), &stdout_path, &stderr_path)
                        .map_err(|error| format!("spawn worker: {error}"))?;
                let stdout = std::fs::read_to_string(&stdout_path)
                    .map_err(|error| format!("read worker output: {error}"))?;
                let stderr = std::fs::read_to_string(&stderr_path)
                    .map_err(|error| format!("read worker diagnostics: {error}"))?;
                if !measured.ok() {
                    failures.push(format!(
                        "{} {environment_policy} repeat {repeat}: status={} timeout={} stderr={:?}",
                        input.display(),
                        measured.status,
                        measured.timed_out,
                        stderr.chars().take(512).collect::<String>()
                    ));
                    continue;
                }
                let output: Value = match serde_json::from_str(stdout.trim()) {
                    Ok(output) => output,
                    Err(error) => {
                        failures.push(format!(
                            "{} {environment_policy} repeat {repeat}: invalid JSON: {error}",
                            input.display()
                        ));
                        continue;
                    }
                };
                if output["agenda_policy"] != *reported_policy {
                    failures.push(format!(
                        "{} {environment_policy} repeat {repeat}: worker selected {:?}",
                        input.display(),
                        output["agenda_policy"]
                    ));
                }
                if output["status"] == "Unknown" || output["status"].is_null() {
                    failures.push(format!(
                        "{} {environment_policy} repeat {repeat}: non-complete verdict {:?}",
                        input.display(),
                        output["status"]
                    ));
                }
                if cli.expectations.is_some() {
                    let canonical = std::fs::canonicalize(input)
                        .map_err(|error| format!("resolve {}: {error}", input.display()))?;
                    let mismatches = expectation_mismatches(&output, &expectations[&canonical]);
                    if !mismatches.is_empty() {
                        failures.push(format!(
                            "{} {environment_policy} repeat {repeat}: expectation mismatch in {}",
                            input.display(),
                            mismatches.join(",")
                        ));
                    }
                }
                samples.push(Sample {
                    input: input.clone(),
                    policy: environment_policy,
                    repeat,
                    order,
                    wall: measured.wall,
                    peak_rss_bytes: measured.peak_rss_bytes,
                    output,
                });
            }
        }
    }

    let mut summaries = Vec::new();
    let mut observed_reference_copy = false;
    for input in &cli.inputs {
        let expected = samples
            .iter()
            .find(|sample| &sample.input == input)
            .map(|sample| identity(&sample.output));
        for sample in samples.iter().filter(|sample| &sample.input == input) {
            if expected.as_ref() != Some(&identity(&sample.output)) {
                failures.push(format!(
                    "{}: semantic/search identity differs across policies or repetitions",
                    input.display()
                ));
                break;
            }
        }
        for policy in ["journal", "snapshot-reference"] {
            let selected: Vec<&Sample> = samples
                .iter()
                .filter(|sample| &sample.input == input && sample.policy == policy)
                .collect();
            if selected.len() != cli.repeats {
                failures.push(format!(
                    "{} {policy}: expected {} samples, found {}",
                    input.display(),
                    cli.repeats,
                    selected.len()
                ));
                continue;
            }
            let walls: Vec<Duration> = selected.iter().map(|sample| sample.wall).collect();
            let peak_rss = selected
                .iter()
                .map(|sample| sample.peak_rss_bytes)
                .max()
                .unwrap_or(0);
            let copied: Vec<u64> = selected
                .iter()
                .filter_map(|sample| sample.output["agenda"]["snapshot_handles_copied"].as_u64())
                .collect();
            if policy == "journal" && copied.iter().any(|count| *count != 0) {
                failures.push(format!(
                    "{}: journal copied snapshot handles",
                    input.display()
                ));
            }
            if policy == "snapshot-reference" && copied.iter().any(|count| *count > 0) {
                observed_reference_copy = true;
            }
            summaries.push(json!({
                "input":input,
                "policy":policy,
                "samples":selected.len(),
                "median_wall_ms":median(&walls).as_secs_f64() * 1000.0,
                "max_peak_rss_bytes":peak_rss,
                "snapshot_handles_copied":copied,
                "identity":expected,
            }));
        }
    }
    if !observed_reference_copy {
        failures.push("reference policy never copied a snapshot handle".into());
    }
    for (input, expected) in &input_hashes {
        if digest(input)? != *expected {
            failures.push(format!(
                "input identity changed after panel: {}",
                input.display()
            ));
        }
    }
    if digest(&cli.worker)? != worker_hash {
        failures.push("worker identity changed after panel".into());
    }
    if digest(&controller)? != controller_hash {
        failures.push("controller identity changed after panel".into());
    }
    let accepted = failures.is_empty();
    let sample_json: Vec<Value> = samples
        .iter()
        .map(|sample| {
            json!({
                "input":sample.input,
                "policy":sample.policy,
                "repeat":sample.repeat,
                "order":sample.order,
                "wall_ms":sample.wall.as_secs_f64() * 1000.0,
                "peak_rss_bytes":sample.peak_rss_bytes,
                "result":sample.output,
            })
        })
        .collect();
    Ok((
        json!({
            "schema":1,
            "accepted":accepted,
            "protocol":"fresh-process complete tableau consistency; cycled policy order; wait4 RSS",
            "repeats":cli.repeats,
            "timeout_seconds":cli.timeout.as_secs(),
            "worker":cli.worker,
            "worker_sha256":worker_hash,
            "controller":controller,
            "controller_sha256":controller_hash,
            "expectations":cli.expectations,
            "expectations_sha256":expectations_hash,
            "inputs":input_hashes.iter().map(|(path, hash)| json!({"path":path,"sha256":hash})).collect::<Vec<_>>(),
            "summaries":summaries,
            "sample_count":sample_json.len(),
            "samples":cli.include_samples.then_some(sample_json),
            "failures":failures,
        }),
        accepted,
    ))
}

/// Run the fail-closed agenda policy panel.
pub fn main_entry(args: Vec<String>) -> ExitCode {
    let cli = match parse_cli(&args) {
        Ok(Some(cli)) => cli,
        Ok(None) => {
            println!("{HELP}");
            return ExitCode::SUCCESS;
        }
        Err(error) => {
            eprintln!("{error}\n\n{HELP}");
            return ExitCode::from(2);
        }
    };
    match run(&cli) {
        Ok((report, accepted)) => {
            println!("{report}");
            if accepted {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
        Err(error) => {
            eprintln!("agenda policy panel failed: {error}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(unix)]
    fn fake_panel(mismatch: bool) -> (TempDir, Cli) {
        use std::os::unix::fs::PermissionsExt;

        let directory = TempDir::create().unwrap();
        let worker = directory.0.join("worker");
        let input = directory.0.join("input.ofn");
        std::fs::write(&input, "Ontology()").unwrap();
        let differing_iterations = if mismatch {
            r#"if [ "$SROIQ_AGENDA_POLICY" = snapshot-reference ]; then iterations=4; fi"#
        } else {
            ""
        };
        std::fs::write(
            &worker,
            format!(
                r#"#!/bin/sh
policy=Journal
copied=0
iterations=3
if [ "$SROIQ_AGENDA_POLICY" = snapshot-reference ]; then
  policy=SnapshotReference
  copied=1
fi
{differing_iterations}
printf '{{"agenda_policy":"%s","status":"Consistent","support_axioms":[],"saturation_iterations":%s,"branch_points":1,"alternatives_tried":2,"cdbj_retries":1,"cdbj_skips":0,"branch_exhaustions":0,"allocated_nodes":2,"live_nodes":2,"agenda":{{"snapshot_handles_copied":%s}}}}\n' "$policy" "$iterations" "$copied"
"#
            ),
        )
        .unwrap();
        let mut permissions = std::fs::metadata(&worker).unwrap().permissions();
        permissions.set_mode(0o755);
        std::fs::set_permissions(&worker, permissions).unwrap();
        let cli = Cli {
            worker,
            repeats: 3,
            // This fixture tests policy parity, not process-launch latency.
            // Fresh shell workers need startup headroom on the shared CI host;
            // deadline enforcement is covered by the process/measure tests.
            timeout: Duration::from_secs(10),
            include_samples: true,
            expectations: None,
            inputs: vec![input],
        };
        (directory, cli)
    }

    fn arguments(values: &[&str]) -> Vec<String> {
        std::iter::once("agenda-policy-panel".to_owned())
            .chain(values.iter().map(|value| (*value).to_owned()))
            .collect()
    }

    #[test]
    fn cli_requires_inputs_and_three_repetitions() {
        assert!(parse_cli(&arguments(&[])).is_err());
        assert!(parse_cli(&arguments(&["--repeats", "2", "input.ofn"])).is_err());
        let cli = parse_cli(&arguments(&[
            "--repeats",
            "5",
            "--timeout",
            "7",
            "input.ofn",
        ]))
        .unwrap()
        .unwrap();
        assert_eq!(cli.repeats, 5);
        assert_eq!(cli.timeout, Duration::from_secs(7));
        assert!(cli.include_samples);
        assert!(cli.expectations.is_none());
        assert_eq!(cli.inputs, [PathBuf::from("input.ofn")]);
    }

    #[test]
    fn identity_excludes_representation_counters_and_timing() {
        let left = json!({"status":"Consistent","support_axioms":[],"saturation_iterations":3,
            "branch_points":1,"alternatives_tried":2,"cdbj_retries":1,"cdbj_skips":0,
            "branch_exhaustions":0,"allocated_nodes":2,"live_nodes":2,"agenda":{"snapshot_handles_copied":0}});
        let mut right = left.clone();
        right["agenda"]["snapshot_handles_copied"] = 42.into();
        right["total_ms"] = 99.into();
        assert_eq!(identity(&left), identity(&right));
    }

    #[test]
    fn expectation_comparison_catches_common_wrong_answers() {
        let output = json!({"status":"Consistent","source_axioms":3,
            "saturation_iterations":7,"branch_points":3,"alternatives_tried":6,
            "support_axioms":[],"data_witness_extensions":8,
            "data_witness_rejection_publications":64});
        let expected = json!({"expected":"Inconsistent","source_axioms":4,
            "saturation_iterations":7,"branch_points":3,"alternatives_tried":6,
            "support_axioms":[0,1,2,3],"data_witness_extensions":7,
            "data_witness_rejection_publications":63});
        assert_eq!(
            expectation_mismatches(&output, &expected),
            [
                "status",
                "source_axioms",
                "support_axioms",
                "data_witness_extensions",
                "data_witness_rejection_publications"
            ]
        );
    }

    #[cfg(unix)]
    #[test]
    fn panel_accepts_exact_policy_parity_and_rejects_search_drift() {
        let (_directory, cli) = fake_panel(false);
        let (report, accepted) = run(&cli).unwrap();
        assert!(accepted, "{report}");
        assert_eq!(report["samples"].as_array().unwrap().len(), 6);
        assert_eq!(report["failures"], json!([]));

        let (_directory, cli) = fake_panel(true);
        let (report, accepted) = run(&cli).unwrap();
        assert!(!accepted);
        assert!(
            report["failures"].as_array().unwrap()[0]
                .as_str()
                .unwrap()
                .contains("identity differs")
        );
    }
}
