//! One fail-closed workload protocol for the existing `benchmark` binary.
//! Each timed cold process emits the same canonical consistency, taxonomy and
//! named-type result that is checked before its performance can be accepted.
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use serde_json::{Value, json};
use sroiq_conformance::canonical::CanonicalFacts;
use sroiq_conformance::oracle::ReasonerVerdict;
use sroiq_conformance::{canonical_facts_from_ontology, corpus_path, ofn_path};

use crate::measure;

const ENGINES: &[&str] = &["sroiq", "hermit", "openllet", "elk"];
const HELP: &str = "benchmark [--manifest PATH] [--ontology NAME=PATH] [--ontologies NAME,...]\n  [--reasoners sroiq,hermit,openllet] [--require-reference NAME] [--check]\n  [--repeats N] [--timeout SECONDS] [--output REPORT.md] [--json-output REPORT.json]\n  [--artifacts DIR] [--max-wall-ms N] [--max-rss-mib N]\n\nProtocol: consistency + closed named-class taxonomy + named individual types.\nEvery run is a NEW process, including a NEW JVM for Java references. The first\nrun is recorded separately; subsequent cold processes can share OS file caches,\nbut are NOT warm-engine measurements. Driver setup can occur on the first run.\n--check requires sroiq and at least one external reference; every selected\nengine, input, sample and comparison must succeed. Unknown never passes.\nInputs are snapshotted and preflighted; unresolved imports are rejected. Input,\nexecutable and reference identities are checked outside every timed sample.\n--require-reference adds the named reference and enables --check.\nManifest: tab-separated label, workload family, path relative to manifest, SHA256.\nMissing paths/engines never silently disappear. Exact engine and fixture names only.\nKonclude is excluded: its existing driver does not implement this full protocol.\nDefault panel is small regression workloads; it does not establish competitiveness.\nUse explicit real workloads (e.g. --ontology galen=/path/to/galen.owl.xml).\nRSS is OS wait4 accounting for the worker and waited children, not simultaneous\naggregate memory; memory budgets apply to that metric. Wall budgets apply to\nevery subject sample, including the first process. Raw facts/stderr are retained.\n";

#[derive(Clone, Debug)]
struct Workload {
    label: String,
    family: String,
    path: PathBuf,
    expected_sha256: Option<String>,
}

#[derive(Debug)]
struct Cli {
    workloads: Vec<Workload>,
    engines: Vec<String>,
    repeats: usize,
    timeout: Duration,
    check: bool,
    output: Option<PathBuf>,
    json_output: Option<PathBuf>,
    artifacts: Option<PathBuf>,
    max_wall_ms: Option<u64>,
    max_rss_mib: Option<u64>,
}

impl Default for Cli {
    fn default() -> Self {
        Self {
            workloads: Vec::new(),
            engines: vec!["sroiq".into(), "hermit".into(), "openllet".into()],
            repeats: 3,
            timeout: Duration::from_secs(60),
            check: false,
            output: None,
            json_output: None,
            artifacts: None,
            max_wall_ms: None,
            max_rss_mib: None,
        }
    }
}

fn positive(value: &str, option: &str) -> Result<u64, String> {
    value
        .parse::<u64>()
        .ok()
        .filter(|&n| n > 0)
        .ok_or_else(|| format!("{option} requires a positive integer"))
}

fn valid_label(label: &str) -> bool {
    !label.is_empty()
        && label
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || b"-_.".contains(&c))
}

fn read_manifest(path: &Path) -> Result<Vec<Workload>, String> {
    let text =
        std::fs::read_to_string(path).map_err(|e| format!("manifest {}: {e}", path.display()))?;
    let mut workloads = Vec::new();
    for (number, line) in text.lines().enumerate() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let fields: Vec<_> = line.split('\t').collect();
        if fields.len() != 4
            || !valid_label(fields[0])
            || fields[1].is_empty()
            || fields[2].is_empty()
            || fields[3].len() != 64
            || !fields[3].bytes().all(|c| c.is_ascii_hexdigit())
        {
            return Err(format!(
                "manifest line {}: expected label, family, path, SHA256 separated by tabs",
                number + 1
            ));
        }
        workloads.push(Workload {
            label: fields[0].into(),
            family: fields[1].into(),
            path: path.parent().unwrap_or(Path::new(".")).join(fields[2]),
            expected_sha256: Some(fields[3].to_ascii_lowercase()),
        });
    }
    if workloads.is_empty() {
        return Err("manifest selects no workloads".into());
    }
    Ok(workloads)
}

fn parse_cli(args: &[String]) -> Result<Cli, String> {
    let mut cli = Cli::default();
    let mut required = BTreeSet::new();
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        if arg == "--check" {
            cli.check = true;
            continue;
        }
        let value = args.next().ok_or_else(|| format!("{arg} needs a value"))?;
        match arg.as_str() {
            "--manifest" => cli.workloads.extend(read_manifest(Path::new(value))?),
            "--ontology" => {
                let (label, path) = value
                    .split_once('=')
                    .ok_or("--ontology requires NAME=PATH")?;
                if !valid_label(label) || path.is_empty() {
                    return Err("invalid workload name/path".into());
                }
                cli.workloads.push(Workload {
                    label: label.into(),
                    family: "explicit".into(),
                    path: path.into(),
                    expected_sha256: None,
                });
            }
            "--ontologies" => {
                for label in value.split(',') {
                    if !valid_label(label) {
                        return Err(format!("invalid fixture name {label:?}"));
                    }
                    cli.workloads.push(Workload {
                        label: label.into(),
                        family: "regression".into(),
                        path: ofn_path(label),
                        expected_sha256: None,
                    });
                }
            }
            "--reasoners" => cli.engines = value.split(',').map(str::to_owned).collect(),
            "--require-reference" => {
                required.insert(value.clone());
                cli.check = true;
            }
            "--repeats" => {
                cli.repeats =
                    usize::try_from(positive(value, arg)?).map_err(|_| "repeats overflow")?
            }
            "--timeout" => cli.timeout = Duration::from_secs(positive(value, arg)?),
            "--max-wall-ms" => cli.max_wall_ms = Some(positive(value, arg)?),
            "--max-rss-mib" => cli.max_rss_mib = Some(positive(value, arg)?),
            "--output" => cli.output = Some(value.into()),
            "--json-output" => cli.json_output = Some(value.into()),
            "--artifacts" => cli.artifacts = Some(value.into()),
            _ => return Err(format!("unknown option {arg:?}")),
        }
    }
    for name in required {
        if name == "sroiq" {
            return Err("sroiq cannot be its own reference".into());
        }
        if !cli.engines.contains(&name) {
            cli.engines.push(name);
        }
    }
    let mut seen = BTreeSet::new();
    for engine in &cli.engines {
        if !ENGINES.contains(&engine.as_str()) {
            return Err(format!(
                "unknown/inapplicable engine {engine:?}; expected {ENGINES:?}"
            ));
        }
        if !seen.insert(engine) {
            return Err(format!("duplicate engine {engine}"));
        }
    }
    if cli.engines.is_empty() {
        return Err("no engines selected".into());
    }
    if cli.check && (!cli.engines.iter().any(|e| e == "sroiq") || cli.engines.len() < 2) {
        return Err("--check requires sroiq and at least one external reference".into());
    }
    if cli.workloads.is_empty() {
        cli.workloads = read_manifest(&corpus_path("benchmarks/acceptance.tsv"))?;
    }
    let mut seen = BTreeSet::new();
    for workload in &cli.workloads {
        if !seen.insert(&workload.label) {
            return Err(format!("duplicate workload {}", workload.label));
        }
    }
    Ok(cli)
}

/// Entry point shared by the CLI and its subprocess workers.
pub fn main_entry(args: Vec<String>) -> ExitCode {
    if args.first().is_some_and(|a| a == "--worker") {
        return match args.as_slice() {
            [_, engine, path] => match worker(engine, Path::new(path)) {
                Ok(facts) => {
                    print!("{}", facts.render());
                    ExitCode::SUCCESS
                }
                Err(error) => {
                    eprintln!("{error}");
                    ExitCode::FAILURE
                }
            },
            _ => ExitCode::from(2),
        };
    }
    if args.iter().any(|a| a == "--help" || a == "-h") {
        print!("{HELP}");
        return ExitCode::SUCCESS;
    }
    let cli = match parse_cli(&args) {
        Ok(cli) => cli,
        Err(error) => {
            eprintln!("{error}");
            return ExitCode::from(2);
        }
    };
    match run(&cli, &args) {
        Ok(passes) if passes || !cli.check => ExitCode::SUCCESS,
        Ok(_) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}

fn parse_ontology(path: &Path) -> Result<sroiq_syntax::Ontology, String> {
    let text = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
    // A parser failure is not permission to retry another grammar that may
    // silently accept less. These are the explicitly supported input syntaxes.
    let ontology =
        if text.trim_start().starts_with("<?xml") || text.trim_start().starts_with("<Ontology") {
            sroiq_io::xml::parse_owlxml(&text).map_err(|e| format!("OWL/XML: {e:?}"))
        } else {
            sroiq_io::ofn::parse(&text).map_err(|e| format!("OFN: {e:?}"))
        }?;
    if !ontology.imports().is_empty() {
        return Err(
            "unresolved imports: flatten and pin a self-contained ontology before benchmarking"
                .into(),
        );
    }
    Ok(ontology)
}

fn worker(engine: &str, path: &Path) -> Result<CanonicalFacts, String> {
    let corpus = corpus_path("");
    match engine {
        "sroiq" => canonical_facts_from_ontology(&parse_ontology(path)?)
            .map_err(|e| format!("sroiq: {e:?}")),
        "hermit" => crate::hermit::HermitInvocation::detect(&corpus)
            .ok_or("hermit unavailable")?
            .classify_facts(path)
            .map_err(|e| e.to_string()),
        "openllet" => crate::openllet::OpenlletInvocation::detect(&corpus)
            .ok_or("openllet unavailable")?
            .with_timeout(Duration::from_secs(86_400))
            .classify_facts(path)
            .map_err(|e| e.to_string()),
        "elk" => {
            // The controller validates imports and profile eligibility on the
            // pinned input before timing, so ELK does not pay an extra Rust parse.
            crate::elk::ElkInvocation::detect(&corpus)
                .ok_or("elk unavailable")?
                .classify_facts(path)
                .map_err(|e| e.to_string())
        }
        _ => Err(format!("unknown worker engine {engine}")),
    }
}

pub(crate) fn digest(path: &Path) -> Result<String, String> {
    if !path.is_file() {
        return Err(format!(
            "input/asset is not a regular file: {}",
            path.display()
        ));
    }
    for (program, prefix) in [
        ("sha256sum", Vec::<&str>::new()),
        ("shasum", vec!["-a", "256"]),
    ] {
        match crate::process::output(
            Command::new(program).args(prefix).arg("--").arg(path),
            Duration::from_secs(30),
        ) {
            Ok(output) if output.status.success() => {
                let hash = String::from_utf8_lossy(&output.stdout)
                    .split_whitespace()
                    .next()
                    .unwrap_or("")
                    .to_owned();
                if hash.len() == 64 && hash.bytes().all(|c| c.is_ascii_hexdigit()) {
                    return Ok(hash);
                }
            }
            _ => {}
        }
    }
    Err(format!(
        "cannot SHA256 {} (need readable file and sha256sum or shasum)",
        path.display()
    ))
}

/// Copy once into the evidence directory and verify the actual worker input.
/// Subsequent source edits cannot change what later timed samples reason over.
fn snapshot_workload(
    workload: &Workload,
    artifacts: &Path,
) -> Result<(Workload, String, bool), String> {
    let source_hash = digest(&workload.path)?;
    if workload
        .expected_sha256
        .as_ref()
        .is_some_and(|expected| expected != &source_hash)
    {
        return Err("input SHA256 differs from manifest".into());
    }
    let mut path = artifacts.join(format!("{}.input", workload.label));
    if let Some(extension) = workload.path.extension() {
        let mut name = path.into_os_string();
        name.push(".");
        name.push(extension);
        path = name.into();
    }
    std::fs::copy(&workload.path, &path).map_err(|e| format!("snapshot input: {e}"))?;
    require_digest(&path, &source_hash)?;
    // Reject unsupported input/imports uniformly before any selected engine
    // runs. Each worker still pays its own native ontology parsing cost.
    let ontology = parse_ontology(&path)?;
    let in_el = sroiq_tableau::is_in_el(&ontology);
    let snapshot = Workload {
        path,
        ..workload.clone()
    };
    Ok((snapshot, source_hash, in_el))
}

fn require_digest(path: &Path, expected: &str) -> Result<(), String> {
    let actual = digest(path)?;
    if actual != expected {
        return Err(format!("identity changed: {}", path.display()));
    }
    Ok(())
}

type ReferenceAssets = BTreeMap<PathBuf, String>;

/// Actual classpath assets used by the existing engine driver. ELK and HermiT
/// share the .hermit JAR directory, but have separate driver classes.
fn reference_assets(engine: &str, include_driver_classes: bool) -> Result<ReferenceAssets, String> {
    let (directory, driver) = match engine {
        "sroiq" => return Ok(BTreeMap::new()),
        "hermit" => (corpus_path(".hermit"), "HermitDriver"),
        "elk" => (corpus_path(".hermit"), "ElkDriver"),
        "openllet" => (corpus_path(".openllet"), "OpenlletDriver"),
        _ => return Err(format!("unknown reference engine {engine}")),
    };
    collect_reference_assets(
        &directory,
        &corpus_path(&format!("scripts/{driver}.java")),
        driver,
        include_driver_classes,
    )
}

fn collect_reference_assets(
    directory: &Path,
    source: &Path,
    driver: &str,
    include_driver_classes: bool,
) -> Result<ReferenceAssets, String> {
    let mut paths = vec![source.to_owned(), crate::java::tool("java")];
    let entries = std::fs::read_dir(directory)
        .map_err(|e| format!("reference assets {}: {e}", directory.display()))?;
    for entry in entries {
        let path = entry
            .map_err(|e| format!("reference asset enumeration: {e}"))?
            .path();
        let is_jar = path.extension().is_some_and(|extension| extension == "jar");
        let is_driver_class = include_driver_classes
            && path
                .extension()
                .is_some_and(|extension| extension == "class")
            && path.file_stem().is_some_and(|stem| {
                let stem = stem.to_string_lossy();
                stem == driver || stem.starts_with(&format!("{driver}$"))
            });
        if is_jar || is_driver_class {
            paths.push(path);
        }
    }
    if include_driver_classes {
        paths.push(directory.join(format!("{driver}.class")));
    }
    paths
        .into_iter()
        .map(|path| digest(&path).map(|hash| (path, hash)))
        .collect()
}

fn assets_json(assets: &ReferenceAssets) -> Value {
    Value::Array(
        assets
            .iter()
            .map(|(path, hash)| json!({"path": path, "sha256": hash}))
            .collect(),
    )
}

fn facts_match(a: &CanonicalFacts, b: &CanonicalFacts) -> bool {
    let a_tax = ReasonerVerdict::from_canonical_facts("", a);
    let b_tax = ReasonerVerdict::from_canonical_facts("", b);
    let close_types = |facts: &CanonicalFacts, taxonomy: &ReasonerVerdict| {
        let mut types = facts.realization.clone();
        for (class, individual) in &facts.realization {
            for (sub, sup) in &taxonomy.subsumptions {
                if sub == class && sup != sroiq_conformance::oracle::NOTHING {
                    types.insert((sup.clone(), individual.clone()));
                }
            }
        }
        types
    };
    a_tax == b_tax && close_types(a, &a_tax) == close_types(b, &b_tax)
}

#[derive(Debug)]
struct Cell {
    engine: String,
    status: String,
    details: String,
    samples: Vec<Value>,
    facts: Option<CanonicalFacts>,
    reference_assets: ReferenceAssets,
}

fn sample_status(measured: &measure::Measured) -> &'static str {
    if measured.timed_out {
        "timeout"
    } else if !measured.status.success() {
        "error"
    } else {
        "ok"
    }
}

fn run_cell(
    cli: &Cli,
    workload: &Workload,
    engine: &str,
    artifacts: &Path,
    exe: &Path,
    executable_hash: &str,
    input_hash: &str,
) -> Cell {
    let mut cell = Cell {
        engine: engine.into(),
        status: "ok".into(),
        details: String::new(),
        samples: Vec::new(),
        facts: None,
        reference_assets: BTreeMap::new(),
    };
    let stable_assets = match reference_assets(engine, false) {
        Ok(assets) => assets,
        Err(error) => {
            cell.status = "provenance-error".into();
            cell.details = error;
            return cell;
        }
    };
    for index in 0..=cli.repeats {
        let before = (|| {
            require_digest(exe, executable_hash)?;
            require_digest(&workload.path, input_hash)?;
            let assets = reference_assets(engine, index > 0)?;
            let expected = if index == 0 {
                &stable_assets
            } else {
                &cell.reference_assets
            };
            if &assets != expected {
                return Err("reference assets changed before sample".into());
            }
            Ok::<_, String>(())
        })();
        if let Err(error) = before {
            cell.status = "provenance-error".into();
            cell.details = error;
            break;
        }
        let stem = format!("{}-{engine}-{index}", workload.label);
        let stdout = artifacts.join(format!("{stem}.facts"));
        let stderr = artifacts.join(format!("{stem}.stderr"));
        let mut command = Command::new(exe);
        command.arg("--worker").arg(engine).arg(&workload.path);
        let measured =
            match measure::measure_to_files(&mut command, Some(cli.timeout), &stdout, &stderr) {
                Ok(measured) => measured,
                Err(error) => {
                    cell.status = "spawn-error".into();
                    cell.details = error.to_string();
                    break;
                }
            };
        cell.status = sample_status(&measured).into();
        cell.samples.push(json!({"index": index, "phase": if index == 0 { "first_process" } else { "repeated_cold_process" },
            "wall_ms": measured.wall.as_secs_f64() * 1000.0, "peak_rss_bytes": measured.peak_rss_bytes,
            "exit_code": measured.status.code(), "timed_out": measured.timed_out,
            "facts_path": stdout, "stderr_path": stderr}));
        if cell.status != "ok" {
            cell.details = std::fs::read_to_string(&stderr)
                .unwrap_or_default()
                .chars()
                .take(4000)
                .collect();
            break;
        }
        let after = (|| {
            require_digest(exe, executable_hash)?;
            require_digest(&workload.path, input_hash)?;
            if reference_assets(engine, false)? != stable_assets {
                return Err("reference JARs or driver source changed during sample".into());
            }
            let assets = reference_assets(engine, true)?;
            if index > 0 && assets != cell.reference_assets {
                return Err("reference driver classes changed during repeated sample".into());
            }
            Ok::<_, String>(assets)
        })();
        match after {
            Ok(assets) => cell.reference_assets = assets,
            Err(error) => {
                cell.status = "provenance-error".into();
                cell.details = error;
                break;
            }
        }
        let facts = match CanonicalFacts::parse_file(&stdout) {
            Ok(facts) => facts,
            Err(error) => {
                cell.status = "invalid-result".into();
                cell.details = error.to_string();
                break;
            }
        };
        if cell
            .facts
            .as_ref()
            .is_some_and(|previous| !facts_match(previous, &facts))
        {
            cell.status = "nondeterministic-result".into();
            break;
        }
        cell.facts = Some(facts);
        if engine == "sroiq"
            && (cli
                .max_wall_ms
                .is_some_and(|limit| measured.wall > Duration::from_millis(limit))
                || cli
                    .max_rss_mib
                    .is_some_and(|limit| measured.peak_rss_bytes > limit.saturating_mul(1_048_576)))
        {
            cell.status = "budget-exceeded".into();
            break;
        }
    }
    cell
}

fn compare_cells(cells: &mut [Cell]) -> bool {
    let baseline = cells
        .iter()
        .find(|c| c.engine == "sroiq")
        .and_then(|c| c.facts.clone());
    let Some(subject) = baseline else {
        return false;
    };
    let mut references = 0;
    for cell in cells.iter_mut().filter(|c| c.engine != "sroiq") {
        if cell.status == "ok" {
            references += 1;
            if !cell
                .facts
                .as_ref()
                .is_some_and(|reference| facts_match(&subject, reference))
            {
                cell.status = "disagreement".into();
                cell.details = "consistency, closed named taxonomy or named types differ from sroiq; inspect raw facts".into();
            }
        }
    }
    references > 0 && cells.iter().all(|c| c.status == "ok")
}

fn command_text(program: impl AsRef<std::ffi::OsStr>, args: &[&str]) -> Option<String> {
    crate::process::output(Command::new(program).args(args), Duration::from_secs(5))
        .ok()
        .filter(|o| o.status.success())
        .map(|o| {
            format!(
                "{}{}",
                String::from_utf8_lossy(&o.stdout),
                String::from_utf8_lossy(&o.stderr)
            )
            .trim()
            .to_owned()
        })
}

fn provenance(exe: &Path, executable_hash: &str, args: &[String]) -> Value {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let root = root.to_string_lossy();
    json!({"benchmark_executable": exe, "benchmark_sha256": executable_hash,
        "head_at_run_not_build_provenance": command_text("git", &["-C", &root, "rev-parse", "HEAD"]),
        "dirty_at_run": command_text("git", &["-C", &root, "status", "--porcelain", "--untracked-files=no"]),
        "host": command_text("uname", &["-a"]), "architecture": std::env::consts::ARCH,
        "os": std::env::consts::OS, "cwd": std::env::current_dir().ok(), "available_parallelism": std::thread::available_parallelism().map(|n| n.get()).ok(),
        "java": command_text(crate::java::tool("java"), &["-version"]), "args": args,
        "engine_environment": (["SROIQ_BINARY_ABSORPTION", "SROIQ_CLASSIFY_ALGO", "SROIQ_ET_COMPLETION_REUSE", "SROIQ_FORALL_MODE", "SROIQ_MAX_TABLEAU_ITERATIONS", "SROIQ_MAX_TABLEAU_NODES", "SROIQ_MAX_PROOF_NODES", "SROIQ_MAX_OPEN_BRANCHES", "SROIQ_MAX_RETAINED_FIRINGS", "SROIQ_MAX_FORALL_TOKENS", "SROIQ_NO_PSEUDO_MERGE", "SROIQ_NO_SHIF", "SROIQ_NO_SHIF_COUPLE", "SROIQ_NO_TOLD_SATURATION", "SROIQ_PSEUDO_MERGE", "RAYON_NUM_THREADS", "JAVA_HOME", "JAVA_TOOL_OPTIONS", "JDK_JAVA_OPTIONS"]
            .iter().map(|name| ((*name).to_owned(), std::env::var(name).ok())).collect::<std::collections::BTreeMap<_,_>>()),
        "reference_assets": "recorded per engine after first-process driver setup and verified for every repeated sample"})
}

fn run(cli: &Cli, args: &[String]) -> Result<bool, String> {
    let timestamp = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|e| e.to_string())?
        .as_nanos();
    let artifacts = cli.artifacts.clone().unwrap_or_else(|| {
        std::env::temp_dir().join(format!(
            "sroiq-benchmark-{}-{timestamp}",
            std::process::id()
        ))
    });
    // New directory prevents concurrent/stale result contamination and preserves old evidence.
    std::fs::create_dir(&artifacts)
        .map_err(|e| format!("create new artifact directory {}: {e}", artifacts.display()))?;
    let artifacts = artifacts.canonicalize().map_err(|e| e.to_string())?;
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let executable_hash = digest(&exe)?;
    let mut rows = Vec::new();
    let mut all_pass = true;
    let mut report = String::from(
        "# Correctness-coupled reasoner benchmark\n\nProtocol: consistency + closed named taxonomy + named individual types. Every sample is a fresh process; Java samples include JVM startup. The first process is recorded separately. Repeats are not warm-engine measurements. RSS is OS wait4 accounting, not simultaneous aggregate tree memory.\n\nOnly exact matching results qualify; failures, Unknown, timeouts and absent inputs remain in coverage. Tiny regression fixtures do not establish competitive performance.\n\n| Workload | Engine | Repeated cold median (ms) | Peak RSS (MiB) | Status |\n|---|---|---:|---:|---|\n",
    );
    for workload in &cli.workloads {
        eprintln!(
            "benchmark: {} ({})",
            workload.label,
            workload.path.display()
        );
        let (snapshot, hash, in_el) = match snapshot_workload(workload, &artifacts) {
            Ok(snapshot) => snapshot,
            Err(error) => {
                all_pass = false;
                report.push_str(&format!(
                    "| {} | all selected | — | — | input-error |\n",
                    workload.label
                ));
                rows.push(json!({"label":workload.label,"family":workload.family,"path":workload.path,"status":"input-error","details":error}));
                continue;
            }
        };
        let mut cells = Vec::new();
        for engine in &cli.engines {
            let cell = if engine == "elk" && !in_el {
                Cell {
                    engine: engine.clone(),
                    status: "inapplicable".into(),
                    details: "elk is inapplicable outside OWL 2 EL".into(),
                    samples: Vec::new(),
                    facts: None,
                    reference_assets: BTreeMap::new(),
                }
            } else {
                run_cell(
                    cli,
                    &snapshot,
                    engine,
                    &artifacts,
                    &exe,
                    &executable_hash,
                    &hash,
                )
            };
            eprintln!("  {engine}: {}", cell.status);
            cells.push(cell);
        }
        let accepted = compare_cells(&mut cells);
        all_pass &= accepted;
        let mut cell_json = Vec::new();
        for cell in &cells {
            let mut walls: Vec<_> = cell
                .samples
                .iter()
                .skip(1)
                .filter_map(|s| s["wall_ms"].as_f64())
                .collect();
            walls.sort_by(f64::total_cmp);
            let median = (!walls.is_empty()).then(|| walls[(walls.len() - 1) / 2]);
            let peak = cell
                .samples
                .iter()
                .filter_map(|s| s["peak_rss_bytes"].as_u64())
                .max()
                .unwrap_or(0);
            let reported_status = if cell.status == "ok" && !accepted {
                "unverified"
            } else {
                &cell.status
            };
            report.push_str(&format!(
                "| {} | {} | {} | {:.2} | {} |\n",
                workload.label,
                cell.engine,
                median
                    .map(|v| format!("{v:.2}"))
                    .unwrap_or_else(|| "—".into()),
                peak as f64 / 1_048_576.0,
                reported_status
            ));
            cell_json.push(json!({"engine":cell.engine,"status":reported_status,"details":cell.details,"median_cold_wall_ms":median,
                "peak_rss_bytes":peak,"samples":cell.samples,"qualified_performance":accepted,
                "reference_assets_after_setup": assets_json(&cell.reference_assets)}));
        }
        rows.push(json!({"label":workload.label,"family":workload.family,"path":workload.path,"snapshot_path":snapshot.path,"sha256":hash,"expected_sha256":workload.expected_sha256,"accepted":accepted,"cells":cell_json}));
    }
    require_digest(&exe, &executable_hash)?;
    let evidence = json!({"schema_version":1,"protocol":"consistency-closed-named-taxonomy-named-types","started_unix_ns":timestamp.to_string(),
        "passes":all_pass,"check":cli.check,"selected_engines":cli.engines,"selected_workloads":cli.workloads.len(),"repeats":cli.repeats,
        "timeout_seconds":cli.timeout.as_secs(),"subject_max_wall_ms":cli.max_wall_ms,"subject_max_rss_mib":cli.max_rss_mib,
        "artifacts":artifacts,"metadata":provenance(&exe,&executable_hash,args),"workloads":rows});
    let json_path = cli
        .json_output
        .clone()
        .unwrap_or_else(|| artifacts.join("report.json"));
    std::fs::write(
        &json_path,
        serde_json::to_vec_pretty(&evidence).map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())?;
    report.push_str(&format!(
        "\nAcceptance: **{}**. Selected workloads: {}. Raw evidence: `{}`. JSON: `{}`.\n",
        if all_pass {
            "PASS"
        } else {
            "FAIL / UNVERIFIED"
        },
        cli.workloads.len(),
        artifacts.display(),
        json_path.display()
    ));
    if let Some(path) = &cli.output {
        std::fs::write(path, &report).map_err(|e| e.to_string())?;
    } else {
        print!("{report}");
    }
    eprintln!("benchmark evidence: {}", json_path.display());
    Ok(all_pass)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};

    static NEXT: AtomicU64 = AtomicU64::new(0);
    struct Temp(PathBuf);
    impl Temp {
        fn new() -> Self {
            let path = std::env::temp_dir().join(format!(
                "sroiq-acceptance-unit-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            std::fs::create_dir(&path).unwrap();
            Self(path)
        }
    }
    impl Drop for Temp {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn args(values: &[&str]) -> Vec<String> {
        values.iter().map(|v| (*v).into()).collect()
    }
    fn cell(engine: &str, facts: CanonicalFacts) -> Cell {
        Cell {
            engine: engine.into(),
            status: "ok".into(),
            details: String::new(),
            samples: Vec::new(),
            facts: Some(facts),
            reference_assets: BTreeMap::new(),
        }
    }
    #[test]
    fn strict_cli_rejects_vacuous_and_ambiguous_evidence() {
        for input in [
            vec!["--reasoners", "sroiq", "--check"],
            vec!["--reasoners", "hermit", "--check"],
            vec!["--reasoners", "sroiq,herm"],
            vec!["--reasoners", "sroiq,sroiq"],
            vec!["--repeats", "0"],
            vec!["--timeout", "oops"],
            vec!["--require-reference", "sroiq"],
            vec!["--ontology", "../escape=file"],
        ] {
            assert!(parse_cli(&args(&input)).is_err(), "{input:?}");
        }
        let cli = parse_cli(&args(&[
            "--reasoners",
            "sroiq",
            "--require-reference",
            "hermit",
            "--ontology",
            "missing=/definitely/missing.ofn",
        ]))
        .unwrap();
        assert_eq!(cli.engines, ["sroiq", "hermit"]);
        assert!(cli.check);
        assert_eq!(cli.workloads.len(), 1); // missing inputs remain selected
    }
    #[test]
    fn acceptance_requires_all_selected_engines_and_identical_types() {
        let facts = CanonicalFacts::default();
        assert!(!compare_cells(&mut [cell("sroiq", facts.clone())]));
        let mut same = vec![cell("sroiq", facts.clone()), cell("hermit", facts.clone())];
        assert!(compare_cells(&mut same));
        same[1].status = "timeout".into();
        assert!(!compare_cells(&mut same));
        let mut wrong = facts.clone();
        wrong.realization.insert(("urn:C".into(), "urn:i".into()));
        let mut cells = vec![
            cell("sroiq", facts.clone()),
            cell("hermit", facts.clone()),
            cell("openllet", wrong),
        ];
        assert!(!compare_cells(&mut cells));
        assert_eq!(cells[2].status, "disagreement");
        let mut inconsistent = facts.clone();
        inconsistent.consistency = sroiq_conformance::canonical::Consistency::Inconsistent;
        assert!(!facts_match(&facts, &inconsistent));
    }
    #[test]
    fn comparison_accepts_closed_taxonomy_but_detects_missing_edges() {
        let mut direct = CanonicalFacts::default();
        direct.subsumptions.extend([
            ("urn:A".into(), "urn:B".into()),
            ("urn:B".into(), "urn:C".into()),
        ]);
        let mut closed = direct.clone();
        closed.subsumptions.insert(("urn:A".into(), "urn:C".into()));
        assert!(facts_match(&direct, &closed));
        closed.subsumptions.insert(("urn:C".into(), "urn:A".into()));
        assert!(!facts_match(&direct, &closed));
        assert!(
            "[consistency]\nunknown\n[unsatisfiable]\n[subsumptions]\n[realization]\n"
                .parse::<CanonicalFacts>()
                .is_err()
        );
    }
    #[test]
    fn default_manifest_is_pinned_and_nonempty() {
        let workloads = read_manifest(&corpus_path("benchmarks/acceptance.tsv")).unwrap();
        assert!(workloads.len() >= 5);
        for workload in workloads {
            assert_eq!(
                Some(digest(&workload.path).unwrap()),
                workload.expected_sha256
            );
        }
    }

    #[test]
    fn snapshot_freezes_input_and_checks_manifest_and_later_identity() {
        let temp = Temp::new();
        let source = temp.0.join("source.ofn");
        let ontology = "Ontology(SubClassOf(<urn:A> <urn:B>))";
        std::fs::write(&source, ontology).unwrap();
        let hash = digest(&source).unwrap();
        let mut workload = Workload {
            label: "pinned".into(),
            family: "test".into(),
            path: source.clone(),
            expected_sha256: Some(hash.clone()),
        };
        let (snapshot, actual, _) = snapshot_workload(&workload, &temp.0).unwrap();
        assert_eq!(actual, hash);
        assert_eq!(snapshot.path.extension().unwrap(), "ofn");
        assert_ne!(snapshot.path, source);
        std::fs::write(&source, "Ontology()").unwrap();
        assert_eq!(std::fs::read_to_string(&snapshot.path).unwrap(), ontology);
        assert!(require_digest(&snapshot.path, &hash).is_ok());
        workload.expected_sha256 = Some("0".repeat(64));
        assert!(
            snapshot_workload(&workload, &temp.0)
                .unwrap_err()
                .contains("manifest")
        );
        std::fs::write(&snapshot.path, "changed").unwrap();
        assert!(
            require_digest(&snapshot.path, &hash)
                .unwrap_err()
                .contains("identity changed")
        );
        std::fs::remove_file(&snapshot.path).unwrap();
        assert!(require_digest(&snapshot.path, &hash).is_err());
    }

    #[test]
    fn reference_identity_includes_selected_driver_and_fails_on_missing_assets() {
        let temp = Temp::new();
        let source = temp.0.join("ElkDriver.java");
        let jar = temp.0.join("elk.jar");
        let class = temp.0.join("ElkDriver.class");
        let nested = temp.0.join("ElkDriver$Renderer.class");
        for path in [&source, &jar] {
            std::fs::write(path, "original").unwrap();
        }
        let collect = |classes| collect_reference_assets(&temp.0, &source, "ElkDriver", classes);
        let before = collect(false).unwrap();
        assert_eq!(before.len(), 3);
        assert!(before.contains_key(&crate::java::tool("java")));
        assert!(collect(true).is_err()); // first-process driver compilation is allowed
        for path in [&class, &nested] {
            std::fs::write(path, "bytecode").unwrap();
        }
        std::fs::write(temp.0.join("HermitDriver.class"), "unselected").unwrap();
        let setup = collect(true).unwrap();
        assert_eq!(setup.len(), 5);
        assert_eq!(collect(false).unwrap(), before);
        std::fs::write(&nested, "changed bytecode").unwrap();
        assert_ne!(collect(true).unwrap(), setup);
        std::fs::write(&jar, "changed jar").unwrap();
        assert_ne!(collect(false).unwrap(), before);
        std::fs::remove_file(&source).unwrap();
        assert!(collect(false).is_err());
    }

    #[cfg(unix)]
    #[test]
    fn sample_that_changes_its_input_cannot_qualify() {
        use std::os::unix::fs::PermissionsExt;
        let temp = Temp::new();
        let exe = temp.0.join("worker.sh");
        let input = temp.0.join("input.ofn");
        std::fs::write(&exe, "#!/bin/sh\nprintf 'Ontology()' > \"$3\"\n").unwrap();
        std::fs::set_permissions(&exe, std::fs::Permissions::from_mode(0o700)).unwrap();
        std::fs::write(&input, "Ontology(SubClassOf(<urn:A> <urn:B>))").unwrap();
        let workload = Workload {
            label: "changed".into(),
            family: "test".into(),
            path: input.clone(),
            expected_sha256: None,
        };
        let cell = run_cell(
            &Cli::default(),
            &workload,
            "sroiq",
            &temp.0,
            &exe,
            &digest(&exe).unwrap(),
            &digest(&input).unwrap(),
        );
        assert_eq!(cell.status, "provenance-error");
        assert!(cell.details.contains("identity changed"));
        assert_eq!(cell.samples.len(), 1);
        assert!(cell.facts.is_none());
    }
}
