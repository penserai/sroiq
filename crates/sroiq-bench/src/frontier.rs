//! Golden Closure Atlas: correctness-coupled feature and frontier benchmark.
//!
//! Each scenario adds one axiom to a shared, consistent OWL 2 DL ontology.
//! Denying an entailed closure turns the scenario inconsistent, reducing
//! taxonomy, realization, role, identity and datatype questions to the same
//! consistency task on every engine. Satisfiable controls protect against a
//! benchmark that rewards indiscriminate contradiction.

use crate::acceptance::digest;
use crate::konclude::KoncludeInvocation;
use crate::measure;
use serde_json::{Value, json};
use sroiq_conformance::canonical::Consistency as CanonicalConsistency;
use sroiq_conformance::corpus_path;
use sroiq_tableau::{AlchReasoner, Consistency};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

const ENGINES: &[&str] = &["sroiq", "hermit", "openllet", "konclude"];
const HELP: &str = "frontier-atlas [--manifest PATH] [--engines NAMES]\n  [--require-engine NAME] [--reference-corpus PATH] [--timeout SECONDS]\n  [--artifacts DIR] [--output REPORT.md] [--json-output REPORT.json]\n  [--check] [--require-frontier]\n\nEvery challenge is a self-contained consistency task materialized from one\npinned base ontology plus one overlay axiom. Required cases must match exactly.\nFrontier Unknown/timeout/unsupported results remain visible but fail only with\n--require-frontier; a wrong Boolean answer always fails. Each worker runs in a\nnew process group with a hard deadline.\n";

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Tier {
    Required,
    Frontier,
}

impl Tier {
    fn parse(value: &str) -> Option<Self> {
        match value {
            "required" => Some(Self::Required),
            "frontier" => Some(Self::Frontier),
            _ => None,
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            Self::Required => "required",
            Self::Frontier => "frontier",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Expected {
    Consistent,
    Inconsistent,
}

impl Expected {
    fn parse(value: &str) -> Option<Self> {
        match value {
            "consistent" => Some(Self::Consistent),
            "inconsistent" => Some(Self::Inconsistent),
            _ => None,
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            Self::Consistent => "consistent",
            Self::Inconsistent => "inconsistent",
        }
    }
}

#[derive(Clone, Debug)]
pub struct Challenge {
    pub id: String,
    pub tier: Tier,
    pub expected: Expected,
    pub family: String,
    pub kind: String,
    pub features: Vec<String>,
    pub overlay: Option<String>,
    pub sha256: String,
}

#[derive(Clone, Debug)]
pub struct Atlas {
    pub manifest_path: PathBuf,
    pub base_path: PathBuf,
    pub base_sha256: String,
    pub base_source: String,
    pub challenges: Vec<Challenge>,
}

fn valid_label(value: &str) -> bool {
    !value.is_empty()
        && value
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || b"-_.".contains(&byte))
}

/// Load and validate a Closure Atlas manifest. Input identity is checked before
/// any worker runs, so a report can never silently describe edited scenarios.
pub fn load_atlas(path: &Path) -> Result<Atlas, String> {
    let text = std::fs::read_to_string(path)
        .map_err(|error| format!("read manifest {}: {error}", path.display()))?;
    let root = path.parent().unwrap_or(Path::new("."));
    let mut base_name = None;
    let mut expected_base_hash = None;
    let mut challenges = Vec::new();
    let mut ids = BTreeSet::new();
    for (index, raw) in text.lines().enumerate() {
        if let Some(value) = raw.strip_prefix("# base: ") {
            base_name = Some(value.trim().to_owned());
            continue;
        }
        if let Some(value) = raw.strip_prefix("# base-sha256: ") {
            expected_base_hash = Some(value.trim().to_ascii_lowercase());
            continue;
        }
        if raw.is_empty() || raw.starts_with('#') {
            continue;
        }
        let fields = raw.split('\t').collect::<Vec<_>>();
        if fields.len() != 8 {
            return Err(format!(
                "manifest line {}: expected 8 tab-separated fields",
                index + 1
            ));
        }
        let id = fields[0];
        let tier = Tier::parse(fields[1])
            .ok_or_else(|| format!("manifest line {}: invalid tier", index + 1))?;
        let expected = Expected::parse(fields[2])
            .ok_or_else(|| format!("manifest line {}: invalid expected verdict", index + 1))?;
        let hash = fields[7].to_ascii_lowercase();
        if !valid_label(id)
            || fields[3].is_empty()
            || !["base", "closure", "constraint", "control", "frontier"].contains(&fields[4])
            || fields[5].is_empty()
            || hash.len() != 64
            || !hash.bytes().all(|byte| byte.is_ascii_hexdigit())
            || !ids.insert(id.to_owned())
        {
            return Err(format!(
                "manifest line {}: invalid or duplicate entry",
                index + 1
            ));
        }
        let features = fields[5]
            .split(',')
            .map(str::trim)
            .map(str::to_owned)
            .collect::<Vec<_>>();
        if features.iter().any(String::is_empty) {
            return Err(format!("manifest line {}: empty feature tag", index + 1));
        }
        if fields[4] == "closure"
            && (expected != Expected::Inconsistent
                || fields[6] == "-"
                || fields[6].trim().is_empty())
        {
            return Err(format!(
                "manifest line {}: closure requires a nonempty denial and an inconsistent expectation",
                index + 1
            ));
        }
        challenges.push(Challenge {
            id: id.to_owned(),
            tier,
            expected,
            family: fields[3].to_owned(),
            kind: fields[4].to_owned(),
            features,
            overlay: (fields[6] != "-").then(|| fields[6].to_owned()),
            sha256: hash,
        });
    }
    let base_name = base_name.ok_or("manifest is missing '# base: ...'")?;
    let expected_base_hash = expected_base_hash.ok_or("manifest is missing base SHA256")?;
    if expected_base_hash.len() != 64
        || !expected_base_hash
            .bytes()
            .all(|byte| byte.is_ascii_hexdigit())
    {
        return Err("manifest base SHA256 is malformed".into());
    }
    if challenges.is_empty() {
        return Err("manifest contains no challenges".into());
    }
    let bases = challenges
        .iter()
        .filter(|challenge| challenge.kind == "base")
        .collect::<Vec<_>>();
    if bases.len() != 1
        || bases[0].overlay.is_some()
        || bases[0].expected != Expected::Consistent
        || bases[0].tier != Tier::Required
    {
        return Err(
            "manifest requires exactly one unmodified, required, consistent base challenge".into(),
        );
    }
    let base_path = root.join(base_name);
    let base_sha256 = digest(&base_path)?;
    if base_sha256 != expected_base_hash {
        return Err(format!(
            "base SHA256 differs: expected {expected_base_hash}, found {base_sha256}"
        ));
    }
    let base_source = std::fs::read_to_string(&base_path)
        .map_err(|error| format!("read base {}: {error}", base_path.display()))?;
    Ok(Atlas {
        manifest_path: path.to_owned(),
        base_path,
        base_sha256,
        base_source,
        challenges,
    })
}

/// Insert one overlay before the outer `Ontology(...)` closing parenthesis.
pub fn materialize(base: &str, overlay: Option<&str>) -> Result<String, String> {
    let Some(overlay) = overlay else {
        return Ok(base.to_owned());
    };
    let trimmed = base.trim_end();
    let Some(prefix) = trimmed.strip_suffix(')') else {
        return Err("base ontology does not end in ')'".into());
    };
    Ok(format!("{prefix}\n{overlay}\n)\n"))
}

fn sroiq_verdict(path: &Path) -> Result<&'static str, String> {
    let source = std::fs::read_to_string(path).map_err(|error| error.to_string())?;
    let ontology = sroiq_io::ofn::parse(&source).map_err(|error| format!("{error:?}"))?;
    let mut reasoner = AlchReasoner::new(ontology).map_err(|error| format!("{error:?}"))?;
    Ok(match reasoner.check_consistency() {
        Consistency::Consistent => "consistent",
        Consistency::Inconsistent => "inconsistent",
        Consistency::Unknown => "unknown",
    })
}

fn worker(engine: &str, path: &Path, reference_corpus: &Path) -> Result<&'static str, String> {
    match engine {
        "sroiq" => sroiq_verdict(path),
        "hermit" => {
            let facts = crate::hermit::HermitInvocation::detect(reference_corpus)
                .ok_or("hermit unavailable")?
                .classify_facts(path)
                .map_err(|error| error.to_string())?;
            Ok(match facts.consistency {
                CanonicalConsistency::Consistent => "consistent",
                CanonicalConsistency::Inconsistent => "inconsistent",
            })
        }
        "openllet" => {
            let facts = crate::openllet::OpenlletInvocation::detect(reference_corpus)
                .ok_or("openllet unavailable")?
                .with_timeout(Duration::from_secs(86_400))
                .classify_facts(path)
                .map_err(|error| error.to_string())?;
            Ok(match facts.consistency {
                CanonicalConsistency::Consistent => "consistent",
                CanonicalConsistency::Inconsistent => "inconsistent",
            })
        }
        "konclude" => Ok(
            if KoncludeInvocation::detect(reference_corpus)
                .ok_or("konclude unavailable")?
                .check_consistency(path)
                .map_err(|error| error.to_string())?
            {
                "consistent"
            } else {
                "inconsistent"
            },
        ),
        _ => Err(format!("unknown engine {engine:?}")),
    }
}

#[derive(Debug)]
struct Cli {
    manifest: PathBuf,
    engines: Vec<String>,
    required_engines: BTreeSet<String>,
    reference_corpus: PathBuf,
    timeout: Duration,
    artifacts: Option<PathBuf>,
    output: Option<PathBuf>,
    json_output: Option<PathBuf>,
    check: bool,
    require_frontier: bool,
}

impl Default for Cli {
    fn default() -> Self {
        Self {
            manifest: corpus_path("frontier/golden-closure-atlas/challenges.tsv"),
            engines: vec!["sroiq".into()],
            required_engines: BTreeSet::new(),
            reference_corpus: corpus_path(""),
            timeout: Duration::from_secs(30),
            artifacts: None,
            output: None,
            json_output: None,
            check: false,
            require_frontier: false,
        }
    }
}

fn positive(value: &str, option: &str) -> Result<u64, String> {
    value
        .parse::<u64>()
        .ok()
        .filter(|number| *number > 0)
        .ok_or_else(|| format!("{option} requires a positive integer"))
}

fn parse_cli(args: &[String]) -> Result<Cli, String> {
    let mut cli = Cli::default();
    let mut index = 0;
    while index < args.len() {
        let option = &args[index];
        index += 1;
        match option.as_str() {
            "--check" => cli.check = true,
            "--require-frontier" => {
                cli.require_frontier = true;
                cli.check = true;
            }
            _ => {
                let value = args
                    .get(index)
                    .ok_or_else(|| format!("{option} needs a value"))?;
                index += 1;
                match option.as_str() {
                    "--manifest" => cli.manifest = value.into(),
                    "--engines" => {
                        cli.engines = value.split(',').map(str::to_owned).collect();
                    }
                    "--require-engine" => {
                        cli.required_engines.insert(value.to_owned());
                        cli.check = true;
                    }
                    "--reference-corpus" => cli.reference_corpus = value.into(),
                    "--timeout" => cli.timeout = Duration::from_secs(positive(value, option)?),
                    "--artifacts" => cli.artifacts = Some(value.into()),
                    "--output" => cli.output = Some(value.into()),
                    "--json-output" => cli.json_output = Some(value.into()),
                    _ => return Err(format!("unknown option {option:?}")),
                }
            }
        }
    }
    for required in &cli.required_engines {
        if !cli.engines.contains(required) {
            cli.engines.push(required.clone());
        }
    }
    let mut seen = BTreeSet::new();
    for engine in &cli.engines {
        if !ENGINES.contains(&engine.as_str()) || !seen.insert(engine.clone()) {
            return Err(format!("invalid or duplicate engine {engine:?}"));
        }
    }
    if cli.engines.is_empty() {
        return Err("no engines selected".into());
    }
    Ok(cli)
}

fn engine_available(engine: &str, corpus: &Path) -> bool {
    match engine {
        "sroiq" => true,
        "hermit" => {
            crate::java::available() && crate::hermit::HermitInvocation::detect(corpus).is_some()
        }
        "openllet" => {
            crate::java::available()
                && crate::openllet::OpenlletInvocation::detect(corpus).is_some()
        }
        "konclude" => KoncludeInvocation::detect(corpus).is_some(),
        _ => false,
    }
}

fn identity_asset(path: &Path) -> Result<Value, String> {
    Ok(json!({
        "path": path,
        "sha256": digest(path)?,
    }))
}

fn jar_assets(directory: &Path) -> Result<Vec<Value>, String> {
    let mut paths = std::fs::read_dir(directory)
        .map_err(|error| format!("read {}: {error}", directory.display()))?
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "jar"))
        .collect::<Vec<_>>();
    paths.sort();
    paths
        .iter()
        .map(|path| identity_asset(path))
        .collect::<Result<Vec<_>, _>>()
}

fn engine_identity(
    engine: &str,
    corpus: &Path,
    benchmark_executable: &Path,
    is_available: bool,
) -> Result<Value, String> {
    let (runtime, mut assets) = match engine {
        "sroiq" => ("native worker", vec![identity_asset(benchmark_executable)?]),
        "konclude" => {
            let assets = KoncludeInvocation::detect(corpus)
                .map(|invocation| identity_asset(invocation.binary()))
                .transpose()?
                .into_iter()
                .collect();
            ("native process", assets)
        }
        "hermit" => {
            let mut assets = vec![identity_asset(&crate::java::tool("java"))?];
            if let Some(invocation) = crate::hermit::HermitInvocation::detect(corpus) {
                assets = jar_assets(&invocation.jar_dir)?;
                for path in [invocation.driver_source.clone(), invocation.driver_class()] {
                    if path.is_file() {
                        assets.push(identity_asset(&path)?);
                    }
                }
            }
            ("JVM process", assets)
        }
        "openllet" => {
            let directory = corpus.join(".openllet");
            let mut assets = if directory.is_dir() {
                jar_assets(&directory)?
            } else {
                Vec::new()
            };
            for path in [
                corpus.join("scripts/OpenlletDriver.java"),
                directory.join("OpenlletDriver.class"),
            ] {
                if path.is_file() {
                    assets.push(identity_asset(&path)?);
                }
            }
            assets.push(identity_asset(&crate::java::tool("java"))?);
            ("JVM process", assets)
        }
        _ => return Err(format!("unknown engine {engine:?}")),
    };
    assets.sort_by_key(|asset| {
        asset["path"]
            .as_str()
            .map(str::to_owned)
            .unwrap_or_default()
    });
    Ok(json!({
        "available": is_available,
        "runtime": runtime,
        "assets": assets,
    }))
}

#[derive(Clone, Debug)]
struct Cell {
    engine: String,
    status: String,
    actual: Option<String>,
    wall_ms: Option<f64>,
    peak_rss_bytes: Option<u64>,
    detail: String,
}

fn classify_cell(
    engine: &str,
    expected: Expected,
    measured: measure::Measured,
    stdout: &Path,
    stderr: &Path,
) -> Cell {
    let detail = std::fs::read_to_string(stderr).unwrap_or_default();
    if measured.timed_out {
        return Cell {
            engine: engine.into(),
            status: "timeout".into(),
            actual: None,
            wall_ms: Some(measured.wall.as_secs_f64() * 1000.0),
            peak_rss_bytes: Some(measured.peak_rss_bytes),
            detail,
        };
    }
    if !measured.status.success() {
        return Cell {
            engine: engine.into(),
            status: "error".into(),
            actual: None,
            wall_ms: Some(measured.wall.as_secs_f64() * 1000.0),
            peak_rss_bytes: Some(measured.peak_rss_bytes),
            detail,
        };
    }
    let actual = std::fs::read_to_string(stdout)
        .unwrap_or_default()
        .trim()
        .to_owned();
    let status = if actual == "unknown" {
        "unknown"
    } else if actual == expected.as_str() {
        "pass"
    } else if actual == "consistent" || actual == "inconsistent" {
        "wrong"
    } else {
        "error"
    };
    Cell {
        engine: engine.into(),
        status: status.into(),
        actual: Some(actual),
        wall_ms: Some(measured.wall.as_secs_f64() * 1000.0),
        peak_rss_bytes: Some(measured.peak_rss_bytes),
        detail,
    }
}

fn unavailable(engine: &str) -> Cell {
    Cell {
        engine: engine.into(),
        status: "unavailable".into(),
        actual: None,
        wall_ms: None,
        peak_rss_bytes: None,
        detail: "engine assets or runtime unavailable".into(),
    }
}

fn cell_json(cell: &Cell) -> Value {
    json!({
        "engine": cell.engine,
        "status": cell.status,
        "actual": cell.actual,
        "wall_ms": cell.wall_ms,
        "peak_rss_bytes": cell.peak_rss_bytes,
        "detail": cell.detail,
    })
}

fn write_output(path: Option<&PathBuf>, text: &str) -> Result<(), String> {
    match path {
        Some(path) => {
            std::fs::write(path, text).map_err(|error| format!("write {}: {error}", path.display()))
        }
        None => {
            print!("{text}");
            Ok(())
        }
    }
}

fn run(cli: &Cli) -> Result<bool, String> {
    let atlas = load_atlas(&cli.manifest)?;
    let manifest_sha256 = digest(&atlas.manifest_path)?;
    let executable = std::env::current_exe().map_err(|error| error.to_string())?;
    let executable_sha256 = digest(&executable)?;
    let temporary = cli.artifacts.is_none();
    let artifacts = cli.artifacts.clone().unwrap_or_else(|| {
        std::env::temp_dir().join(format!(
            "sroiq-frontier-atlas-{}-{}",
            std::process::id(),
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap_or_default()
                .as_nanos()
        ))
    });
    std::fs::create_dir_all(&artifacts)
        .map_err(|error| format!("create {}: {error}", artifacts.display()))?;

    let available = cli
        .engines
        .iter()
        .map(|engine| {
            (
                engine.clone(),
                engine_available(engine, &cli.reference_corpus),
            )
        })
        .collect::<BTreeMap<_, _>>();
    let mut markdown = String::from(
        "# Golden Closure Atlas\n\nEach row is one pinned consistency problem. `pass` means agreement with the published oracle. A `closure` row denies a consequence absent from the base ontology; discoveries are counted only when that engine also confirms the base is consistent. These finite checks do not establish general soundness or completeness.\n\n| Challenge | Tier | Expected | Family | Kind |",
    );
    for engine in &cli.engines {
        markdown.push_str(&format!(" {engine} |"));
    }
    markdown.push_str("\n|---|---|---|---|---|");
    for _ in &cli.engines {
        markdown.push_str("---:|");
    }
    markdown.push('\n');

    let mut rows = Vec::new();
    let mut counts: BTreeMap<String, BTreeMap<String, usize>> = BTreeMap::new();
    let mut discovered_closures: BTreeMap<String, usize> = BTreeMap::new();
    let mut engine_no_wrong = cli
        .engines
        .iter()
        .map(|engine| (engine.clone(), true))
        .collect::<BTreeMap<_, _>>();
    let mut engine_required_complete = engine_no_wrong.clone();
    let mut engine_frontier_complete = engine_no_wrong.clone();
    let mut engine_base_consistent = cli
        .engines
        .iter()
        .map(|engine| (engine.clone(), false))
        .collect::<BTreeMap<_, _>>();
    let mut required_complete = true;
    let mut frontier_complete = true;
    let mut sound = true;
    for challenge in &atlas.challenges {
        let source = materialize(&atlas.base_source, challenge.overlay.as_deref())?;
        let path = artifacts.join(format!("{}.ofn", challenge.id));
        std::fs::write(&path, source)
            .map_err(|error| format!("write {}: {error}", path.display()))?;
        let actual_hash = digest(&path)?;
        if actual_hash != challenge.sha256 {
            return Err(format!(
                "scenario {} SHA256 differs: expected {}, found {actual_hash}",
                challenge.id, challenge.sha256
            ));
        }
        // Fail input-wide before measuring any selected engine.
        let parsed = std::fs::read_to_string(&path)
            .map_err(|error| error.to_string())
            .and_then(|source| sroiq_io::ofn::parse(&source).map_err(|error| format!("{error:?}")));
        if let Err(error) = parsed {
            return Err(format!("scenario {} does not parse: {error}", challenge.id));
        }
        let mut cells = Vec::new();
        for engine in &cli.engines {
            let cell = if !available[engine] {
                unavailable(engine)
            } else {
                let stdout = artifacts.join(format!("{}-{engine}.stdout", challenge.id));
                let stderr = artifacts.join(format!("{}-{engine}.stderr", challenge.id));
                let measured = measure::measure_to_files(
                    Command::new(&executable)
                        .arg("--worker")
                        .arg(engine)
                        .arg(&path)
                        .arg(&cli.reference_corpus),
                    Some(cli.timeout),
                    &stdout,
                    &stderr,
                )
                .map_err(|error| format!("spawn {engine}: {error}"))?;
                classify_cell(engine, challenge.expected, measured, &stdout, &stderr)
            };
            *counts
                .entry(engine.clone())
                .or_default()
                .entry(cell.status.clone())
                .or_default() += 1;
            if challenge.kind == "closure" && cell.status == "pass" {
                *discovered_closures.entry(engine.clone()).or_default() += 1;
            }
            if challenge.kind == "base" {
                engine_base_consistent.insert(engine.clone(), cell.status == "pass");
            }
            if cell.status == "wrong" {
                sound = false;
                engine_no_wrong.insert(engine.clone(), false);
            }
            if challenge.tier == Tier::Required && cell.status != "pass" {
                required_complete = false;
                engine_required_complete.insert(engine.clone(), false);
            }
            if challenge.tier == Tier::Frontier && cell.status != "pass" {
                frontier_complete = false;
                engine_frontier_complete.insert(engine.clone(), false);
            }
            cells.push(cell);
        }
        markdown.push_str(&format!(
            "| {} | {} | {} | {} | {} |",
            challenge.id,
            challenge.tier.as_str(),
            challenge.expected.as_str(),
            challenge.family,
            challenge.kind
        ));
        for cell in &cells {
            let timing = cell
                .wall_ms
                .map(|milliseconds| format!(" {milliseconds:.2} ms"))
                .unwrap_or_default();
            markdown.push_str(&format!(" {}{} |", cell.status, timing));
        }
        markdown.push('\n');
        rows.push(json!({
            "id": challenge.id,
            "tier": challenge.tier.as_str(),
            "expected": challenge.expected.as_str(),
            "family": challenge.family,
            "kind": challenge.kind,
            "features": challenge.features,
            "scenario_sha256": challenge.sha256,
            "cells": cells.iter().map(cell_json).collect::<Vec<_>>(),
        }));
    }
    markdown.push_str("\n## Counts\n\n");
    for (engine, statuses) in &counts {
        markdown.push_str(&format!("- **{engine}:**"));
        for (status, count) in statuses {
            markdown.push_str(&format!(" {status}={count}"));
        }
        markdown.push('\n');
    }
    markdown.push_str("\n## Derived closure discoveries\n\n");
    let closure_total = atlas
        .challenges
        .iter()
        .filter(|challenge| challenge.kind == "closure")
        .count();
    for engine in &cli.engines {
        if engine_base_consistent[engine] {
            markdown.push_str(&format!(
                "- **{engine}:** {}/{} explicit closure denials refuted with consistent base\n",
                discovered_closures.get(engine).copied().unwrap_or(0),
                closure_total
            ));
        } else {
            discovered_closures.insert(engine.clone(), 0);
            markdown.push_str(&format!(
                "- **{engine}:** unavailable; base consistency was not established\n"
            ));
        }
    }
    markdown.push_str("\n## Engine gates\n\n");
    let mut engine_gates = BTreeMap::new();
    for engine in &cli.engines {
        let no_wrong_answers = engine_no_wrong[engine];
        let required_pass = engine_required_complete[engine];
        let frontier_pass = engine_frontier_complete[engine];
        let overall_pass =
            no_wrong_answers && required_pass && (!cli.require_frontier || frontier_pass);
        markdown.push_str(&format!(
            "- **{engine}:** no-wrong-answer={}, required={}, frontier={}, overall={}\n",
            if no_wrong_answers { "PASS" } else { "FAIL" },
            if required_pass { "PASS" } else { "FAIL" },
            if frontier_pass { "PASS" } else { "FAIL" },
            if overall_pass { "PASS" } else { "FAIL" },
        ));
        engine_gates.insert(
            engine.clone(),
            json!({
                "no_wrong_answers": no_wrong_answers,
                "required_complete": required_pass,
                "frontier_complete": frontier_pass,
                "overall_gate_pass": overall_pass,
                "base_consistent": engine_base_consistent[engine],
            }),
        );
    }
    let engine_identities = cli
        .engines
        .iter()
        .map(|engine| {
            engine_identity(
                engine,
                &cli.reference_corpus,
                &executable,
                available[engine],
            )
            .map(|identity| (engine.clone(), identity))
        })
        .collect::<Result<BTreeMap<_, _>, _>>()?;
    markdown.push_str("\n## Engine identity\n\n");
    for engine in &cli.engines {
        let identity = &engine_identities[engine];
        let asset_count = identity["assets"].as_array().map_or(0, Vec::len);
        markdown.push_str(&format!(
            "- **{engine}:** available={}, runtime={}, hashed assets={}\n",
            identity["available"], identity["runtime"], asset_count
        ));
    }
    let passes = sound && required_complete && (!cli.require_frontier || frontier_complete);
    markdown.push_str(&format!(
        "\nNo observed oracle disagreements: **{}**. Required scenarios complete: **{}**. Frontier scenarios complete: **{}** (required: **{}**). Overall gate: **{}**.\n",
        if sound { "PASS" } else { "FAIL" },
        if required_complete { "PASS" } else { "FAIL" },
        if frontier_complete { "PASS" } else { "FAIL" },
        cli.require_frontier,
        if passes { "PASS" } else { "FAIL" },
    ));
    write_output(cli.output.as_ref(), &markdown)?;
    if let Some(path) = &cli.json_output {
        let report = json!({
            "suite": "Golden Closure Atlas",
            "manifest": atlas.manifest_path,
            "manifest_sha256": manifest_sha256,
            "base": atlas.base_path,
            "base_sha256": atlas.base_sha256,
            "executable": executable,
            "executable_sha256": executable_sha256,
            "engines": engine_identities,
            "engine_gates": engine_gates,
            "reference_corpus": cli.reference_corpus,
            "timeout_seconds": cli.timeout.as_secs_f64(),
            "soundness_pass": sound,
            "required_complete": required_complete,
            "frontier_complete": frontier_complete,
            "overall_gate_pass": passes,
            "require_frontier": cli.require_frontier,
            "counts": counts,
            "closure_total": closure_total,
            "discovered_closures": discovered_closures,
            "rows": rows,
        });
        std::fs::write(
            path,
            serde_json::to_vec_pretty(&report).map_err(|error| error.to_string())?,
        )
        .map_err(|error| format!("write {}: {error}", path.display()))?;
    }
    if temporary {
        std::fs::remove_dir_all(&artifacts)
            .map_err(|error| format!("remove {}: {error}", artifacts.display()))?;
    }
    Ok(passes)
}

/// CLI entry point shared with the small binary wrapper.
pub fn main_entry(args: Vec<String>) -> ExitCode {
    if args.first().is_some_and(|argument| argument == "--worker") {
        return match args.as_slice() {
            [_, engine, path, reference_corpus] => {
                match worker(engine, Path::new(path), Path::new(reference_corpus)) {
                    Ok(verdict) => {
                        println!("{verdict}");
                        ExitCode::SUCCESS
                    }
                    Err(error) => {
                        eprintln!("{error}");
                        ExitCode::FAILURE
                    }
                }
            }
            _ => ExitCode::from(2),
        };
    }
    if args
        .iter()
        .any(|argument| argument == "--help" || argument == "-h")
    {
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
    match run(&cli) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) if cli.check => ExitCode::FAILURE,
        Ok(false) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn committed_atlas() -> Atlas {
        load_atlas(&corpus_path("frontier/golden-closure-atlas/challenges.tsv")).unwrap()
    }

    #[test]
    fn manifests_cannot_omit_or_constrain_the_consistent_base() {
        let hash = "0".repeat(64);
        let cases = [
            format!(
                "probe\trequired\tinconsistent\ttest\tclosure\tproof\tClassAssertion(owl:Nothing :a)\t{hash}"
            ),
            format!("baseline\trequired\tinconsistent\ttest\tbase\tall\t-\t{hash}"),
            format!(
                "baseline\trequired\tconsistent\ttest\tbase\tall\tClassAssertion(owl:Thing :a)\t{hash}"
            ),
        ];
        let path = std::env::temp_dir().join(format!(
            "sroiq-atlas-invalid-base-{}.tsv",
            std::process::id()
        ));
        for row in cases {
            std::fs::write(
                &path,
                format!("# base: unused.ofn\n# base-sha256: {hash}\n{row}\n"),
            )
            .unwrap();
            assert!(
                load_atlas(&path)
                    .unwrap_err()
                    .contains("consistent base challenge")
            );
        }
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn a_consistent_or_unmodified_scenario_is_not_a_closure_denial() {
        let hash = "0".repeat(64);
        let path = std::env::temp_dir().join(format!(
            "sroiq-atlas-invalid-closure-{}.tsv",
            std::process::id()
        ));
        for (expected, overlay) in [
            ("consistent", "-"),
            ("consistent", "ClassAssertion(owl:Thing :a)"),
            ("inconsistent", "-"),
            ("inconsistent", " "),
        ] {
            std::fs::write(&path, format!("# base: unused.ofn\n# base-sha256: {hash}\nbaseline\trequired\tconsistent\ttest\tbase\tall\t-\t{hash}\nprobe\trequired\t{expected}\ttest\tclosure\tproof\t{overlay}\t{hash}\n")).unwrap();
            assert!(load_atlas(&path).unwrap_err().contains("closure requires"));
        }
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn every_committed_scenario_is_pinned_parsable_and_feature_tagged() {
        let atlas = committed_atlas();
        assert!(atlas.challenges.len() >= 40);
        let mut features = BTreeSet::new();
        let mut closures = 0;
        for challenge in &atlas.challenges {
            features.extend(challenge.features.iter().map(String::as_str));
            let source = materialize(&atlas.base_source, challenge.overlay.as_deref()).unwrap();
            sroiq_io::ofn::parse(&source).unwrap();
            let path = std::env::temp_dir().join(format!(
                "sroiq-frontier-hash-{}-{}.ofn",
                std::process::id(),
                challenge.id
            ));
            std::fs::write(&path, &source).unwrap();
            assert_eq!(digest(&path).unwrap(), challenge.sha256, "{}", challenge.id);
            std::fs::remove_file(path).unwrap();
            if challenge.kind == "closure" {
                closures += 1;
                let overlay = challenge.overlay.as_deref().unwrap();
                assert!(
                    !atlas.base_source.contains(overlay),
                    "closure denial is already asserted: {}",
                    challenge.id
                );
            }
        }
        assert!(closures >= 20);
        for required in [
            "property-chain",
            "transitivity",
            "inverse",
            "has-self",
            "exact-cardinality",
            "object-key",
            "pattern",
            "rational",
            "bottom-object-property",
            "open-world",
        ] {
            assert!(features.contains(required), "missing feature {required}");
        }
    }

    #[test]
    fn required_atlas_matches_its_independent_boolean_oracle() {
        let atlas = committed_atlas();
        let mut required = 0;
        for challenge in &atlas.challenges {
            let source = materialize(&atlas.base_source, challenge.overlay.as_deref()).unwrap();
            let path = std::env::temp_dir().join(format!(
                "sroiq-frontier-test-{}-{}.ofn",
                std::process::id(),
                challenge.id
            ));
            std::fs::write(&path, source).unwrap();
            let actual = sroiq_verdict(&path).unwrap();
            std::fs::remove_file(path).unwrap();
            if challenge.tier == Tier::Required {
                required += 1;
                assert_eq!(actual, challenge.expected.as_str(), "{}", challenge.id);
            } else if actual != "unknown" {
                assert_eq!(actual, challenge.expected.as_str(), "{}", challenge.id);
            }
        }
        assert!(required >= 40);
    }
}
