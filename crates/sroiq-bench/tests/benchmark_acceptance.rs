use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT: AtomicU64 = AtomicU64::new(0);
struct Temp(PathBuf);
impl Temp {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "sroiq-acceptance-test-{}-{}",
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
fn benchmark() -> Command {
    Command::new(env!("CARGO_BIN_EXE_benchmark"))
}

#[test]
fn inconsistent_base_cannot_earn_closure_discovery_credit() {
    let temp = Temp::new();
    let base = "Ontology(SubClassOf(<http://www.w3.org/2002/07/owl#Thing> <http://www.w3.org/2002/07/owl#Nothing>))\n";
    let base_hash = "95fd5554c8b652b782149f6dac8fba64f81b756b55279166dbbe43a03c0b6732";
    let closure_hash = "1ba8f4b20985af76c24ccaf42bd51ca9969e632812ebef4b3461533da3d50534";
    std::fs::write(temp.0.join("base.ofn"), base).unwrap();
    let manifest = temp.0.join("challenges.tsv");
    std::fs::write(
        &manifest,
        format!(
            "# base: base.ofn\n# base-sha256: {base_hash}\nbaseline\trequired\tconsistent\ttest\tbase\tall\t-\t{base_hash}\nclosure\trequired\tinconsistent\ttest\tclosure\trefutation\tClassAssertion(ObjectComplementOf(<urn:C>) <urn:a>)\t{closure_hash}\n"
        ),
    )
    .unwrap();
    let json = temp.0.join("report.json");
    let output = Command::new(env!("CARGO_BIN_EXE_frontier-atlas"))
        .args(["--check", "--manifest"])
        .arg(manifest)
        .arg("--artifacts")
        .arg(temp.0.join("raw"))
        .arg("--json-output")
        .arg(&json)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1));
    let report: serde_json::Value = serde_json::from_slice(&std::fs::read(json).unwrap()).unwrap();
    assert_eq!(report["counts"]["sroiq"]["pass"], 1);
    assert_eq!(report["counts"]["sroiq"]["wrong"], 1);
    assert_eq!(report["engine_gates"]["sroiq"]["base_consistent"], false);
    assert_eq!(report["discovered_closures"]["sroiq"], 0);
    assert_eq!(report["overall_gate_pass"], false);
}

#[test]
fn missing_workload_fails_check_and_remains_in_machine_readable_coverage() {
    let temp = Temp::new();
    let json = temp.0.join("report.json");
    let output = benchmark()
        .args([
            "--check",
            "--reasoners",
            "sroiq,hermit",
            "--ontology",
            "missing=/definitely/missing.ofn",
            "--json-output",
        ])
        .arg(&json)
        .arg("--artifacts")
        .arg(temp.0.join("raw"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1));
    let report: serde_json::Value = serde_json::from_slice(&std::fs::read(json).unwrap()).unwrap();
    assert_eq!(report["passes"], false);
    assert_eq!(report["selected_workloads"], 1);
    assert_eq!(report["workloads"][0]["status"], "input-error");
}

#[test]
fn worker_emits_canonical_results_and_refuses_unknown() {
    let temp = Temp::new();
    let path = temp.0.join("ontology.ofn");
    std::fs::write(
        &path,
        "Ontology(SubClassOf(<urn:A> <urn:B>) ClassAssertion(<urn:A> <urn:i>))",
    )
    .unwrap();
    let output = benchmark()
        .args(["--worker", "sroiq"])
        .arg(&path)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let facts: sroiq_conformance::canonical::CanonicalFacts =
        String::from_utf8(output.stdout).unwrap().parse().unwrap();
    assert!(
        facts
            .subsumptions
            .contains(&("urn:A".into(), "urn:B".into()))
    );
    assert!(
        facts
            .realization
            .contains(&("urn:A".into(), "urn:i".into()))
    );
    std::fs::write(&path, "Ontology(DataPropertyAssertion(<urn:p> <urn:i> \"7\"^^<http://www.w3.org/2001/XMLSchema#integer>) ClassAssertion(DataAllValuesFrom(<urn:p> <urn:unsupported>) <urn:i>))").unwrap();
    let output = benchmark()
        .args(["--worker", "sroiq"])
        .arg(&path)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1));
    assert!(output.stdout.is_empty());
    assert!(String::from_utf8_lossy(&output.stderr).contains("IncompleteReasoning"));
}

#[test]
fn imports_fail_uniformly_before_any_selected_worker_runs() {
    for (extension, ontology) in [
        (
            "ofn",
            "Ontology(Import(<https://invalid.example/dependency.ofn>))",
        ),
        (
            "owx",
            "<Ontology xmlns=\"http://www.w3.org/2002/07/owl#\"><Import>https://invalid.example/dependency.owl</Import></Ontology>",
        ),
    ] {
        let temp = Temp::new();
        let path = temp.0.join(format!("input.{extension}"));
        std::fs::write(&path, ontology).unwrap();
        let json = temp.0.join("report.json");
        let artifacts = temp.0.join("raw");
        let output = benchmark()
            .args([
                "--check",
                "--reasoners",
                "sroiq,hermit,openllet,elk",
                "--ontology",
            ])
            .arg(format!("imports={}", path.display()))
            .arg("--json-output")
            .arg(&json)
            .arg("--artifacts")
            .arg(&artifacts)
            .output()
            .unwrap();
        assert_eq!(
            output.status.code(),
            Some(1),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let report: serde_json::Value =
            serde_json::from_slice(&std::fs::read(json).unwrap()).unwrap();
        assert_eq!(report["passes"], false);
        let workload = &report["workloads"][0];
        assert_eq!(workload["status"], "input-error");
        assert!(
            workload["details"]
                .as_str()
                .unwrap()
                .contains("unresolved imports"),
            "{workload}"
        );
        assert!(workload.get("cells").is_none());
        let retained: Vec<_> = std::fs::read_dir(artifacts)
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .collect();
        assert_eq!(retained.len(), 1); // only the input; no timed worker outputs
        assert_eq!(std::fs::read_to_string(&retained[0]).unwrap(), ontology);
    }
}

#[test]
fn successful_samples_record_the_pinned_worker_input() {
    let temp = Temp::new();
    let path = temp.0.join("input.ofn");
    let ontology = "Ontology(SubClassOf(<urn:A> <urn:B>) ClassAssertion(<urn:A> <urn:i>))";
    std::fs::write(&path, ontology).unwrap();
    let json = temp.0.join("report.json");
    let output = benchmark()
        .args(["--reasoners", "sroiq", "--repeats", "1", "--ontology"])
        .arg(format!("snapshot={}", path.display()))
        .arg("--json-output")
        .arg(&json)
        .arg("--artifacts")
        .arg(temp.0.join("raw"))
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report: serde_json::Value = serde_json::from_slice(&std::fs::read(json).unwrap()).unwrap();
    let workload = &report["workloads"][0];
    assert_eq!(workload["path"], path.to_str().unwrap());
    let snapshot = PathBuf::from(workload["snapshot_path"].as_str().unwrap());
    assert_ne!(snapshot, path);
    assert_eq!(std::fs::read_to_string(snapshot).unwrap(), ontology);
    assert_eq!(workload["sha256"].as_str().unwrap().len(), 64);
    assert_eq!(
        report["metadata"]["benchmark_sha256"]
            .as_str()
            .unwrap()
            .len(),
        64
    );
    assert_eq!(workload["cells"][0]["samples"].as_array().unwrap().len(), 2);
    assert_eq!(workload["cells"][0]["status"], "unverified");
    assert_eq!(workload["cells"][0]["qualified_performance"], false);
}
