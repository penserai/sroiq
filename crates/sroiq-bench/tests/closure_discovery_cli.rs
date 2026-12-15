use serde_json::Value;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

const CHAIN: &str = "Prefix(:=<https://closure.example/>)\nOntology(SubClassOf(:A :B) SubClassOf(:B :C) ClassAssertion(:A :i))\n";
static NEXT: AtomicU64 = AtomicU64::new(0);

struct Temp(PathBuf);
impl Temp {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "sroiq-discovery-cli-test-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn run(&self, input: &str, args: &[&str]) -> (Output, Value) {
        let source = self.0.join("input.ofn");
        let json = self.0.join("report.json");
        std::fs::write(&source, input).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_discover-closures"))
            .arg(source)
            .args(args)
            .arg("--json-output")
            .arg(&json)
            .output()
            .unwrap();
        let report = std::fs::read(&json).unwrap_or_else(|error| {
            panic!(
                "missing report: {error}; stderr: {}",
                String::from_utf8_lossy(&output.stderr)
            )
        });
        (output, serde_json::from_slice(&report).unwrap())
    }
}

impl Drop for Temp {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn known_chain_exports_full_iris_replayed_source_support_and_identities() {
    let temp = Temp::new();
    let (output, report) = temp.run(
        CHAIN,
        &["--check", "--max-candidates", "100", "--max-results", "100"],
    );
    assert!(
        output.status.success(),
        "{report}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(report["passes"], true);
    assert_eq!(report["complete"], true);
    assert_eq!(report["base_consistency"], "consistent");
    assert_eq!(report["no_claim_of_full_logical_closure"], true);
    assert!(
        report["support_verification"]
            .as_str()
            .unwrap()
            .contains("not an independent proof kernel")
    );
    assert_eq!(report["provenance"]["source_axiom_count"], 3);
    assert_eq!(
        report["provenance"]["input_sha256"],
        "9229e8b6b0cc6565f3ad6384fa35ab0916976ecbb92692786f134d1bb2b71855"
    );
    for field in ["input_sha256", "worker_sha256"] {
        let digest = report["provenance"][field].as_str().unwrap();
        assert_eq!(digest.len(), 64);
        assert!(digest.bytes().all(|byte| byte.is_ascii_hexdigit()));
    }
    let closures = report["closures"].as_array().unwrap();
    assert_eq!(
        report["counts"]["accepted"].as_u64().unwrap() as usize,
        closures.len()
    );
    let subclass = closures
        .iter()
        .find(|row| {
            row["consequence"]["kind"] == "subclass"
                && row["consequence"]["sub"] == "https://closure.example/A"
                && row["consequence"]["sup"] == "https://closure.example/C"
        })
        .expect("transitive subclass closure");
    assert_eq!(subclass["support_axiom_ids"], serde_json::json!([0, 1]));
    let instance = closures
        .iter()
        .find(|row| {
            row["consequence"]["kind"] == "instance"
                && row["consequence"]["individual"] == "https://closure.example/i"
                && row["consequence"]["class"] == "https://closure.example/C"
        })
        .expect("derived instance closure");
    assert_eq!(instance["support_axiom_ids"], serde_json::json!([0, 1, 2]));
    for row in closures {
        assert_eq!(row["support_replay"], "verified");
        assert!(
            row["support_axiom_ids"]
                .as_array()
                .unwrap()
                .iter()
                .all(|id| id.as_u64().unwrap() < 3),
            "query assumptions must not be source evidence"
        );
    }
}

#[test]
fn rejected_base_cannot_export_explosive_closures() {
    for args in [vec![], vec!["--check"]] {
        let (output, report) = Temp::new().run(
            "Ontology(SubClassOf(<http://www.w3.org/2002/07/owl#Thing> <http://www.w3.org/2002/07/owl#Nothing>))",
            &args,
        );
        assert_eq!(output.status.code(), Some(1), "{report}");
        assert_eq!(report["status"], "base-rejected");
        assert_eq!(report["base_consistency"], "inconsistent");
        assert_eq!(report["passes"], false);
        assert_eq!(report["counts"]["accepted"], 0);
        assert!(report["closures"].as_array().unwrap().is_empty());
    }
}

#[test]
fn zero_phase_budgets_fail_check_without_claiming_completion() {
    for (flag, reason) in [
        ("--max-candidates", "candidate-limit"),
        ("--max-results", "result-limit"),
    ] {
        let (output, report) = Temp::new().run(CHAIN, &["--check", flag, "0"]);
        assert_eq!(output.status.code(), Some(1), "{report}");
        assert_eq!(report["complete"], false);
        assert_eq!(report["passes"], false);
        assert_eq!(report["counts"]["accepted"], 0);
        assert!(
            report["incomplete_reasons"]
                .as_array()
                .unwrap()
                .contains(&Value::from(reason)),
            "{report}"
        );
    }
    let (output, report) = Temp::new().run(CHAIN, &["--max-candidates", "0"]);
    assert!(
        output.status.success(),
        "explicit exploratory mode: {report}"
    );
    assert_eq!(report["passes"], false);
    assert_eq!(report["complete"], false);
}

#[test]
fn invalid_imported_and_unknown_inputs_fail_closed_with_visible_reports() {
    for (input, status) in [
        ("Ontology(SubClassOf(<urn:A> <urn:B>)", "input-error"),
        ("Ontology(UnsupportedLogicalAxiom(<urn:A>))", "input-error"),
        (
            "Ontology(Import(<https://invalid.example/missing.ofn>))",
            "input-error",
        ),
        (
            "Ontology(DataPropertyAssertion(<urn:p> <urn:i> \"7\"^^<http://www.w3.org/2001/XMLSchema#integer>) ClassAssertion(DataAllValuesFrom(<urn:p> <urn:unsupported>) <urn:i>))",
            "base-rejected",
        ),
    ] {
        let (output, report) = Temp::new().run(input, &[]);
        assert_eq!(output.status.code(), Some(1), "{input}: {report}");
        assert_eq!(report["status"], status);
        assert_eq!(report["passes"], false);
        assert_eq!(report["counts"]["accepted"], 0);
        assert!(report["closures"].as_array().unwrap().is_empty());
        if status == "base-rejected" {
            assert_eq!(report["base_consistency"], "unknown");
        }
    }
}

#[test]
fn malformed_cli_and_input_output_aliases_are_errors() {
    let temp = Temp::new();
    let input = temp.0.join("input.ofn");
    std::fs::write(&input, CHAIN).unwrap();
    for args in [
        vec!["--max-candidates", "-1"],
        vec!["--max-results"],
        vec!["--json-output", "--check"],
        vec!["--unknown"],
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_discover-closures"))
            .arg(&input)
            .args(args)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(2));
    }
    let output = Command::new(env!("CARGO_BIN_EXE_discover-closures"))
        .arg(&input)
        .arg("--json-output")
        .arg(&input)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert_eq!(std::fs::read_to_string(input).unwrap(), CHAIN);
}

#[cfg(unix)]
#[test]
fn hardlinked_report_path_cannot_overwrite_the_input_ontology() {
    use std::os::unix::fs::MetadataExt;

    let temp = Temp::new();
    let input = temp.0.join("input.ofn");
    let report = temp.0.join("report.json");
    std::fs::write(&input, CHAIN).unwrap();
    std::fs::hard_link(&input, &report).unwrap();
    assert_ne!(
        std::fs::canonicalize(&input).unwrap(),
        std::fs::canonicalize(&report).unwrap(),
        "hardlink identity is not canonical-path identity"
    );
    let before = std::fs::metadata(&input).unwrap();
    assert_eq!(before.ino(), std::fs::metadata(&report).unwrap().ino());

    let output = Command::new(env!("CARGO_BIN_EXE_discover-closures"))
        .arg(&input)
        .arg("--check")
        .arg("--json-output")
        .arg(&report)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&output.stderr).contains("must differ"));
    assert_eq!(std::fs::read_to_string(&input).unwrap(), CHAIN);
    assert_eq!(std::fs::read_to_string(&report).unwrap(), CHAIN);
    assert_eq!(std::fs::metadata(&input).unwrap().ino(), before.ino());
    assert_eq!(std::fs::metadata(&report).unwrap().ino(), before.ino());
}

#[test]
fn stdout_is_a_complete_machine_readable_report() {
    let temp = Temp::new();
    let input = temp.0.join("input.ofn");
    std::fs::write(&input, CHAIN).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_discover-closures"))
        .arg(input)
        .arg("--check")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["passes"], true);
}

#[test]
fn golden_atlas_discovers_exact_named_consequences_with_replayable_support() {
    // This oracle is derived from the explicit class hierarchy, the three
    // signal alternatives, four conjunctive definitions, and the named graph.
    // In particular mirror's sees edge entails Agent/Researcher, while record
    // gets Signal from the equivalent observes role's range. Neither selected
    // Theorist/Experimentalist branch nor anonymous witnesses are consequences.
    let (output, report) = Temp::new().run(
        include_str!("../../../corpus/frontier/golden-closure-atlas/ontology.ofn"),
        &[
            "--check",
            "--max-candidates",
            "4096",
            "--max-results",
            "256",
        ],
    );
    assert!(output.status.success(), "{}", report["counts"]);
    assert_eq!(report["passes"], true);
    assert_eq!(report["counts"]["replay_failures"], 0);
    assert_eq!(report["counts"]["unknown_candidates"], 0);
    assert_eq!(report["counts"]["unsatisfiable_antecedents"], 1);
    let iri = |name: &str| format!("urn:tessera:golden-closure:{name}");
    let mut expected = std::collections::BTreeSet::new();
    for (sub, supers) in [
        ("Instrument", "Entity"),
        ("Sensor", "Entity Artifact"),
        ("SignalKind", "Entity Signal"),
        ("Pulse", "Entity SignalKind"),
        ("Spectrum", "Entity SignalKind"),
        ("Trace", "Entity SignalKind"),
        ("ValuableSignal", "Entity"),
        ("Observer", "Entity"),
        ("Researcher", "Entity Agent"),
        ("BinaryObserver", "Entity Agent"),
        ("SelectiveObserver", "Entity Agent"),
        ("AnchorAware", "Entity Agent"),
        (
            "ClosureMiner",
            "Entity Agent Researcher SelectiveObserver AnchorAware",
        ),
        ("SelfCalibrating", "Entity Artifact Instrument Sensor"),
    ] {
        for sup in supers.split_whitespace() {
            expected.insert(("subclass".to_owned(), iri(sub), iri(sup)));
        }
    }
    for (individual, classes) in [
        (
            "ada",
            "Entity Researcher SelectiveObserver AnchorAware ClosureMiner",
        ),
        ("pulse1", "Entity Signal SignalKind"),
        ("pulse2", "Entity Signal SignalKind"),
        ("hypothesis1", "Entity"),
        ("record", "Entity Signal"),
        ("sensor1", "Entity Artifact Instrument SelfCalibrating"),
        ("anchor", "CanonicalAnchor"),
        ("mirror", "Entity Agent Researcher CanonicalAnchor"),
        ("instrument1", "Entity Artifact"),
        ("instrument2", "Entity Artifact"),
        ("cell0", "Entity"),
    ] {
        for class in classes.split_whitespace() {
            expected.insert(("instance".to_owned(), iri(individual), iri(class)));
        }
    }
    let actual: std::collections::BTreeSet<_> = report["closures"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| {
            assert_eq!(row["support_replay"], "verified");
            assert!(
                row["support_axiom_ids"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .all(|id| {
                        id.as_u64().unwrap()
                            < report["provenance"]["source_axiom_count"].as_u64().unwrap()
                    })
            );
            let q = &row["consequence"];
            let kind = q["kind"].as_str().unwrap();
            let (subject, object) = if kind == "subclass" {
                (&q["sub"], &q["sup"])
            } else {
                (&q["individual"], &q["class"])
            };
            (
                kind.to_owned(),
                subject.as_str().unwrap().to_owned(),
                object.as_str().unwrap().to_owned(),
            )
        })
        .collect();
    assert_eq!(expected.len(), 58);
    assert_eq!(actual, expected);
    assert_eq!(report["counts"]["accepted"], 58);
}
