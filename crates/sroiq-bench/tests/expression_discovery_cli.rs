use serde_json::Value;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

const SOURCE: &str = "Ontology(SubClassOf(<urn:A> ObjectSomeValuesFrom(<urn:r> <urn:B>)) SubClassOf(<urn:B> <urn:C>) ClassAssertion(<urn:A> <urn:a>))";
static NEXT: AtomicU64 = AtomicU64::new(0);
struct Temp(PathBuf);
impl Temp {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "sroiq-expression-cli-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir(&path).unwrap();
        Self(path)
    }
    fn write(&self, name: &str, text: &str) -> PathBuf {
        let path = self.0.join(name);
        std::fs::write(&path, text).unwrap();
        path
    }
    fn command(&self, input: &str, args: &[&str]) -> Output {
        let path = self.write("source.ofn", input);
        Command::new(env!("CARGO_BIN_EXE_discover-expressions"))
            .arg(path)
            .args(args)
            .output()
            .unwrap()
    }
    fn run(&self, input: &str, args: &[&str]) -> (Output, Value) {
        let output = self.command(input, args);
        let value = serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
            panic!(
                "{error}; stdout {}; stderr {}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            )
        });
        (output, value)
    }
}
impl Drop for Temp {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn stdout_exports_structured_expressions_and_only_original_supports() {
    let (output, report) = Temp::new().run(SOURCE, &["--check"]);
    assert!(output.status.success(), "{report}");
    assert_eq!(report["passes"], true);
    assert_eq!(report["provenance"]["source_axiom_count"], 3);
    for field in ["input_sha256", "worker_sha256"] {
        assert_eq!(report["provenance"][field].as_str().unwrap().len(), 64);
    }
    let closures = report["closures"].as_array().unwrap();
    assert!(!closures.is_empty(), "{report}");
    for row in closures {
        assert_eq!(row["support_replay"], "verified");
        assert!(
            row["support_axiom_ids"]
                .as_array()
                .unwrap()
                .iter()
                .all(|id| id.as_u64().unwrap() < 3)
        );
    }
    assert_eq!(report["counts"]["unknown_candidates"], 0);
    assert_eq!(report["counts"]["replay_failures"], 0);
}

#[test]
fn call_budget_is_visible_and_check_rejects_truncation() {
    for check in [false, true] {
        let args = if check {
            vec!["--max-reasoner-calls", "0", "--check"]
        } else {
            vec!["--max-reasoner-calls", "0"]
        };
        let (output, report) = Temp::new().run(SOURCE, &args);
        assert_eq!(output.status.success(), !check, "{report}");
        assert_eq!(report["complete"], false);
        assert_eq!(report["counts"]["reasoner_calls"], 0);
        assert_eq!(report["counts"]["accepted"], 0);
        assert!(
            report["incomplete_reasons"]
                .as_array()
                .unwrap()
                .contains(&Value::from("reasoner-call-limit"))
        );
    }
}

#[test]
fn separate_workload_names_are_remapped_and_never_become_premises() {
    let temp = Temp::new();
    let workload = temp.write(
        "workload.ofn",
        "Ontology(SubClassOf(<urn:C> ObjectSomeValuesFrom(<urn:r> <urn:B>)) SubClassOf(<urn:A> ObjectSomeValuesFrom(<urn:r> <urn:B>)))",
    );
    let (output, report) = temp.run(
        SOURCE,
        &["--workload", workload.to_str().unwrap(), "--check"],
    );
    assert!(output.status.success(), "{report}");
    assert_eq!(report["provenance"]["source_axiom_count"], 3);
    assert_eq!(report["workload_query_count"], 2);
    assert_eq!(
        report["provenance"]["workload_sha256"]
            .as_str()
            .unwrap()
            .len(),
        64
    );
    let bad = temp.write("unknown.ofn", "Ontology(SubClassOf(<urn:unknown> <urn:A>))");
    let (output, report) = temp.run(SOURCE, &["--workload", bad.to_str().unwrap()]);
    assert_eq!(output.status.code(), Some(1));
    assert!(
        report["error"]
            .as_str()
            .unwrap()
            .contains("outside source signature")
    );
    assert_eq!(report["counts"]["accepted"], 0);
}

#[test]
fn invalid_and_inconsistent_inputs_never_export_discoveries() {
    for input in [
        "Ontology(",
        "Ontology(Import(<urn:unresolved>))",
        "Ontology(SubClassOf(<http://www.w3.org/2002/07/owl#Thing> <http://www.w3.org/2002/07/owl#Nothing>))",
    ] {
        let (output, report) = Temp::new().run(input, &[]);
        assert_eq!(output.status.code(), Some(1), "{report}");
        assert_eq!(report["passes"], false);
        assert_eq!(report["counts"]["accepted"], 0);
        assert!(report["closures"].as_array().unwrap().is_empty());
    }
}

#[test]
fn serialized_byte_budget_never_writes_partial_json_or_definitions() {
    let (output, report) = Temp::new().run(SOURCE, &["--max-output-bytes", "1024"]);
    assert_eq!(output.status.code(), Some(1));
    assert!(output.stdout.len() <= 1024);
    assert_eq!(report["status"], "output-limit");
    assert_eq!(report["counts"]["accepted"], 0);
    assert!(report["closures"].as_array().unwrap().is_empty());
}

#[test]
fn both_inputs_and_each_output_are_protected_from_aliasing() {
    let temp = Temp::new();
    let source = temp.write("source.ofn", SOURCE);
    let workload = temp.write("workload.ofn", "Ontology()");
    for output_path in [&source, &workload] {
        let output = Command::new(env!("CARGO_BIN_EXE_discover-expressions"))
            .arg(&source)
            .arg("--workload")
            .arg(&workload)
            .arg("--json-output")
            .arg(output_path)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(2));
    }
    let target = temp.0.join("new-output");
    let output = Command::new(env!("CARGO_BIN_EXE_discover-expressions"))
        .arg(&source)
        .arg("--workload")
        .arg(&workload)
        .arg("--json-output")
        .arg(&target)
        .arg("--definitions-output")
        .arg(&target)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(!target.exists());
    assert_eq!(std::fs::read_to_string(source).unwrap(), SOURCE);
    assert_eq!(std::fs::read_to_string(workload).unwrap(), "Ontology()");
}

#[cfg(unix)]
#[test]
fn workload_hardlink_cannot_be_used_as_a_definition_output() {
    let temp = Temp::new();
    let source = temp.write("source.ofn", SOURCE);
    let workload = temp.write("workload.ofn", "Ontology()");
    let output_path = temp.0.join("definitions.ofn");
    std::fs::hard_link(&workload, &output_path).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_discover-expressions"))
        .arg(source)
        .arg("--workload")
        .arg(&workload)
        .arg("--definitions-output")
        .arg(output_path)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert_eq!(std::fs::read_to_string(workload).unwrap(), "Ontology()");
}

#[test]
fn malformed_options_fail_before_reasoning() {
    for args in [
        vec!["--max-results", "-1"],
        vec!["--max-output-bytes", "1"],
        vec!["--max-candidates"],
        vec!["--definitions-output", "unused.ofn"],
        vec!["--no-such-option"],
    ] {
        assert_eq!(Temp::new().command(SOURCE, &args).status.code(), Some(2));
    }
}

#[test]
fn lens_exports_separate_conservative_definitions_for_a_frozen_workload() {
    let temp = Temp::new();
    let input = include_str!("../../../corpus/frontier/shared-witness-lens/ontology.ofn");
    let workload_text = include_str!("../../../corpus/frontier/shared-witness-lens/workload.ofn");
    let workload = temp.write("lens-workload.ofn", workload_text);
    let definitions = temp.0.join("definitions.ofn");
    let (output, report) = temp.run(
        input,
        &[
            "--workload",
            workload.to_str().unwrap(),
            "--definitions-output",
            definitions.to_str().unwrap(),
            "--max-features-per-context",
            "128",
            "--max-results",
            "512",
            "--max-candidates",
            "8192",
            "--max-reasoner-calls",
            "8192",
            "--check",
        ],
    );
    assert!(
        output.status.success(),
        "{report}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        report["provenance"]["input_sha256"],
        "563e59bd23cc420887cdf4aef9e78793c86ed50d72c9c6b0564544fe73f4966a"
    );
    assert_eq!(
        report["provenance"]["workload_sha256"],
        "3a845c4964b25990cacc1a543e9a910f03718c4a1e176d26cd4d26127958a34b"
    );
    let selected = report["definitions"].as_array().unwrap();
    assert!(!selected.is_empty(), "{report}");
    for definition in selected {
        assert!(definition["certified_contexts"].as_u64().unwrap() >= 2);
        assert!(definition["contexts"].as_u64().unwrap() >= 2);
        assert!(definition["ast_storage_gain"].as_u64().unwrap() > 0);
    }
    let artifact = std::fs::read_to_string(definitions).unwrap();
    let parsed = sroiq_io::ofn::parse(&artifact).unwrap();
    assert_eq!(parsed.len(), selected.len());
    assert!(
        parsed
            .axioms()
            .all(|(_, axiom)| matches!(axiom, sroiq_syntax::Axiom::EquivalentClasses(_)))
    );
    assert_eq!(
        std::fs::read_to_string(temp.0.join("source.ofn")).unwrap(),
        input
    );
    assert_eq!(std::fs::read_to_string(workload).unwrap(), workload_text);
}

#[test]
fn fresh_definition_names_reserve_unused_source_and_workload_declarations() {
    let input = include_str!("../../../corpus/frontier/shared-witness-lens/ontology.ofn");
    let workload = include_str!("../../../corpus/frontier/shared-witness-lens/workload.ofn");
    let declarations = "Declaration(Datatype(n:1)) Declaration(DataProperty(n:2)) Declaration(AnnotationProperty(<urn:sroiq:discovered:expression:3>))";
    for reserve_in_source in [true, false] {
        let temp = Temp::new();
        let add = |text: &str| {
            format!(
                "Prefix(n:=<urn:sroiq:discovered:expression:>)\n{}",
                text.replacen("Ontology(", &format!("Ontology({declarations}\n"), 1)
            )
        };
        let source = if reserve_in_source {
            add(input)
        } else {
            input.to_owned()
        };
        let queries = if reserve_in_source {
            workload.to_owned()
        } else {
            add(workload)
        };
        let path = temp.write("queries.ofn", &queries);
        let (output, report) = temp.run(
            &source,
            &[
                "--workload",
                path.to_str().unwrap(),
                "--max-features-per-context",
                "128",
                "--max-results",
                "512",
                "--max-candidates",
                "8192",
                "--max-reasoner-calls",
                "8192",
                "--check",
            ],
        );
        assert!(output.status.success(), "{report}");
        assert_eq!(report["provenance"]["source_axiom_count"], 12);
        let definitions = report["definitions"].as_array().unwrap();
        assert_eq!(definitions.len(), 1);
        assert_eq!(
            definitions[0]["name_iri"],
            "urn:sroiq:discovered:expression:4"
        );
        assert_eq!(definitions[0]["ast_storage_gain"], 33);
    }
}

#[test]
fn cli_retain_onto_rebinds_surviving_closures_and_invalidates_deleted_supports() {
    let temp = Temp::new();
    let target = temp.write(
        "target.ofn",
        "Ontology(SubClassOf(<urn:A> ObjectSomeValuesFrom(<urn:r> <urn:B>)) ClassAssertion(<urn:A> <urn:a>) Declaration(Class(<urn:C>)))",
    );
    let (output, report) = temp.run(
        SOURCE,
        &["--retain-onto", target.to_str().unwrap(), "--check"],
    );
    assert!(output.status.success(), "{report}");
    assert_eq!(report["retention"]["complete"], true);
    assert!(
        report["retention"]["invalidated_missing_support"]
            .as_u64()
            .unwrap()
            > 0,
        "{report}"
    );
    assert!(
        report["retention"]["retained_closures_count"]
            .as_u64()
            .unwrap()
            > 0,
        "{report}"
    );
}
