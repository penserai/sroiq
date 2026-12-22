//! Compare SROIQ's taxonomy with explicitly selected external references.
//! `--check` fails on missing evidence, execution errors, or disagreements.
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::ExitCode;

use sroiq_bench::elk::ElkInvocation;
use sroiq_bench::hermit::HermitInvocation;
use sroiq_bench::konclude::KoncludeInvocation;
use sroiq_bench::openllet::OpenlletInvocation;
use sroiq_conformance::oracle::{self, ReasonerVerdict};
use sroiq_conformance::{corpus_path, ofn_path};
use sroiq_io::{ofn, xml};
use sroiq_syntax::Ontology;
use sroiq_tableau::{Consistency, ReasonerSession};

fn main() -> ExitCode {
    // Keep reference runs quiet by default, but allow the same targeted
    // `RUST_LOG` diagnostics as the standalone timing harness. This is useful
    // when a fail-closed fast path declines only on the import-merged source
    // exercised by the external comparison.
    let _ = tracing_subscriber::fmt()
        .with_env_filter(
            tracing_subscriber::EnvFilter::try_from_default_env()
                .unwrap_or_else(|_| tracing_subscriber::EnvFilter::new("warn")),
        )
        .with_writer(std::io::stderr)
        .try_init();
    let args: Vec<_> = std::env::args().skip(1).collect();
    match parse_cli(&args) {
        Ok(None) => {
            println!(
                "reasoner-agreement [--check] [--require-reference NAME] [--only-required-references] [--fixture NAME] [--ontology LABEL=PATH] [--openllet-timeout SECONDS] [--workers SPEC] [--output PATH] [--subject-shif-projection]\n\nReferences: hermit, openllet, konclude, elk (EL inputs only).\nRepeat --require-reference to require several engines, --fixture to select\nrepository inputs, or --ontology for arbitrary OFN/OWL/XML inputs. Openllet\nhas a 60-second deadline by default. --only-required-references skips detected\nengines not named by --require-reference. --check returns nonzero for any missing\nevidence, execution failure, or unresolved comparison. The comparison covers\nconsistency and the closed named-class taxonomy. --subject-shif-projection is\na sound-but-potentially-incomplete diagnostic and never changes production dispatch."
            );
            ExitCode::SUCCESS
        }
        Ok(Some(cli)) => match run(&cli) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        },
        Err(error) => {
            eprintln!("{error}");
            ExitCode::from(2)
        }
    }
}

#[derive(Debug, Default)]
struct Cli {
    workers: Option<String>,
    output: Option<PathBuf>,
    check: bool,
    required: BTreeSet<String>,
    fixtures: Vec<String>,
    ontologies: Vec<(String, PathBuf)>,
    openllet_timeout: Option<std::time::Duration>,
    subject_shif_projection: bool,
    only_required_references: bool,
}

fn parse_cli(args: &[String]) -> Result<Option<Cli>, String> {
    let mut cli = Cli::default();
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "-h" | "--help" => return Ok(None),
            "--check" => cli.check = true,
            "--subject-shif-projection" => cli.subject_shif_projection = true,
            "--only-required-references" => cli.only_required_references = true,
            "--fixture" => {
                cli.fixtures
                    .push(args.next().ok_or("--fixture needs a name")?.clone());
            }
            "--ontology" => {
                let value = args.next().ok_or("--ontology needs LABEL=PATH")?;
                let (label, path) = value.split_once('=').ok_or("--ontology needs LABEL=PATH")?;
                if label.is_empty() || path.is_empty() {
                    return Err("--ontology needs nonempty LABEL=PATH".into());
                }
                cli.ontologies.push((label.to_owned(), PathBuf::from(path)));
            }
            "--openllet-timeout" => {
                let seconds = args
                    .next()
                    .ok_or("--openllet-timeout needs seconds")?
                    .parse::<u64>()
                    .map_err(|_| "--openllet-timeout needs positive integer seconds")?;
                if seconds == 0 {
                    return Err("--openllet-timeout must be positive".into());
                }
                cli.openllet_timeout = Some(std::time::Duration::from_secs(seconds));
            }
            "--workers" => {
                cli.workers = Some(args.next().ok_or("--workers needs a value")?.clone())
            }
            "--output" => {
                cli.output = Some(PathBuf::from(args.next().ok_or("--output needs a path")?))
            }
            "--require-reference" => {
                let name = args
                    .next()
                    .ok_or("--require-reference needs a name")?
                    .to_ascii_lowercase();
                if !["hermit", "openllet", "konclude", "elk"].contains(&name.as_str()) {
                    return Err(format!("unknown external reference {name:?}"));
                }
                cli.required.insert(name);
                cli.check = true;
            }
            other => return Err(format!("unknown argument {other:?}")),
        }
    }
    Ok(Some(cli))
}

fn run(cli: &Cli) -> Result<(), String> {
    let corpus = corpus_path("");
    let hermit = HermitInvocation::detect(&corpus);
    let openllet = OpenlletInvocation::detect(&corpus).map(|engine| match cli.openllet_timeout {
        Some(timeout) => engine.with_timeout(timeout),
        None => engine,
    });
    let elk = ElkInvocation::detect(&corpus);
    let konclude = KoncludeInvocation::detect(&corpus).map(|k| match &cli.workers {
        Some(workers) => k.with_workers(workers.clone()),
        None => k,
    });
    let mut out = String::from(
        "SROIQ is the subject and never votes in the reference set. Agreement covers\nconsistency and the closed taxonomy, including equivalence and unsatisfiability.\nEvery reference disagreement requires adjudication.\n\n",
    );
    let mut failures = 0usize;
    let defaults = [
        "alc-toy",
        "existentials-toy",
        "pizza-toy",
        "pizza",
        "identity-collisions",
        "finite-data-functional",
        "finite-data-alias-exhaustion",
        "finite-data-backtracking",
        "finite-data-pigeonhole",
        "finite-data-key",
        "integer-large-alias",
        "integer-symbolic-backtracking",
        "integer-unbounded-hole",
        "integer-decimal-projection",
        "joint-integer-functional",
        "joint-integer-disjoint",
        "joint-integer-equality-chain",
        "joint-integer-max-one",
        "joint-integer-functional-disjoint",
        "joint-integer-negative",
        "integer-key-peer-class",
        "integer-key-mixed-unshared",
        "integer-key-mixed-shared",
        "integer-key-merged-data",
        "integer-witness-retry",
        "integer-witness-realization",
        "finite-key-named-rollback",
        "named-object-negative-merge",
        "named-data-negative-merge",
        "escaped-string-membership",
        "language-distinct-negative",
        "language-case-negative",
        "language-enumeration-clash",
        "language-minimum-alias",
        "language-finite-retry",
        "mixed-integer-functional",
        "mixed-integer-disjoint",
        "mixed-integer-finite-clash",
        "language-integer-negative",
        "language-integer-qualified",
        "language-integer-negative-clash",
        "fixed-mixed-capacity",
        "fixed-mixed-capacity-clash",
        "fixed-mixed-disjoint",
        "data-delta-domain",
        "negative-role-branch-retry",
        "negative-role-branch-clash",
        "identity-delta-chain",
        "bottom-data-assertion",
        "bottom-data-vacuous",
        "complex-key-complement",
        "complex-key-existential-named-equivalent",
        "complex-key-intersection-named-equivalent",
        "integer-matching-capacity",
        "backjump-obligations",
        "independent-owl2/clinical-triage-sroiq",
        "independent-owl2/grid-topology-nominals",
        "independent-owl2/supply-custody-datatypes",
        "independent-owl2/inconsistent-key-disjoint-sroiq",
        "independent-owl2/metrology-noninteger-bridges",
    ];
    // Diagnosed reference limitations remain in adjudicated conformance and
    // are directly reproducible with --fixture; strict comparison still
    // fails for them. See SYMBOLIC_INTEGERS_2026-09.md for the exact cases.
    let fixtures: Vec<&str> = if cli.fixtures.is_empty() && cli.ontologies.is_empty() {
        defaults.to_vec()
    } else {
        cli.fixtures.iter().map(String::as_str).collect()
    };
    let inputs = fixtures
        .into_iter()
        .map(|name| (name.to_owned(), ofn_path(name)))
        .chain(cli.ontologies.iter().cloned());
    for (name, path) in inputs {
        let loaded = load_ontology(&path).map_err(|error| format!("{name}: {error}"));
        let ontology = match loaded {
            Ok(ontology) => ontology,
            Err(error) => {
                out.push_str(&format!("> {name}: input failed: {error}\n\n"));
                failures += 1;
                continue;
            }
        };
        let subject = if cli.subject_shif_projection {
            let consistency = ReasonerSession::from_ontology(ontology.clone())
                .map(|session| session.check_consistency());
            let contextual_support_roots =
                std::env::var("SROIQ_SHIF_CONTEXTUAL_SUPPORT_ROOTS").ok();
            let contextual_roots = std::env::var("SROIQ_SHIF_CONTEXTUAL_ROOTS").ok();
            let repair_roots = std::env::var("SROIQ_SHIF_REPAIR_ROOTS").ok();
            let selected_roots = contextual_support_roots
                .as_ref()
                .or(contextual_roots.as_ref())
                .or(repair_roots.as_ref());
            let projection = if std::env::var("SROIQ_SHIF_CERTIFIED_ROWS").is_ok() {
                sroiq_tableau::shif::classify_horn_projection_certified_rows_diagnostic(&ontology)
            } else if std::env::var("SROIQ_SHIF_CARDINALITY_EQUALITIES").is_ok() {
                sroiq_tableau::shif::classify_horn_projection_cardinality_equalities_diagnostic(
                    &ontology,
                )
            } else if std::env::var("SROIQ_SHIF_PROBE_CONTEXTUAL").is_ok() {
                sroiq_tableau::shif::classify_horn_projection_probe_contextual_diagnostic(&ontology)
            } else if std::env::var("SROIQ_SHIF_AUTO_CONTEXTUAL").is_ok() {
                sroiq_tableau::shif::classify_horn_projection_auto_contextual_diagnostic(&ontology)
            } else {
                match selected_roots {
                    Some(raw) => {
                        let roots: Result<Vec<_>, String> = raw
                            .split(',')
                            .filter(|root| !root.is_empty())
                            .map(|root| {
                                ontology.interner().get_concept(root).ok_or_else(|| {
                                    format!("unknown projection repair root: {root}")
                                })
                            })
                            .collect();
                        match roots {
                        Ok(roots) if contextual_support_roots.is_some() => {
                            sroiq_tableau::shif::classify_horn_projection_contextual_support_diagnostic(
                                &ontology, &roots,
                            )
                        }
                        Ok(roots) if contextual_roots.is_some() => {
                            sroiq_tableau::shif::classify_horn_projection_contextual_rows_diagnostic(
                                &ontology, &roots,
                            )
                        }
                        Ok(roots) => sroiq_tableau::shif::classify_horn_projection_rows_diagnostic(
                            &ontology, &roots,
                        ),
                        Err(error) => Err(sroiq_tableau::ReasonerError::InvalidArgument(error)),
                    }
                    }
                    None => sroiq_tableau::shif::classify_horn_projection_diagnostic(&ontology),
                }
            };
            match (consistency, projection) {
                (Ok(Consistency::Consistent), Ok(hierarchy)) => {
                    let mut verdict = ReasonerVerdict::from_class_hierarchy(
                        "sroiq-shif-projection",
                        &hierarchy,
                        &ontology,
                    );
                    verdict.consistent = Some(true);
                    verdict
                }
                (Ok(Consistency::Inconsistent), _) => {
                    let mut verdict = ReasonerVerdict::new("sroiq-shif-projection");
                    verdict.consistent = Some(false);
                    verdict
                }
                (Ok(Consistency::Unknown), _) => {
                    out.push_str(&format!("> {name}: subject consistency unknown\n\n"));
                    failures += 1;
                    continue;
                }
                (Err(error), _) | (_, Err(error)) => {
                    out.push_str(&format!("> {name}: subject failed: {error:?}\n\n"));
                    failures += 1;
                    continue;
                }
            }
        } else {
            let session = match ReasonerSession::from_ontology(ontology.clone()) {
                Ok(session) => session,
                Err(error) => {
                    out.push_str(&format!("> {name}: subject failed: {error:?}\n\n"));
                    failures += 1;
                    continue;
                }
            };
            match session.check_consistency() {
                Consistency::Consistent => match session.classify() {
                    Ok(hierarchy) => {
                        let mut verdict =
                            ReasonerVerdict::from_class_hierarchy("sroiq", &hierarchy, &ontology);
                        verdict.consistent = Some(true);
                        verdict
                    }
                    Err(error) => {
                        out.push_str(&format!("> {name}: subject failed: {error:?}\n\n"));
                        failures += 1;
                        continue;
                    }
                },
                Consistency::Inconsistent => {
                    let mut verdict = ReasonerVerdict::new("sroiq");
                    verdict.consistent = Some(false);
                    verdict
                }
                Consistency::Unknown => {
                    out.push_str(&format!("> {name}: subject consistency unknown\n\n"));
                    failures += 1;
                    continue;
                }
            }
        };
        let mut references = Vec::new();
        let mut accept = |label: &str, result| match result {
            Ok(facts) => references.push(ReasonerVerdict::from_canonical_facts(label, &facts)),
            Err(error) => {
                out.push_str(&format!("> {name}: {label} execution failed: {error}\n\n"));
                failures += 1;
            }
        };
        let selected = |label: &str| !cli.only_required_references || cli.required.contains(label);
        if selected("hermit")
            && let Some(engine) = &hermit
        {
            accept("hermit", engine.classify_facts(&path));
        }
        if selected("openllet")
            && let Some(engine) = &openllet
        {
            accept("openllet", engine.classify_facts(&path));
        }
        if selected("konclude")
            && let Some(engine) = &konclude
        {
            accept("konclude", engine.classify_facts(&path));
        }
        // ELK is applicable only to the EL fragment. It must never vote on
        // full-DL inputs such as the Pizza fixture.
        if selected("elk")
            && let Some(engine) = &elk
            && sroiq_tableau::is_in_el(&ontology)
        {
            accept("elk", engine.classify_facts(&path));
        }
        for required in &cli.required {
            if !references.iter().any(|r| &r.reasoner == required) {
                out.push_str(&format!(
                    "> {name}: required reference {required} is unavailable or inapplicable.\n\n"
                ));
                failures += 1;
            }
        }
        match oracle::compare_with_references(&subject, &references) {
            Ok(mut report) => {
                report.adjudicate(&oracle::universal_superclass_certificates(&ontology));
                if let Some(certificate) = oracle::named_class_clash_certificate(&ontology) {
                    report.adjudicate_inconsistency(certificate);
                }
                if !report.passes() {
                    failures += 1;
                }
                out.push_str(&oracle::render_reference_comparison(&report, &name));
            }
            Err(error) => {
                out.push_str(&format!("> {name}: unverified: {error}\n\n"));
                failures += 1;
            }
        }
    }
    let out = format!(
        "# External reference agreement\n\nVerification: **{}** | Failed obligations: {failures}\n\n{out}",
        if failures == 0 { "PASS" } else { "FAIL" },
    );
    match &cli.output {
        Some(path) => {
            std::fs::write(path, &out).map_err(|e| format!("write {}: {e}", path.display()))?
        }
        None => print!("{out}"),
    }
    if cli.check && failures > 0 {
        Err(format!(
            "external verification failed: {failures} missing, failed, or unresolved obligations"
        ))
    } else {
        Ok(())
    }
}

fn load_ontology(path: &std::path::Path) -> Result<Ontology, String> {
    let text = std::fs::read_to_string(path)
        .map_err(|error| format!("read {}: {error}", path.display()))?;
    let extension_is_xml = path
        .extension()
        .and_then(|extension| extension.to_str())
        .is_some_and(|extension| {
            matches!(
                extension.to_ascii_lowercase().as_str(),
                "owl" | "owx" | "xml"
            )
        });
    let trimmed = text.trim_start();
    let content_is_ofn = trimmed.starts_with("Prefix(") || trimmed.starts_with("Ontology(");
    if !content_is_ofn
        && (extension_is_xml || trimmed.starts_with("<?xml") || trimmed.starts_with("<Ontology"))
    {
        xml::parse_owlxml(&text)
            .map_err(|error| format!("parse OWL/XML {}: {error:?}", path.display()))
    } else if text.len() >= 5 * 1024 * 1024 && std::env::var("SROIQ_SERIAL_PARSE").is_err() {
        sroiq_io::parallel::parse(&text)
            .map_err(|errors| format!("parse OFN {}: {errors:?}", path.display()))
    } else {
        ofn::parse(&text).map_err(|errors| format!("parse OFN {}: {errors:?}", path.display()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn required_engines_enable_strict_checks() {
        let cli = parse_cli(&[
            "--require-reference".into(),
            "hermit".into(),
            "--require-reference".into(),
            "openllet".into(),
        ])
        .unwrap()
        .unwrap();
        assert!(cli.check);
        assert_eq!(
            cli.required,
            BTreeSet::from(["hermit".into(), "openllet".into()])
        );
        assert!(parse_cli(&["--require-reference".into(), "sroiq".into()]).is_err());
        assert!(parse_cli(&["--require-reference".into()]).is_err());
    }

    #[test]
    fn selected_fixtures_and_reference_deadlines_are_explicit() {
        let cli = parse_cli(&[
            "--fixture".into(),
            "reference-diagnostics/integer-symbolic-cardinality-large".into(),
            "--openllet-timeout".into(),
            "1".into(),
        ])
        .unwrap()
        .unwrap();
        assert_eq!(
            cli.fixtures,
            ["reference-diagnostics/integer-symbolic-cardinality-large"]
        );
        assert_eq!(
            cli.openllet_timeout,
            Some(std::time::Duration::from_secs(1))
        );
        assert!(cli.ontologies.is_empty());
        for args in [
            vec!["--fixture"],
            vec!["--openllet-timeout"],
            vec!["--openllet-timeout", "0"],
            vec!["--openllet-timeout", "oops"],
        ] {
            assert!(parse_cli(&args.into_iter().map(str::to_string).collect::<Vec<_>>()).is_err());
        }
    }

    #[test]
    fn arbitrary_ontology_paths_require_a_nonempty_label() {
        let cli = parse_cli(&[
            "--ontology".into(),
            "ore-42=/tmp/ore 42.owl".into(),
            "--fixture".into(),
            "pizza".into(),
        ])
        .unwrap()
        .unwrap();
        assert_eq!(cli.fixtures, ["pizza"]);
        assert_eq!(
            cli.ontologies,
            [("ore-42".into(), PathBuf::from("/tmp/ore 42.owl"))]
        );
        for value in ["missing-separator", "=missing-label", "missing-path="] {
            assert!(parse_cli(&["--ontology".into(), value.into()]).is_err());
        }
    }

    #[test]
    fn functional_syntax_content_overrides_an_owl_extension() {
        let path = std::env::temp_dir().join(format!(
            "sroiq-reasoner-agreement-{}-{}.owl",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        std::fs::write(
            &path,
            "Prefix(:=<urn:test#>)\nOntology(<urn:test> SubClassOf(:A :B))\n",
        )
        .unwrap();
        let ontology = load_ontology(&path).unwrap();
        assert_eq!(ontology.len(), 1);
        std::fs::remove_file(path).unwrap();
    }
}
