//! `time-classify` — profile parse / compile / classify on a single
//! OFN file. Distinguishes which phase dominates so we know where
//! to optimise on real-world ontologies.

use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Instant;

use sroiq_io::ofn;
use sroiq_syntax::{Axiom, Ontology};
use sroiq_tableau::ReasonerSession;

fn main() -> ExitCode {
    // Surface the engine's `tracing` diagnostics (e.g. the classify step-1 /
    // step-2 timings and the ET probe count, target `sroiq::classify`) on
    // stderr when requested via `RUST_LOG` — quiet by default.
    let _ = tracing_subscriber::fmt()
        .with_env_filter(
            tracing_subscriber::EnvFilter::try_from_default_env()
                .unwrap_or_else(|_| tracing_subscriber::EnvFilter::new("warn")),
        )
        .with_writer(std::io::stderr)
        .try_init();

    let args: Vec<String> = std::env::args().collect();
    // Accept either:
    //   time-classify <ontology.ofn>
    //   time-classify <ontology.ofn> --iters N
    // The --iters flag re-runs `classify()` against the same compiled
    // session N times (useful for sampling-profiler runs that need a
    // longer steady-state window than a single classify provides).
    let path = match args.get(1) {
        Some(p) => PathBuf::from(p),
        None => {
            eprintln!(
                "usage: time-classify <ontology.ofn> [--iters N] [--drop-abox] [--drop-universals] [--drop-has-values] [--skip-projection-reports] [--consistency-only]"
            );
            return ExitCode::from(2);
        }
    };
    let mut iters: usize = 1;
    let mut drop_abox = false;
    let mut drop_universals = false;
    let mut drop_has_values = false;
    let mut skip_projection_reports = false;
    let mut consistency_only = false;
    let mut sound_report_only = false;
    let mut i = 2;
    while i < args.len() {
        if args[i] == "--iters" {
            iters = args
                .get(i + 1)
                .and_then(|v| v.parse().ok())
                .unwrap_or(1)
                .max(1);
            i += 2;
        } else if args[i] == "--drop-abox" {
            drop_abox = true;
            i += 1;
        } else if args[i] == "--drop-universals" {
            drop_universals = true;
            i += 1;
        } else if args[i] == "--drop-has-values" {
            drop_has_values = true;
            i += 1;
        } else if args[i] == "--skip-projection-reports" {
            skip_projection_reports = true;
            i += 1;
        } else if args[i] == "--consistency-only" {
            consistency_only = true;
            i += 1;
        } else if args[i] == "--sound-report-only" {
            sound_report_only = true;
            i += 1;
        } else {
            i += 1;
        }
    }

    eprintln!("reading {}...", path.display());
    let read_start = Instant::now();
    let file_len = match std::fs::metadata(&path) {
        Ok(m) => m.len() as usize,
        Err(e) => {
            eprintln!("read failed: {e}");
            return ExitCode::FAILURE;
        }
    };
    let mut head_buf = vec![0u8; 4096.min(file_len)];
    {
        use std::io::Read;
        let mut f = match std::fs::File::open(&path) {
            Ok(f) => f,
            Err(e) => {
                eprintln!("read failed: {e}");
                return ExitCode::FAILURE;
            }
        };
        if let Err(e) = f.read_exact(&mut head_buf) {
            eprintln!("read failed: {e}");
            return ExitCode::FAILURE;
        }
    }
    eprintln!(
        "read:     {:>10.2?} ({} bytes, streaming)",
        read_start.elapsed(),
        file_len
    );

    let parse_start = Instant::now();
    // Content-sniff the first 4 KiB so the harness streams OWL/XML or OFN
    // directly from disk via BufReader without holding a 550 MiB file in RAM.
    let head = String::from_utf8_lossy(&head_buf);
    let trimmed = head.trim_start_matches('\u{feff}').trim_start();
    let content_is_ofn = trimmed.starts_with("Prefix(") || trimmed.starts_with("Ontology(");
    let looks_owlxml = !content_is_ofn
        && (path
            .extension()
            .and_then(|e| e.to_str())
            .map(|e| matches!(e.to_ascii_lowercase().as_str(), "owl" | "xml" | "owx"))
            .unwrap_or(false)
            || trimmed.starts_with("<?xml")
            || trimmed.starts_with("<Ontology"));
    let use_parallel = std::env::var("SROIQ_SERIAL_PARSE").is_err()
        && (std::env::var("SROIQ_PARALLEL_PARSE").is_ok() || file_len >= 5 * 1024 * 1024);
    let reader = match std::fs::File::open(&path) {
        Ok(f) => std::io::BufReader::with_capacity(256 * 1024, f),
        Err(e) => {
            eprintln!("open failed: {e}");
            return ExitCode::FAILURE;
        }
    };
    let parse_result = if looks_owlxml {
        eprintln!("syntax:   OWL/XML (streaming)");
        sroiq_io::xml::parse_owlxml_reader(reader).map_err(|e| vec![format!("{e:?}")])
    } else if use_parallel {
        sroiq_io::parallel::parse_reader(reader)
            .map_err(|errs| errs.iter().map(|e| format!("{e:?}")).collect())
    } else {
        ofn::parse_reader(reader).map_err(|errs| errs.iter().map(|e| format!("{e:?}")).collect())
    };
    let mut ontology = match parse_result {
        Ok(o) => o,
        Err(errs) => {
            for e in errs.iter().take(5) {
                eprintln!("parse error: {e:?}");
            }
            return ExitCode::FAILURE;
        }
    };
    if drop_abox {
        let mut tbox = Ontology::with_interner(ontology.interner().clone());
        for (_, axiom) in ontology.axioms() {
            if !matches!(
                axiom,
                Axiom::ClassAssertion(..)
                    | Axiom::ObjectPropertyAssertion(..)
                    | Axiom::NegativeObjectPropertyAssertion(..)
                    | Axiom::SameIndividual(..)
                    | Axiom::DifferentIndividuals(..)
                    | Axiom::DataPropertyAssertion(..)
                    | Axiom::NegativeDataPropertyAssertion(..)
            ) {
                tbox.add_axiom(axiom.clone());
            }
        }
        eprintln!(
            "diagnostic: dropped {} ABox/equality axioms",
            ontology.len() - tbox.len()
        );
        ontology = tbox;
    }
    if drop_universals {
        let mut filtered = Ontology::with_interner(ontology.interner().clone());
        for (_, axiom) in ontology.axioms() {
            if !matches!(
                axiom,
                Axiom::SubClassOf(_, sroiq_syntax::Concept::Forall(_, _))
            ) {
                filtered.add_axiom(axiom.clone());
            }
        }
        eprintln!(
            "diagnostic: dropped {} top-level universal GCIs",
            ontology.len() - filtered.len()
        );
        ontology = filtered;
    }
    if drop_has_values {
        let mut filtered = Ontology::with_interner(ontology.interner().clone());
        for (_, axiom) in ontology.axioms() {
            if !matches!(
                axiom,
                Axiom::SubClassOf(
                    _,
                    sroiq_syntax::Concept::Exists(_, filler)
                ) if matches!(filler.as_ref(), sroiq_syntax::Concept::Nominal(_))
            ) {
                filtered.add_axiom(axiom.clone());
            }
        }
        eprintln!(
            "diagnostic: dropped {} top-level object has-value GCIs",
            ontology.len() - filtered.len()
        );
        ontology = filtered;
    }
    eprintln!(
        "parse:    {:>10.2?} ({} axioms, {} concepts)",
        parse_start.elapsed(),
        ontology.len(),
        ontology.interner().concept_count()
    );
    eprintln!(
        "algo:     {} (SROIQ-catch-all path)",
        std::env::var("SROIQ_CLASSIFY_ALGO").unwrap_or_else(|_| "et (default)".into())
    );
    let in_el = sroiq_tableau::profile::is_in_el(&ontology);
    let in_rl = sroiq_tableau::rl::classify_supported(&ontology);
    let in_ql = sroiq_tableau::ql::classify_supported(&ontology);
    let (in_shif, total_shif) = sroiq_tableau::shif::shif_horn_fraction(&ontology);
    eprintln!("profile:  EL={in_el} RL={in_rl} QL={in_ql} SHIF={in_shif}/{total_shif}");
    if sound_report_only {
        eprintln!(
            "shif-sound-projection-certificate: {:#?}",
            sroiq_tableau::shif::sound_projection_certificate_report(&ontology)
        );
        return ExitCode::SUCCESS;
    }
    if in_shif != total_shif && !skip_projection_reports {
        eprintln!(
            "shif-residue-shapes: {:?}",
            sroiq_tableau::shif::horn_residue_shape_counts(&ontology)
        );
        eprintln!(
            "shif-positive-nominal-projection: {:#?}",
            sroiq_tableau::shif::positive_nominal_projection_report(&ontology)
        );
        eprintln!(
            "shif-cardinality-projection: {:#?}",
            sroiq_tableau::shif::cardinality_projection_report(&ontology)
        );
        eprintln!(
            "shif-data-projection: {:#?}",
            sroiq_tableau::shif::data_projection_report(&ontology)
        );
        eprintln!(
            "shif-universal-witness-projection: {:#?}",
            sroiq_tableau::shif::universal_witness_projection_report(&ontology)
        );
        for example in sroiq_tableau::shif::unsatisfied_universal_witness_examples(&ontology, 32) {
            eprintln!("  unsatisfied universal witness: {example}");
        }
        eprintln!(
            "shif-sound-projection-certificate: {:#?}",
            sroiq_tableau::shif::sound_projection_certificate_report(&ontology)
        );
        for (shape, example) in sroiq_tableau::shif::horn_residue_shape_examples(&ontology) {
            eprintln!("  non-SHIF {shape}: {example}");
        }
    } else if in_shif != total_shif {
        eprintln!("shif-projection-reports: skipped by request");
    }
    if std::env::var("SROIQ_SHIF_ADMISSION").is_ok() {
        match sroiq_tableau::shif::coupling_admission_report(&ontology) {
            Ok(report) => {
                eprintln!("shif-admission: {report:#?}");
                let mut module_sizes = sroiq_tableau::shif::residue_taint_report(&ontology);
                if !module_sizes.is_empty() {
                    module_sizes.sort_unstable();
                    let percentile = |numerator: usize, denominator: usize| {
                        let index = (module_sizes.len() - 1) * numerator / denominator;
                        module_sizes[index]
                    };
                    eprintln!(
                        "shif-tainted-module-sizes: count={} min={} p50={} p95={} max={}",
                        module_sizes.len(),
                        module_sizes[0],
                        percentile(1, 2),
                        percentile(95, 100),
                        module_sizes[module_sizes.len() - 1]
                    );
                }
                if report
                    .taxonomy_inert_residue
                    .named_universal_source_active_axioms
                    != 0
                {
                    for example in
                        sroiq_tableau::shif::active_named_universal_residue_examples(&ontology, 16)
                    {
                        eprintln!("  active universal: {example}");
                    }
                }
            }
            Err(error) => eprintln!("shif-admission error: {error:?}"),
        }
    }
    if std::env::var("SROIQ_SHIF_INDEXED_TAINT").is_ok() {
        let started = Instant::now();
        let report = sroiq_tableau::shif::indexed_residue_taint_report(&ontology);
        eprintln!(
            "shif-indexed-taint: {report:#?} elapsed={:.3}s",
            started.elapsed().as_secs_f64()
        );
    }
    if std::env::var("SROIQ_SHIF_ROW_CERTIFICATES").is_ok() {
        let started = Instant::now();
        let report = sroiq_tableau::shif::indexed_residue_row_certificate_report(&ontology);
        eprintln!(
            "shif-row-certificates: {report:#?} elapsed={:.3}s",
            started.elapsed().as_secs_f64()
        );
    }
    if std::env::var("SROIQ_SHIF_INDEXED_INVERSE").is_ok() {
        let started = Instant::now();
        let report = sroiq_tableau::shif::indexed_inverse_context_report(&ontology);
        eprintln!(
            "shif-indexed-inverse: {report:#?} elapsed={:.3}s",
            started.elapsed().as_secs_f64()
        );
    }
    if std::env::var("SROIQ_SHIF_INVERSE_NEAR_MISSES").is_ok() {
        let started = Instant::now();
        let report = sroiq_tableau::shif::inverse_context_near_miss_report(&ontology);
        eprintln!(
            "shif-inverse-near-misses: {report:#?} elapsed={:.3}s",
            started.elapsed().as_secs_f64()
        );
    }
    if let Ok(directory) = std::env::var("SROIQ_SHIF_EXPORT_INVERSE_GROUPS") {
        let started = Instant::now();
        let groups =
            sroiq_tableau::shif::indexed_inverse_context_small_groups(&ontology, 256, 4_096);
        if let Err(error) = std::fs::create_dir_all(&directory) {
            eprintln!("shif-inverse-export create failed: {error}");
        } else {
            for (index, (concepts, group)) in groups.iter().enumerate() {
                let path = std::path::Path::new(&directory).join(format!("group-{index}.ofn"));
                match std::fs::write(&path, sroiq_io::emit::emit(group)) {
                    Ok(()) => eprintln!(
                        "shif-inverse-export: {} concepts={} axioms={} roots={concepts:?}",
                        path.display(),
                        concepts.len(),
                        group.len()
                    ),
                    Err(error) => eprintln!(
                        "shif-inverse-export write {} failed: {error}",
                        path.display()
                    ),
                }
            }
        }
        eprintln!(
            "shif-inverse-export: groups={} elapsed={:.3}s",
            groups.len(),
            started.elapsed().as_secs_f64()
        );
    }
    if let Ok(raw_deadline) = std::env::var("SROIQ_SHIF_GROUP_PROBE") {
        let deadline = raw_deadline.parse::<f64>().unwrap_or(10.0);
        let started = Instant::now();
        let report = sroiq_tableau::shif::indexed_residue_group_probe(&ontology, deadline);
        eprintln!(
            "shif-group-probe: {report:#?} elapsed={:.3}s",
            started.elapsed().as_secs_f64()
        );
    }
    if !in_el {
        // Surface the first few non-EL axioms so we know what's
        // pushing this ontology out of the EL fast path.
        let mut shown = 0;
        for (_aid, axiom) in ontology.axioms() {
            if !sroiq_tableau::profile::is_axiom_in_el(axiom) {
                eprintln!("  non-EL: {axiom:?}");
                shown += 1;
                if shown >= 5 {
                    break;
                }
            }
        }
    }
    if std::env::var("SROIQ_PROFILE_ONLY").is_ok() {
        eprintln!("profile-only: classification skipped");
        return ExitCode::SUCCESS;
    }

    // Force the full SROIQ engine (bypass the EL/RL/QL fast paths) so the
    // ET vs matrix step-2 algorithms can be compared head-to-head on the
    // SAME ontology. Algorithm chosen by SROIQ_CLASSIFY_ALGO (matrix | et).
    // This is how ET's probe-count win is demonstrated on a cheap-probe
    // TBox (where step 2 — not per-concept SAT — is the bottleneck); GALEN
    // is the opposite regime (per-probe SAT cost dominates, so parallelism
    // beats probe reduction).
    if std::env::var("SROIQ_FORCE_SROIQ").is_ok() {
        let algo = match std::env::var("SROIQ_CLASSIFY_ALGO").as_deref() {
            Ok(v)
                if matches!(
                    v.trim().to_ascii_lowercase().as_str(),
                    "et" | "enhanced-traversal" | "enhanced_traversal"
                ) =>
            {
                sroiq_tableau::ClassifyAlgo::EnhancedTraversal
            }
            _ => sroiq_tableau::ClassifyAlgo::Matrix,
        };
        eprintln!("force:    SROIQ engine, algo={algo:?}");
        let mut last_subs = 0;
        for iter in 0..iters {
            let classify_start = Instant::now();
            let h = match sroiq_tableau::classify_with_algo(&ontology, algo) {
                Ok(h) => h,
                Err(e) => {
                    eprintln!("classify error: {e:?}");
                    return ExitCode::FAILURE;
                }
            };
            last_subs = h.direct_subsumptions.len();
            eprintln!(
                "classify[{iter}]: {:>10.2?} ({} subsumptions)",
                classify_start.elapsed(),
                last_subs,
            );
        }
        eprintln!("---");
        eprintln!(
            "total:    {:>10.2?} ({} iters, {} subsumptions)",
            read_start.elapsed(),
            iters,
            last_subs,
        );
        return ExitCode::SUCCESS;
    }

    let compile_start = Instant::now();
    let session = match ReasonerSession::from_ontology(ontology) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("compile error: {e:?}");
            return ExitCode::FAILURE;
        }
    };
    eprintln!("compile:  {:>10.2?}", compile_start.elapsed());

    if consistency_only {
        let consistency_start = Instant::now();
        let report = session.check_consistency_report();
        let consistency = report.verdict;
        eprintln!(
            "consistency: {:>10.2?} ({consistency:?})",
            consistency_start.elapsed()
        );
        eprintln!("consistency-report: {report:#?}");
        let mut branching: Vec<_> = report
            .search_profile
            .branch_clause_firings
            .iter()
            .map(|(clause, count)| (*count, *clause))
            .collect();
        branching.sort_unstable_by(|left, right| right.cmp(left));
        for (count, clause) in branching.into_iter().take(24) {
            if let Some(compiled) = session.compiled().absorbed.get(clause as usize) {
                eprintln!("branch-clause[{clause}] firings={count}: {compiled:?}");
            }
        }
        return if consistency == sroiq_tableau::Consistency::Unknown {
            ExitCode::FAILURE
        } else {
            ExitCode::SUCCESS
        };
    }

    let mut last_subs = 0;
    let threads_env = std::env::var("CLASSIFY_THREADS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok());
    let relaxed_el = std::env::var("CLASSIFY_RELAXED_EL").is_ok();
    for iter in 0..iters {
        let classify_start = Instant::now();
        let h = if relaxed_el {
            match session.classify_relaxed_el() {
                Ok(h) => h,
                Err(e) => {
                    eprintln!("classify_relaxed_el error: {e:?}");
                    return ExitCode::FAILURE;
                }
            }
        } else {
            match threads_env {
                Some(n) if n > 0 => match session.classify_with_threads(n) {
                    Ok(h) => h,
                    Err(e) => {
                        eprintln!("classify error: {e:?}");
                        return ExitCode::FAILURE;
                    }
                },
                _ => match session.classify() {
                    Ok(h) => h,
                    Err(e) => {
                        eprintln!("classify error: {e:?}");
                        return ExitCode::FAILURE;
                    }
                },
            }
        };
        last_subs = h.direct_subsumptions.len();
        eprintln!(
            "classify[{iter}]: {:>10.2?} ({} subsumptions)",
            classify_start.elapsed(),
            last_subs,
        );
        if std::env::var("SROIQ_COUNTERMODEL_STATS").is_ok() {
            eprintln!("countermodel-stats: {:#?}", session.countermodel_stats());
        }
    }

    let total = read_start.elapsed();
    eprintln!("---");
    eprintln!("total:    {total:>10.2?} ({iters} iters, {last_subs} subsumptions)");

    ExitCode::SUCCESS
}
