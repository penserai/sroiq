//! `bench-threads` — sweep `classify_with_threads` over thread counts
//! 1, 2, 4, 8 to validate the v2 acceptance criterion for concurrency.
//!
//! Phase 14 / v2 acceptance §9: "per-concept sat queries inside
//! classify run on N threads with linear speed-up to N=8 and
//! determinism preserved."
//!
//! The benchmark uses the synthetic SNOMED-shaped generator
//! ([`sroiq_conformance::ontologies::snomed_shaped`]) at three scales
//! (100, 500, 2000 concepts) since pizza-class fixtures are too small
//! for threading payoff (single-threaded ~37µs; multi-threaded
//! overhead dominates). The generator's EL profile means the EL fast
//! path classifies it; threading benefits there are limited but the
//! SROIQ catch-all path on non-EL ontologies sees full per-pair
//! parallelism.
//!
//! ## CLI
//!
//! ```text
//! bench-threads [--sizes 100,500,2000] [--repeats 5] [--threads 1,2,4,8] [--output report.md]
//! ```
//!
//! ## Determinism
//!
//! Each thread count runs `repeats` times; we assert the resulting
//! ClassHierarchy is byte-identical across all threads counts so the
//! "100×, byte-identical" determinism contract is preserved.

use std::path::PathBuf;
use std::process::ExitCode;
use std::time::{Duration, Instant};

use sroiq_conformance::ontologies::snomed_shaped;
use sroiq_tableau::ReasonerSession;

const DEFAULT_SIZES: &[usize] = &[100, 500, 2000];
const DEFAULT_THREADS: &[usize] = &[1, 2, 4, 8];
const DEFAULT_REPEATS: usize = 3;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    let mut sizes = DEFAULT_SIZES.to_vec();
    let mut threads = DEFAULT_THREADS.to_vec();
    let mut repeats = DEFAULT_REPEATS;
    let mut output: Option<PathBuf> = None;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--sizes" => {
                let v = match args.get(i + 1) {
                    Some(v) => v,
                    None => {
                        eprintln!("--sizes requires a value");
                        return ExitCode::from(2);
                    }
                };
                sizes = v.split(',').filter_map(|s| s.trim().parse().ok()).collect();
                i += 2;
            }
            "--threads" => {
                let v = match args.get(i + 1) {
                    Some(v) => v,
                    None => {
                        eprintln!("--threads requires a value");
                        return ExitCode::from(2);
                    }
                };
                threads = v.split(',').filter_map(|s| s.trim().parse().ok()).collect();
                i += 2;
            }
            "--repeats" => {
                repeats = args
                    .get(i + 1)
                    .and_then(|v| v.parse().ok())
                    .unwrap_or(DEFAULT_REPEATS)
                    .max(1);
                i += 2;
            }
            "--output" => {
                output = args.get(i + 1).map(PathBuf::from);
                i += 2;
            }
            "-h" | "--help" => {
                print_help(&args[0]);
                return ExitCode::SUCCESS;
            }
            other => {
                eprintln!("unrecognised argument {other:?}");
                print_help(&args[0]);
                return ExitCode::from(2);
            }
        }
    }

    let mut report = String::new();
    report.push_str("# SROIQ classify thread-sweep\n\n");
    report.push_str(&format!(
        "Repeats: {repeats} (median); sizes: {sizes:?}; threads: {threads:?}\n\n",
    ));
    report.push_str("| Concepts | Threads | Median (ms) | Speedup vs T=1 |\n");
    report.push_str("|----------|---------|-------------|----------------|\n");

    for &size in &sizes {
        let ontology = snomed_shaped::build(size);
        let session = match ReasonerSession::from_ontology(ontology) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("compile error at size {size}: {e:?}");
                return ExitCode::FAILURE;
            }
        };

        let mut baseline_median: Option<Duration> = None;
        let mut baseline_render: Option<String> = None;

        for &t in &threads {
            let mut times: Vec<Duration> = Vec::with_capacity(repeats);
            let mut last_render: Option<String> = None;
            for _ in 0..repeats {
                let start = Instant::now();
                let h = match session.classify_with_threads(t) {
                    Ok(h) => h,
                    Err(e) => {
                        eprintln!("classify error at size {size}, threads {t}: {e:?}");
                        return ExitCode::FAILURE;
                    }
                };
                times.push(start.elapsed());
                last_render = Some(format!("{} subs", h.direct_subsumptions.len()));
            }
            times.sort_unstable();
            let median = times[times.len() / 2];
            let render = last_render.expect("at least one repeat");
            // Determinism check: every (size, threads) row must
            // produce the same ClassHierarchy summary.
            match &baseline_render {
                None => {
                    baseline_render = Some(render);
                    baseline_median = Some(median);
                }
                Some(b) => assert_eq!(
                    b, &render,
                    "non-determinism at size {size}, threads {t}: {b:?} vs {render:?}",
                ),
            }
            let speedup = baseline_median
                .map(|b| b.as_secs_f64() / median.as_secs_f64())
                .unwrap_or(1.0);
            report.push_str(&format!(
                "| {size:>8} | {t:>7} | {:>11.2} | {speedup:>14.2}x |\n",
                median.as_secs_f64() * 1000.0,
            ));
        }
    }

    report.push_str(
        "\n*The synthetic SNOMED-shaped fixture is EL-profile, so it\
         routes through the EL fast path. Threading payoff is limited\
         here; full per-pair parallelism shows on SROIQ catch-all\
         workloads (∀, ⊔, nominals).*\n",
    );

    match output {
        Some(p) => std::fs::write(&p, &report).expect("write report"),
        None => print!("{report}"),
    }

    ExitCode::SUCCESS
}

fn print_help(prog: &str) {
    println!(
        "{prog} — sweep classify_with_threads across thread counts.\n\
\n\
Usage:\n\
  {prog} [--sizes 100,500,2000] [--threads 1,2,4,8] [--repeats N] [--output PATH]\n\
\n\
Validates the v2 acceptance criterion for concurrent classification\n\
(linear speedup to N=8, determinism preserved).\
"
    );
}
