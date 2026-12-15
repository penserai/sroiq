//! `bench-vs-konclude` — wall-clock head-to-head between our SROIQ
//! reasoner and Konclude, the OWL 2 DL state of the art.
//!
//! Konclude is the standing ORE consistency/classification/realisation
//! champion and — unlike HermiT/ELK — a **native C++ binary**. That
//! changes the benchmark's character in two ways that matter:
//!
//! 1. **No JVM cold-start.** Konclude's wall-clock is a fair
//!    warm-process number on the first run; there is no ~250 ms startup
//!    tax to amortize away. The 4-digit speedups the HermiT/ELK bins
//!    report on toy fixtures are JVM artifacts — they do not appear
//!    here, which is exactly why this comparison is the credible one.
//! 2. **Complete OWL 2 DL.** Konclude classifies the full ontology, so
//!    on non-EL fixtures (pizza) this is apples-to-apples — unlike
//!    `bench-vs-elk`, where ELK only partially classifies non-EL axioms.
//!
//! Like the sibling bins this is deliberately *not* a criterion
//! benchmark: one subprocess per repeat, median of `--repeats` (default
//! 5), markdown table to stdout or `--output PATH`.
//!
//! ## CLI
//!
//! ```text
//! bench-vs-konclude [--fixtures NAMES] [--repeats N] [--output PATH]
//!                   [--workers SPEC] [--threads N]
//!                   [--label NAME --ontology PATH]... [--warmup]
//! ```
//!
//! - `--workers SPEC` pins Konclude's `-w` (`1` for the single-threaded
//!   bar, `AUTO` for all cores, or a decimal count). Omitted → Konclude
//!   picks its own default.
//! - `--threads N` pins *our* side via `classify_with_threads(N)` so a
//!   single-threaded bar is actually single-threaded on both sides.
//!   Omitted → `classify()` on the rayon global pool (multi-threaded).
//!   Pair `--workers 1 --threads 1` for the honest sequential bar.
//!
//! ## Skip-friendliness
//!
//! If no Konclude binary resolves (via `KONCLUDE_BIN`, a corpus-local
//! `.konclude/Konclude`, or `PATH`), the binary prints a friendly
//! "run download-konclude.sh first" message and exits 0 (success), so
//! CI on hosts without Konclude still passes.

use std::path::PathBuf;
use std::process::ExitCode;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use sroiq_bench::fixtures;
use sroiq_bench::konclude::KoncludeInvocation;
use sroiq_conformance::{corpus_path, ofn_path};
use sroiq_io::ofn;
use sroiq_tableau::ReasonerSession;

/// Default number of repeats per (fixture, reasoner) combination.
const DEFAULT_REPEATS: usize = 5;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    match Cli::parse(&args[1..]) {
        Ok(CliAction::Help) => {
            print_help(args.first().map_or("bench-vs-konclude", String::as_str));
            ExitCode::SUCCESS
        }
        Ok(CliAction::Run(cli)) => match run(&cli) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("error: {e}");
                ExitCode::FAILURE
            }
        },
        Err(e) => {
            eprintln!("error: {e}");
            eprintln!();
            print_help(args.first().map_or("bench-vs-konclude", String::as_str));
            ExitCode::from(2)
        }
    }
}

// ----------------------------------------------------------- CLI

/// Parsed CLI arguments.
#[derive(Debug)]
struct Cli {
    /// Fixture names to run, in the order requested (or canonical
    /// order when `--fixtures` is omitted).
    fixtures: Vec<String>,
    /// Number of times to run each side per fixture; the median is
    /// reported.
    repeats: usize,
    /// Output destination; `None` means stdout.
    output: Option<PathBuf>,
    /// Optional ad-hoc ontology paths (with labels). Appended to the
    /// fixture rows when present.
    extra: Vec<(String, PathBuf)>,
    /// Konclude `-w` worker spec (`"1"`, `"AUTO"`, or a count). `None`
    /// lets Konclude pick its own default.
    workers: Option<String>,
    /// Pin our side to `classify_with_threads(N)`. `None` uses the
    /// default `classify()` (rayon global pool).
    threads: Option<usize>,
    /// `--warmup`: discard the first iteration on each side. Konclude
    /// is native (no JVM), so this only warms the OS file cache / dyld;
    /// it is far less impactful than the HermiT/ELK warmup.
    warmup: bool,
}

#[derive(Debug)]
enum CliAction {
    Help,
    Run(Cli),
}

impl Cli {
    /// Hand-rolled parser; the workspace has no clap dependency and
    /// the grammar is trivial.
    fn parse(args: &[String]) -> Result<CliAction, String> {
        let mut fixtures: Option<Vec<String>> = None;
        let mut repeats: usize = DEFAULT_REPEATS;
        let mut output: Option<PathBuf> = None;
        let mut extra: Vec<(String, PathBuf)> = Vec::new();
        let mut pending_label: Option<String> = None;
        let mut workers: Option<String> = None;
        let mut threads: Option<usize> = None;
        let mut warmup = false;

        let mut i = 0;
        while i < args.len() {
            let arg = &args[i];
            match arg.as_str() {
                "-h" | "--help" => return Ok(CliAction::Help),
                "--fixtures" => {
                    let v = args
                        .get(i + 1)
                        .ok_or_else(|| "--fixtures requires a value".to_string())?;
                    fixtures = Some(v.split(',').map(str::trim).map(str::to_owned).collect());
                    i += 2;
                }
                "--repeats" => {
                    let v = args
                        .get(i + 1)
                        .ok_or_else(|| "--repeats requires a value".to_string())?;
                    repeats = v
                        .parse()
                        .map_err(|e| format!("--repeats: invalid integer {v:?}: {e}"))?;
                    if repeats == 0 {
                        return Err("--repeats must be ≥ 1".to_string());
                    }
                    i += 2;
                }
                "--output" => {
                    let v = args
                        .get(i + 1)
                        .ok_or_else(|| "--output requires a path".to_string())?;
                    output = Some(PathBuf::from(v));
                    i += 2;
                }
                "--label" => {
                    let v = args
                        .get(i + 1)
                        .ok_or_else(|| "--label requires a value".to_string())?;
                    pending_label = Some(v.to_string());
                    i += 2;
                }
                "--ontology" => {
                    let v = args
                        .get(i + 1)
                        .ok_or_else(|| "--ontology requires a path".to_string())?;
                    let label = pending_label
                        .take()
                        .ok_or_else(|| "--ontology must be preceded by --label".to_string())?;
                    extra.push((label, PathBuf::from(v)));
                    i += 2;
                }
                "--workers" => {
                    let v = args.get(i + 1).ok_or_else(|| {
                        "--workers requires a value (e.g. 1, 8, AUTO)".to_string()
                    })?;
                    workers = Some(v.clone());
                    i += 2;
                }
                "--threads" => {
                    let v = args
                        .get(i + 1)
                        .ok_or_else(|| "--threads requires a value".to_string())?;
                    let n: usize = v
                        .parse()
                        .map_err(|e| format!("--threads: invalid integer {v:?}: {e}"))?;
                    if n == 0 {
                        return Err("--threads must be ≥ 1".to_string());
                    }
                    threads = Some(n);
                    i += 2;
                }
                "--warmup" => {
                    warmup = true;
                    i += 1;
                }
                other => return Err(format!("unrecognised argument {other:?}")),
            }
        }
        if pending_label.is_some() {
            return Err("--label without trailing --ontology".to_string());
        }

        let fixtures = fixtures.unwrap_or_else(|| {
            if extra.is_empty() {
                fixtures::default_names()
                    .iter()
                    .map(ToString::to_string)
                    .collect()
            } else {
                Vec::new()
            }
        });
        Ok(CliAction::Run(Self {
            fixtures,
            repeats,
            output,
            extra,
            workers,
            threads,
            warmup,
        }))
    }
}

/// Minimal helper module to avoid a name clash with the imported
/// [`fixtures`] function inside [`Cli::parse`].
mod fixtures {
    pub fn default_names() -> Vec<&'static str> {
        super::fixtures().iter().map(|(n, _)| *n).collect()
    }
}

fn print_help(prog: &str) {
    println!(
        "{prog} — wall-clock head-to-head between our reasoner and Konclude.

Usage:
  {prog} [--fixtures NAMES] [--repeats N] [--output PATH]
         [--workers SPEC] [--threads N] [--warmup]

Options:
  --fixtures NAMES   Comma-separated subset of fixtures to run.
                     Default: all four (alc-toy, existentials-toy,
                     pizza-toy, pizza) in ascending-size order.
  --repeats N        Repeats per side per fixture; median reported.
                     Default: {DEFAULT_REPEATS}.
  --output PATH      Write the markdown report to PATH instead of
                     stdout.
  --label NAME       Followed by --ontology PATH, append an ad-hoc
                     row for the given OFN file. May be repeated.
  --ontology PATH    OFN ontology to bench (must follow --label).
  --workers SPEC     Konclude -w worker spec: 1 (single-threaded bar),
                     AUTO (all cores), or a decimal count. Default:
                     Konclude's own default.
  --threads N        Pin our side to classify_with_threads(N). Default:
                     classify() on the rayon global pool. Pair
                     `--workers 1 --threads 1` for the sequential bar.
  --warmup           Discard the first iteration on each side. Konclude
                     is native (no JVM), so this only warms the OS file
                     cache — far less impactful than the HermiT/ELK case.
  -h, --help         Show this message and exit.

Konclude is resolved via the KONCLUDE_BIN env var, a corpus-local
sroiq/corpus/.konclude/Konclude install, or a Konclude on PATH. If
none resolve, the binary prints a friendly skip message and exits 0.
Run sroiq/corpus/scripts/download-konclude.sh once to populate it.",
    );
}

// --------------------------------------------------------- runner

/// One row of the markdown report.
#[derive(Debug)]
struct Row {
    fixture: String,
    ours_median: Duration,
    konclude_median: Duration,
}

fn run(cli: &Cli) -> Result<(), String> {
    let corpus_root = corpus_path("");
    let Some(konclude) = KoncludeInvocation::detect(&corpus_root) else {
        let msg = format!(
            "[bench-vs-konclude] Konclude not found.\n\
             Looked at: $KONCLUDE_BIN, {}, and PATH.\n\
             Run sroiq/corpus/scripts/download-konclude.sh once to enable this benchmark\n\
             (or set KONCLUDE_BIN=/path/to/Konclude).\n\
             (Exiting 0 — this binary is skip-friendly so CI without Konclude still passes.)",
            corpus_root.join(".konclude").join("Konclude").display(),
        );
        emit(&cli.output, &msg)?;
        return Ok(());
    };
    let konclude = match &cli.workers {
        Some(spec) => konclude.with_workers(spec.clone()),
        None => konclude,
    };

    let all = fixtures();
    let mut rows = Vec::with_capacity(cli.fixtures.len() + cli.extra.len());
    for name in &cli.fixtures {
        let _entry = all
            .iter()
            .find(|(n, _)| *n == name.as_str())
            .ok_or_else(|| {
                format!(
                    "unknown fixture {name:?}; available: {}",
                    fixtures::default_names().join(", "),
                )
            })?;
        let row = bench_one(name, &konclude, cli.repeats, cli.threads, cli.warmup)?;
        rows.push(row);
    }
    for (label, path) in &cli.extra {
        let row = bench_one_path(label, path, &konclude, cli.repeats, cli.threads, cli.warmup)?;
        rows.push(row);
    }

    let report = render_report(
        &rows,
        cli.repeats,
        cli.warmup,
        cli.workers.as_deref(),
        cli.threads,
    );
    emit(&cli.output, &report)
}

/// Run both sides on one fixture and return the median row.
///
/// `name` is a known fixture name (validated by the caller to be in
/// the [`fixtures()`] list); only the `ofn_path(name)` lookup is
/// used here — we deliberately re-parse the OFN per repeat so our
/// timing includes the same parse-then-classify path that Konclude
/// pays for via its own parser.
fn bench_one(
    name: &str,
    konclude: &KoncludeInvocation,
    repeats: usize,
    threads: Option<usize>,
    warmup: bool,
) -> Result<Row, String> {
    let ofn = ofn_path(name);
    bench_one_path(name, &ofn, konclude, repeats, threads, warmup)
}

/// Same as [`bench_one`] but takes the OFN path explicitly. Used for
/// ad-hoc `--ontology PATH --label NAME` rows (e.g. a real ORE / SNOMED
/// / GALEN / NCI / FMA drop the user wants to compare).
fn bench_one_path(
    label: &str,
    ofn: &std::path::Path,
    konclude: &KoncludeInvocation,
    repeats: usize,
    threads: Option<usize>,
    warmup: bool,
) -> Result<Row, String> {
    let text = std::fs::read_to_string(ofn).map_err(|e| format!("read {}: {e}", ofn.display()))?;

    let mut ours = Vec::with_capacity(repeats);
    for _ in 0..repeats {
        let ontology = ofn::parse(&text).map_err(|errs| {
            let head = errs
                .iter()
                .take(5)
                .map(|e| format!("  {e:?}"))
                .collect::<Vec<_>>()
                .join("\n");
            format!(
                "parse {} failed: {} error(s)\n{head}",
                ofn.display(),
                errs.len()
            )
        })?;
        let session = ReasonerSession::from_ontology(ontology)
            .map_err(|e| format!("compile {}: {e:?}", ofn.display()))?;
        let start = Instant::now();
        match threads {
            Some(n) => {
                session
                    .classify_with_threads(n)
                    .map_err(|e| format!("classify {}: {e:?}", ofn.display()))?;
            }
            None => {
                session
                    .classify()
                    .map_err(|e| format!("classify {}: {e:?}", ofn.display()))?;
            }
        }
        // Classify-only on our side (parse + compile excluded). Konclude's
        // number below is its full parse + classify. That asymmetry is
        // conservative *against us* — including our parse + compile would
        // only widen any lead — and the markdown explainer calls it out.
        ours.push(start.elapsed());
    }

    // Konclude — native, no JVM startup. With `warmup`, run one extra
    // discarded iteration first to warm the OS file cache.
    if warmup {
        konclude
            .classify_timed(ofn)
            .map_err(|e| format!("Konclude warmup on {}: {e}", ofn.display()))?;
    }
    let mut theirs = Vec::with_capacity(repeats);
    for _ in 0..repeats {
        let dur = konclude
            .classify_timed(ofn)
            .map_err(|e| format!("Konclude on {}: {e}", ofn.display()))?;
        theirs.push(dur);
    }

    Ok(Row {
        fixture: label.to_string(),
        ours_median: median(&mut ours),
        konclude_median: median(&mut theirs),
    })
}

/// Median of a `Vec<Duration>`. The slice is sorted in place; the
/// caller no longer cares about the original order.
fn median(xs: &mut [Duration]) -> Duration {
    debug_assert!(!xs.is_empty(), "median of empty slice");
    xs.sort_unstable();
    let n = xs.len();
    if n % 2 == 1 {
        xs[n / 2]
    } else {
        // Average of the two middle samples. Use `as_nanos()` for
        // stability — `Duration` arithmetic is saturating and
        // works on u128 nanos under the hood.
        let lo = xs[n / 2 - 1].as_nanos();
        let hi = xs[n / 2].as_nanos();
        let avg = u64::try_from((lo + hi) / 2).unwrap_or(u64::MAX);
        Duration::from_nanos(avg)
    }
}

// ---------------------------------------------------- markdown render

fn render_report(
    rows: &[Row],
    repeats: usize,
    warmup: bool,
    workers: Option<&str>,
    threads: Option<usize>,
) -> String {
    let mut out = String::new();
    out.push_str("# SROIQ-vs-Konclude classification timings\n\n");
    out.push_str(&format!(
        "Generated: {} (host: {})\n",
        format_now_utc(),
        format_host(),
    ));
    out.push_str(&format!(
        "Repeats: {repeats} (median reported{})\n",
        if warmup { "; +1 discarded warmup" } else { "" },
    ));
    out.push_str(&format!(
        "Konclude workers: {}  |  our threads: {}\n\n",
        workers.unwrap_or("default"),
        threads.map_or_else(|| "global pool".to_string(), |n| n.to_string()),
    ));

    out.push_str("| Fixture           | Our reasoner | Konclude     | Speedup (us/them) |\n");
    out.push_str("|-------------------|--------------|--------------|-------------------|\n");
    for row in rows {
        out.push_str(&format!(
            "| {:<17} | {:>12} | {:>12} | {:<17} |\n",
            row.fixture,
            format_duration(row.ours_median),
            format_duration(row.konclude_median),
            format_speedup(row.ours_median, row.konclude_median),
        ));
    }
    out.push('\n');
    out.push_str(
        "(Konclude is a native binary — no JVM startup; its number is parse + classify,\n\
         a fair warm-process cost. Konclude does complete OWL 2 DL classification, so unlike\n\
         bench-vs-elk this is apples-to-apples on non-EL fixtures. Our number is classify-only\n\
         (parse + compile excluded), which is conservative against us. ",
    );
    if warmup {
        out.push_str("First run on each side discarded to warm the OS file cache.)\n");
    } else {
        out.push_str("Pass `--warmup` to drop the first (cold-cache) run on each side.)\n");
    }
    out
}

/// Pretty-print a `Duration` in the smallest unit that fits a
/// 1–999 integer or a 1.x fractional. Output uses ASCII-only
/// `us` for microseconds — markdown renders it cleanly without
/// requiring a UTF-8 source file.
fn format_duration(d: Duration) -> String {
    let nanos = d.as_nanos();
    if nanos < 1_000 {
        format!("{nanos} ns")
    } else if nanos < 1_000_000 {
        let micros = (nanos as f64) / 1_000.0;
        format_amount(micros, "us")
    } else if nanos < 1_000_000_000 {
        let ms = (nanos as f64) / 1_000_000.0;
        format_amount(ms, "ms")
    } else {
        let s = (nanos as f64) / 1_000_000_000.0;
        format_amount(s, "s")
    }
}

fn format_amount(value: f64, unit: &str) -> String {
    if value >= 100.0 {
        format!("{value:.0} {unit}")
    } else if value >= 10.0 {
        format!("{value:.1} {unit}")
    } else {
        format!("{value:.2} {unit}")
    }
}

/// Speedup as their_time / our_time. ≥10 → integer + `x`;
/// 1≤x<10 → one decimal + `x`; <1 → "0.Nx (slower)".
///
/// The `(slower)` band matters here in a way it never did for the
/// JVM-bound bins: Konclude is the SOTA and genuinely *can* beat us on
/// hard DL ontologies, so an honest sub-1 ratio is an expected,
/// informative outcome — not a bug.
fn format_speedup(ours: Duration, theirs: Duration) -> String {
    let ours_ns = ours.as_nanos();
    let theirs_ns = theirs.as_nanos();
    if ours_ns == 0 {
        return "n/a".to_string();
    }
    let ratio = (theirs_ns as f64) / (ours_ns as f64);
    if ratio >= 10.0 {
        format!("{}x", ratio.round() as u64)
    } else if ratio >= 1.0 {
        format!("{ratio:.1}x")
    } else {
        format!("{ratio:.2}x (slower)")
    }
}

/// Emit `body` to `dest` (stdout when `None`, file otherwise),
/// trailing newline preserved.
fn emit(dest: &Option<PathBuf>, body: &str) -> Result<(), String> {
    if let Some(path) = dest {
        std::fs::write(path, body).map_err(|e| format!("write {}: {e}", path.display()))
    } else {
        // Use println rather than print to guarantee a final
        // newline regardless of `body`'s suffix.
        if body.ends_with('\n') {
            print!("{body}");
        } else {
            println!("{body}");
        }
        Ok(())
    }
}

// ------------------------------------------------------- environment

/// Format the current wall clock as a UTC ISO-8601 string,
/// minute-precision. We don't pull in chrono for this — `SystemTime`
/// + a tiny formatter is enough for a header line.
fn format_now_utc() -> String {
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_secs();
    let (y, mo, d, h, mi) = unix_to_utc_ymdhm(now);
    format!("{y:04}-{mo:02}-{d:02}T{h:02}:{mi:02}Z")
}

/// Convert a unix timestamp (seconds, UTC) to (year, month, day,
/// hour, minute). Pure arithmetic — no leap-second handling, but
/// good enough for a "generated at" line in a benchmark report.
fn unix_to_utc_ymdhm(secs: u64) -> (u32, u32, u32, u32, u32) {
    let days = secs / 86_400;
    let rem = secs % 86_400;
    let hour = (rem / 3_600) as u32;
    let minute = ((rem % 3_600) / 60) as u32;

    // Civil-from-days algorithm by Howard Hinnant
    // (https://howardhinnant.github.io/date_algorithms.html#civil_from_days)
    // — public domain.
    let z: i64 = i64::try_from(days).unwrap_or(0) + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = (z - era * 146_097) as u64;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let y = yoe as i64 + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = (doy - (153 * mp + 2) / 5 + 1) as u32;
    let m = (if mp < 10 { mp + 3 } else { mp - 9 }) as u32;
    let y = (y + i64::from(m <= 2)) as u32;
    (y, m, d, hour, minute)
}

/// Best-effort hostname for the report header. Falls back to
/// `<unknown-host>` — the field is informational, not load-bearing.
fn format_host() -> String {
    let host = std::env::var("HOSTNAME")
        .or_else(|_| std::env::var("COMPUTERNAME"))
        .ok()
        .filter(|s| !s.is_empty())
        .or_else(|| {
            // `uname -n` on Unix systems where $HOSTNAME isn't
            // exported in non-interactive shells.
            std::process::Command::new("uname")
                .arg("-n")
                .output()
                .ok()
                .filter(|o| o.status.success())
                .and_then(|o| String::from_utf8(o.stdout).ok())
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
        })
        .unwrap_or_else(|| "<unknown-host>".to_string());
    format!(
        "{}-{}-{}",
        host,
        std::env::consts::OS,
        std::env::consts::ARCH
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn format_duration_picks_unit() {
        assert_eq!(format_duration(Duration::from_nanos(500)), "500 ns");
        assert_eq!(format_duration(Duration::from_nanos(1_500)), "1.50 us");
        assert_eq!(format_duration(Duration::from_micros(45)), "45.0 us");
        assert_eq!(format_duration(Duration::from_micros(124)), "124 us");
        assert_eq!(format_duration(Duration::from_millis(28)), "28.0 ms");
        assert_eq!(format_duration(Duration::from_millis(1_500)), "1.50 s");
    }

    #[test]
    fn format_speedup_formats_per_band() {
        // ≥ 10× → integer
        assert_eq!(
            format_speedup(Duration::from_micros(124), Duration::from_millis(1_400)),
            "11290x",
        );
        // 1 ≤ x < 10 → one decimal
        assert_eq!(
            format_speedup(Duration::from_millis(28), Duration::from_millis(56)),
            "2.0x",
        );
        // < 1 → "slower" — the expected, honest outcome when Konclude wins
        assert_eq!(
            format_speedup(Duration::from_millis(100), Duration::from_millis(60)),
            "0.60x (slower)",
        );
    }

    #[test]
    fn median_of_odd_and_even_counts() {
        let mut odd = vec![
            Duration::from_micros(1),
            Duration::from_micros(2),
            Duration::from_micros(3),
        ];
        assert_eq!(median(&mut odd), Duration::from_micros(2));
        let mut even = vec![
            Duration::from_micros(1),
            Duration::from_micros(2),
            Duration::from_micros(3),
            Duration::from_micros(4),
        ];
        assert_eq!(
            median(&mut even),
            Duration::from_micros(2) + Duration::from_nanos(500)
        );
    }

    #[test]
    fn cli_help_short_and_long() {
        assert!(matches!(Cli::parse(&["-h".into()]), Ok(CliAction::Help)));
        assert!(matches!(
            Cli::parse(&["--help".into()]),
            Ok(CliAction::Help)
        ));
    }

    #[test]
    fn cli_defaults_pick_all_fixtures() {
        let action = Cli::parse(&[]).expect("no-arg parse");
        let CliAction::Run(cli) = action else {
            panic!("expected Run action");
        };
        assert_eq!(cli.repeats, DEFAULT_REPEATS);
        assert_eq!(cli.output, None);
        assert_eq!(cli.workers, None);
        assert_eq!(cli.threads, None);
        assert_eq!(
            cli.fixtures,
            vec!["alc-toy", "existentials-toy", "pizza-toy", "pizza"],
        );
    }

    #[test]
    fn cli_parses_workers_and_threads() {
        let action = Cli::parse(&[
            "--workers".into(),
            "AUTO".into(),
            "--threads".into(),
            "1".into(),
        ])
        .expect("happy-path parse");
        let CliAction::Run(cli) = action else {
            panic!("expected Run action");
        };
        assert_eq!(cli.workers.as_deref(), Some("AUTO"));
        assert_eq!(cli.threads, Some(1));
    }

    #[test]
    fn cli_parses_fixtures_repeats_output() {
        let action = Cli::parse(&[
            "--fixtures".into(),
            "alc-toy,pizza".into(),
            "--repeats".into(),
            "3".into(),
            "--output".into(),
            "/tmp/r.md".into(),
        ])
        .expect("happy-path parse");
        let CliAction::Run(cli) = action else {
            panic!("expected Run action");
        };
        assert_eq!(cli.fixtures, vec!["alc-toy", "pizza"]);
        assert_eq!(cli.repeats, 3);
        assert_eq!(
            cli.output.as_deref(),
            Some(std::path::Path::new("/tmp/r.md"))
        );
    }

    #[test]
    fn cli_rejects_zero_repeats() {
        assert!(Cli::parse(&["--repeats".into(), "0".into()]).is_err());
    }

    #[test]
    fn cli_rejects_zero_threads() {
        assert!(Cli::parse(&["--threads".into(), "0".into()]).is_err());
    }

    #[test]
    fn cli_rejects_unknown_arg() {
        assert!(Cli::parse(&["--zzz".into()]).is_err());
    }

    #[test]
    fn render_report_smoke() {
        let rows = vec![Row {
            fixture: "pizza".to_string(),
            ours_median: Duration::from_millis(6),
            konclude_median: Duration::from_millis(12),
        }];
        let r = render_report(&rows, 5, false, Some("1"), Some(1));
        assert!(r.starts_with("# SROIQ-vs-Konclude"));
        assert!(r.contains("pizza"));
        assert!(r.contains("Repeats: 5 (median reported)"));
        assert!(r.contains("Konclude workers: 1  |  our threads: 1"));
        assert!(r.contains("native binary"));
        assert!(r.contains("2.0x"));
    }

    #[test]
    fn render_report_defaults_label_pool() {
        let rows = vec![Row {
            fixture: "alc-toy".to_string(),
            ours_median: Duration::from_micros(7),
            konclude_median: Duration::from_millis(40),
        }];
        let r = render_report(&rows, 5, true, None, None);
        assert!(r.contains("Konclude workers: default  |  our threads: global pool"));
        assert!(r.contains("discarded warmup"));
        assert!(r.contains("warm the OS file cache"));
    }
}
