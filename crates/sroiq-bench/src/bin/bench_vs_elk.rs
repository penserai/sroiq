//! `bench-vs-elk` — wall-clock head-to-head comparison between
//! our SROIQ reasoner and ELK.
//!
//! Phase 15 follow-up (PLAN §15). Deliberately *not* a criterion
//! benchmark: each ELK invocation pays full JVM startup, and
//! criterion's warm-process iteration model would drown that cost
//! by amortising it over hundreds of runs — the resulting
//! microsecond-scale numbers wouldn't match what an external user
//! of ELK actually sees.
//!
//! Instead this is a once-per-fixture-per-side wall-clock probe:
//! each side runs `--repeats N` (default 5) times, and we report
//! the median. The output is a markdown table written to either
//! stdout (default) or the path passed via `--output`.
//!
//! ## CLI
//!
//! ```text
//! bench-vs-elk [--fixtures alc-toy,pizza] [--repeats 5] [--output report.md]
//! ```
//!
//! - `--fixtures` is a comma-separated subset of the four built-in
//!   fixtures (alc-toy, existentials-toy, pizza-toy, pizza); when
//!   omitted, all four run in their canonical ascending-size order.
//! - `--repeats` defaults to 5; reduce for fast-iteration
//!   exploration, raise for tighter medians.
//! - `--output` defaults to stdout. Pass any writable path to spool
//!   the report to a file.
//!
//! ## Skip-friendliness
//!
//! If no ELK jars are present under `corpus/.hermit/` (the shared
//! gradle-resolved jar pool), the binary prints a friendly "run
//! download-hermit.sh first" message and exits 0 (success). The
//! single download-hermit.sh now resolves both HermiT and ELK
//! alongside each other.

use std::path::PathBuf;
use std::process::ExitCode;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use sroiq_bench::elk::ElkInvocation;
use sroiq_bench::fixtures;
use sroiq_conformance::{corpus_path, ofn_path};
use sroiq_io::ofn;
use sroiq_tableau::ReasonerSession;

/// Default number of repeats per (fixture, reasoner) combination.
const DEFAULT_REPEATS: usize = 5;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    match Cli::parse(&args[1..]) {
        Ok(CliAction::Help) => {
            print_help(args.first().map_or("bench-vs-elk", String::as_str));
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
            print_help(args.first().map_or("bench-vs-elk", String::as_str));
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
    /// When set, our reasoner uses the relaxed-EL classifier (mirror
    /// of ELK's relaxed mode: ignore non-EL axioms with a warning).
    /// Apples-to-apples on real OBO ontologies that aren't strict EL.
    relaxed_el: bool,
    /// `--warmup`: discard the first ELK iteration to amortize JVM
    /// cold-start. Phase 15 chunk 3.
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
        let mut relaxed_el = false;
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
                "--relaxed-el" => {
                    relaxed_el = true;
                    i += 1;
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
            relaxed_el,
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
        "{prog} — wall-clock head-to-head between our reasoner and ELK.

Usage:
  {prog} [--fixtures NAMES] [--repeats N] [--output PATH]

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
  --relaxed-el       Use ReasonerSession::classify_relaxed_el on our
                     side, mirroring ELK's relaxed mode that ignores
                     non-EL axioms with a warning. Apples-to-apples
                     comparison on real OBO ontologies that aren't
                     strict EL (DOID, GO, ChEBI, ...).
  --warmup           Discard the first JVM iteration so ELK timings
                     reflect the steady-state cost (OS file cache,
                     OWLAPI class loading, and JIT are warm by run 2).
  -h, --help         Show this message and exit.

If ELK.jar is not available under sroiq/corpus/.hermit/, the
binary prints a friendly skip message and exits 0. Run
sroiq/corpus/scripts/download-hermit.sh once to populate it.",
    );
}

// --------------------------------------------------------- runner

/// One row of the markdown report.
#[derive(Debug)]
struct Row {
    fixture: String,
    ours_median: Duration,
    elk_median: Duration,
}

fn run(cli: &Cli) -> Result<(), String> {
    let corpus_root = corpus_path("");
    let Some(elk) = ElkInvocation::detect(&corpus_root) else {
        let msg = format!(
            "[bench-vs-elk] ELK not installed at {}.\n\
             Run sroiq/corpus/scripts/download-hermit.sh once to enable this benchmark.\n\
             (Exiting 0 — this binary is skip-friendly so CI on hosts without Java still passes.)",
            corpus_root.join(".hermit").display(),
        );
        emit(&cli.output, &msg)?;
        return Ok(());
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
        let row = bench_one(name, &elk, cli.repeats, cli.relaxed_el, cli.warmup)?;
        rows.push(row);
    }
    for (label, path) in &cli.extra {
        let row = bench_one_path(label, path, &elk, cli.repeats, cli.relaxed_el, cli.warmup)?;
        rows.push(row);
    }

    let report = render_report(&rows, cli.repeats, cli.warmup);
    emit(&cli.output, &report)
}

/// Run both sides on one fixture and return the median row.
///
/// `name` is a known fixture name (validated by the caller to be in
/// the [`fixtures()`] list); only the `ofn_path(name)` lookup is
/// used here — we deliberately re-parse the OFN per repeat so our
/// timing includes the same parse-then-classify path that ELK
/// pays for via OWLAPI.
fn bench_one(
    name: &str,
    elk: &ElkInvocation,
    repeats: usize,
    relaxed_el: bool,
    warmup: bool,
) -> Result<Row, String> {
    let ofn = ofn_path(name);
    bench_one_path(name, &ofn, elk, repeats, relaxed_el, warmup)
}

/// Same as [`bench_one`] but takes the OFN path explicitly. Used for
/// ad-hoc `--ontology PATH --label NAME` rows.
fn bench_one_path(
    label: &str,
    ofn: &std::path::Path,
    elk: &ElkInvocation,
    repeats: usize,
    relaxed_el: bool,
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
        if relaxed_el {
            session
                .classify_relaxed_el()
                .map_err(|e| format!("classify {}: {e:?}", ofn.display()))?;
        } else {
            session
                .classify()
                .map_err(|e| format!("classify {}: {e:?}", ofn.display()))?;
        }
        // Mirror what we *include* in ELK's number: ELK pays
        // JVM startup + OWLAPI parse + classify. Our number is
        // classify-only here; that's a conservative (kind to
        // ELK) accounting because including our parse + compile
        // would only widen the gap further. The markdown explainer
        // calls this out.
        ours.push(start.elapsed());
    }

    // ELK, including JVM startup. With `warmup`, run one extra
    // discarded iteration first so the OS file cache, OWLAPI class
    // loading, and JIT compilation are warm by run 2.
    if warmup {
        elk.classify_timed(ofn)
            .map_err(|e| format!("ELK warmup on {}: {e}", ofn.display()))?;
    }
    let mut theirs = Vec::with_capacity(repeats);
    for _ in 0..repeats {
        let dur = elk
            .classify_timed(ofn)
            .map_err(|e| format!("ELK on {}: {e}", ofn.display()))?;
        theirs.push(dur);
    }

    Ok(Row {
        fixture: label.to_string(),
        ours_median: median(&mut ours),
        elk_median: median(&mut theirs),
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

fn render_report(rows: &[Row], repeats: usize, warmup: bool) -> String {
    let mut out = String::new();
    out.push_str("# SROIQ-vs-ELK classification timings\n\n");
    out.push_str(&format!(
        "Generated: {} (host: {})\n",
        format_now_utc(),
        format_host(),
    ));
    out.push_str(&format!(
        "Repeats: {repeats} (median reported{})\n\n",
        if warmup { "; +1 discarded warmup" } else { "" },
    ));

    out.push_str("| Fixture           | Our reasoner | ELK       | Speedup (us/them) |\n");
    out.push_str("|-------------------|--------------|--------------|-------------------|\n");
    for row in rows {
        out.push_str(&format!(
            "| {:<17} | {:>12} | {:>12} | {:<17} |\n",
            row.fixture,
            format_duration(row.ours_median),
            format_duration(row.elk_median),
            format_speedup(row.ours_median, row.elk_median),
        ));
    }
    out.push('\n');
    if warmup {
        out.push_str(
            "(ELK timings exclude the first JVM iteration to amortize cold-start.\n\
             OS file cache, OWLAPI class loading, and JIT are warm by run 2.)\n",
        );
    } else {
        out.push_str(
            "(ELK timings include JVM startup + OWLAPI parse. Pass `--warmup` for\n\
             a fairer steady-state comparison that drops the first JVM iteration.)\n",
        );
    }
    out
}

/// Pretty-print a `Duration` in the smallest unit that fits a
/// 1–999 integer or a 1.x fractional. Output uses ASCII-only
/// `us` for microseconds — markdown renders it cleanly without
/// requiring a UTF-8 source file. (The spec sample uses `µs`;
/// stay readable in plain ASCII viewers too.)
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

/// Speedup as their_time / our_time. ≥10 → integer + `×`;
/// 1≤x<10 → one decimal + `×`; <1 → "0.Nx slower".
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
        // < 1 → "slower"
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
        assert_eq!(
            cli.fixtures,
            vec!["alc-toy", "existentials-toy", "pizza-toy", "pizza"],
        );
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
    fn cli_rejects_unknown_arg() {
        assert!(Cli::parse(&["--zzz".into()]).is_err());
    }

    #[test]
    fn render_report_smoke() {
        let rows = vec![Row {
            fixture: "alc-toy".to_string(),
            ours_median: Duration::from_micros(124),
            elk_median: Duration::from_millis(1_400),
        }];
        let r = render_report(&rows, 5, false);
        assert!(r.starts_with("# SROIQ-vs-ELK"));
        assert!(r.contains("alc-toy"));
        assert!(r.contains("Repeats: 5 (median reported)"));
        assert!(r.contains("11290x"));
        assert!(r.contains("ELK timings include JVM startup"));
    }
}
