//! Subprocess-driven Konclude invocation helper.
//!
//! The Konclude side of the head-to-head, mirroring [`crate::hermit`]
//! and [`crate::elk`] — but Konclude is a **native C++ binary**, not a
//! Java library, so this driver is materially simpler than the
//! JVM-based ones: there is no classpath to assemble, no `javac`
//! staleness check, and (crucially for honest benchmarking) **no
//! ~250 ms JVM cold-start** baked into every measured run. Konclude is
//! the de-facto OWL 2 DL state of the art (the standing ORE
//! consistency/classification/realisation champion), and it is the one
//! competitor whose wall-clock is a fair warm-process number out of the
//! box. See `docs/design/sroiq-reasoner/REVIEW_AND_EXPANSION_2026-05.md`
//! §III for why wiring Konclude in is the gate for every parity claim.
//!
//! ## Locating the binary
//!
//! Unlike HermiT/ELK (which live in a fixed `corpus/.hermit/` jar pool),
//! Konclude ships as a per-platform release archive. [`KoncludeInvocation::detect`]
//! resolves the binary in priority order:
//!
//! 1. the `KONCLUDE_BIN` environment variable (an explicit path), then
//! 2. a corpus-local install at `<corpus_root>/.konclude/Konclude`
//!    (populated by `corpus/scripts/download-konclude.sh`), then
//! 3. a `Konclude` executable on `PATH`.
//!
//! `detect` returns `None` when none of those resolve, so the bench
//! binaries degrade gracefully (skip + exit 0) on hosts without
//! Konclude — exactly like the HermiT/ELK drivers.
//!
//! ## CLI shape
//!
//! Konclude's reasoning commands take the operation as the first
//! positional argument plus `-i`/`-o` file paths and an optional `-w`
//! worker count:
//!
//! ```text
//! Konclude classification -i ontology.ofn -o /tmp/taxonomy.owl [-w AUTO]
//! ```
//!
//! Konclude auto-detects the input serialisation (OWL functional-style
//! syntax, OWL/XML, and RDF/XML are all accepted), so the same OFN
//! fixtures fed to HermiT/ELK work unchanged. Classification writes the
//! inferred taxonomy to the `-o` path; this driver routes that to a
//! unique temp file (deleted after timing) so the classification runs
//! end-to-end and the measured duration reflects real work, matching
//! how `HermitInvocation::classify_timed` captures stdout.
//!
//! ## Determinism caveat for a credible head-to-head
//!
//! For the warm-process ORE harness (PLAN Phase 17), prefer feeding all
//! reasoners *byte-identical import-merged OWL/XML*, run Konclude with a
//! pinned worker count (`with_workers("1")` for the single-threaded bar,
//! or `"AUTO"` for the parallel bar), and run the decisive comparison on
//! native x86_64 Linux — the macOS Konclude binary is x64-only and runs
//! under Rosetta 2 on Apple-silicon hosts, a confound that must be
//! controlled out.

use sroiq_conformance::canonical::{CanonicalFacts, Consistency};
use sroiq_syntax::{Axiom, Concept, Ontology};
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

/// Well-known OWL IRIs we must fold back to Top/Bottom when reading a
/// reasoner's emitted taxonomy (a parser may surface them as named classes).
const OWL_THING: &str = "http://www.w3.org/2002/07/owl#Thing";
const OWL_NOTHING: &str = "http://www.w3.org/2002/07/owl#Nothing";

/// Environment variable holding an explicit path to the Konclude
/// binary. Takes precedence over the corpus-local install and `PATH`.
pub const KONCLUDE_BIN_ENV: &str = "KONCLUDE_BIN";

/// Platform-specific executable name searched for under
/// `<corpus_root>/.konclude/` and on `PATH`.
#[cfg(windows)]
pub const KONCLUDE_BINARY_NAME: &str = "Konclude.exe";
/// Platform-specific executable name searched for under
/// `<corpus_root>/.konclude/` and on `PATH`.
#[cfg(not(windows))]
pub const KONCLUDE_BINARY_NAME: &str = "Konclude";

/// A reasoning operation Konclude can perform. The variant maps to the
/// positional command Konclude expects as its first argument.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum KoncludeOp {
    /// Classify the TBox (compute the inferred class hierarchy).
    Classification,
    /// Check ontology consistency.
    Consistency,
    /// Realise the ABox (compute the most specific types of every
    /// named individual).
    Realization,
    /// Concept satisfiability.
    Satisfiability,
}

impl KoncludeOp {
    /// The Konclude CLI command string for this operation.
    #[must_use]
    pub fn as_arg(self) -> &'static str {
        match self {
            KoncludeOp::Classification => "classification",
            KoncludeOp::Consistency => "consistency",
            KoncludeOp::Realization => "realization",
            KoncludeOp::Satisfiability => "satisfiability",
        }
    }
}

/// A detected Konclude installation.
///
/// Construct via [`KoncludeInvocation::detect`]; the call returns `None`
/// when no Konclude binary is found, so callers can degrade gracefully
/// on hosts without it (CI without the download, fresh checkouts).
///
/// # Examples
///
/// ```no_run
/// use std::path::Path;
/// use sroiq_bench::konclude::KoncludeInvocation;
///
/// let corpus = Path::new("/path/to/sroiq/corpus");
/// match KoncludeInvocation::detect(corpus) {
///     Some(konclude) => {
///         let dur = konclude
///             .with_workers("1") // single-threaded bar
///             .classify_timed(Path::new("/path/to/ontology.ofn"))
///             .expect("Konclude must succeed");
///         println!("Konclude classified in {dur:?}");
///     }
///     None => println!("Konclude not installed; skipping"),
/// }
/// ```
#[derive(Clone, Debug)]
pub struct KoncludeInvocation {
    /// Resolved path to the `Konclude` executable.
    pub binary: PathBuf,
    /// Optional `-w` worker-count spec (`"AUTO"`, or a decimal string
    /// like `"1"` / `"8"`). `None` lets Konclude pick its own default.
    pub workers: Option<String>,
}

impl KoncludeInvocation {
    /// Resolve a usable Konclude binary, consulting (in order) the
    /// `KONCLUDE_BIN` env var, a corpus-local `.konclude/Konclude`
    /// install, and then `PATH`. Returns `None` when none resolve.
    ///
    /// `corpus_root` is typically `sroiq/corpus/`, but the helper stays
    /// agnostic to the layout above `.konclude/` so test fixtures can
    /// pass any temp dir.
    #[must_use]
    pub fn detect(corpus_root: &Path) -> Option<Self> {
        let binary = resolve_binary(
            corpus_root,
            std::env::var_os(KONCLUDE_BIN_ENV),
            std::env::var_os("PATH"),
        )?;
        Some(Self {
            binary,
            workers: None,
        })
    }

    /// Builder: pin the `-w` worker-count spec. Pass `"1"` for the
    /// single-threaded comparison bar or `"AUTO"` to let Konclude use
    /// every available core.
    #[must_use]
    pub fn with_workers(mut self, workers: impl Into<String>) -> Self {
        self.workers = Some(workers.into());
        self
    }

    /// The resolved Konclude executable path.
    #[must_use]
    pub fn binary(&self) -> &Path {
        &self.binary
    }

    /// Classify `input` with Konclude, returning the wall-clock duration
    /// from process spawn to exit. The inferred taxonomy is written to a
    /// temp file (removed afterwards) so classification runs end-to-end.
    ///
    /// Konclude is native, so — unlike the HermiT/ELK drivers — this
    /// duration carries **no JVM startup tax**; it is a fair
    /// warm-process number on the first call.
    ///
    /// # Errors
    ///
    /// - `Konclude` fails to spawn (missing/non-executable binary).
    /// - Non-zero exit; the captured stderr is propagated in the error.
    pub fn classify_timed(&self, input: &Path) -> std::io::Result<Duration> {
        self.run_timed(KoncludeOp::Classification, input)
    }

    /// Run an arbitrary [`KoncludeOp`] on `input`, returning the
    /// spawn-to-exit wall-clock duration. The `-o` output (where the
    /// operation requires one) is routed to a unique temp file that is
    /// removed after timing.
    ///
    /// # Errors
    ///
    /// - `Konclude` fails to spawn.
    /// - Non-zero exit; the captured stderr is propagated.
    pub fn run_timed(&self, op: KoncludeOp, input: &Path) -> std::io::Result<Duration> {
        let output_path = unique_temp_path("konclude-out", "owx");
        // RAII cleanup: remove the taxonomy dump on EVERY exit path — success,
        // the `?` early-return below, or a panic. (A SIGKILL / external timeout
        // kill still can't be cleaned from userspace; that leak is unavoidable
        // without a reaping temp-dir crate.)
        let _output_guard = TempFile(output_path.clone());
        let mut cmd = Command::new(&self.binary);
        cmd.arg(op.as_arg())
            .arg("-i")
            .arg(input)
            .arg("-o")
            .arg(&output_path);
        if let Some(workers) = &self.workers {
            cmd.arg("-w").arg(workers);
        }
        let start = Instant::now();
        let output = cmd.output()?;
        let elapsed = start.elapsed();
        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            return Err(std::io::Error::other(format!(
                "Konclude {} failed (exit {}): {}",
                op.as_arg(),
                output.status,
                stderr.trim(),
            )));
        }
        Ok(elapsed)
    }

    /// Check consistency and return Konclude's Boolean verdict. The caller is
    /// responsible for an outer process deadline when hard isolation is
    /// required; the frontier harness runs this method inside a measured
    /// worker process whose entire process group is killed on timeout.
    pub fn check_consistency(&self, input: &Path) -> std::io::Result<bool> {
        let output_path = unique_temp_path("konclude-consistency", "txt");
        let _output_guard = TempFile(output_path.clone());
        let mut cmd = Command::new(&self.binary);
        cmd.arg(KoncludeOp::Consistency.as_arg())
            .arg("-i")
            .arg(input)
            .arg("-o")
            .arg(&output_path);
        if let Some(workers) = &self.workers {
            cmd.arg("-w").arg(workers);
        }
        let output = cmd.output()?;
        if !output.status.success() {
            return Err(std::io::Error::other(format!(
                "Konclude consistency failed (exit {}): {}",
                output.status,
                String::from_utf8_lossy(&output.stderr).trim(),
            )));
        }
        match std::fs::read_to_string(&output_path)?.trim() {
            "true" => Ok(true),
            "false" => Ok(false),
            other => Err(std::io::Error::other(format!(
                "Konclude wrote an invalid consistency verdict: {other:?}",
            ))),
        }
    }

    /// Classify `input` with Konclude and parse its inferred taxonomy into
    /// [`CanonicalFacts`] so Konclude can vote in the majority-vote oracle.
    ///
    /// Konclude writes the inferred class hierarchy to the `-o` file as an OWL
    /// ontology. Unlike the JVM reasoners (whose Java drivers already print our
    /// canonical format), there is no driver in the loop here, so we parse the
    /// emitted ontology with `sroiq_io` and extract the named subsumptions
    /// ourselves. The exact serialization Konclude emits can vary by
    /// version/flags, so [`parse_taxonomy_bytes`] content-sniffs across
    /// OFN / OWL-XML / RDF-XML / Turtle rather than trusting the extension.
    ///
    /// The dedicated consistency command supplies the verdict. Successful
    /// classification alone does not establish consistency: Konclude can emit
    /// an all-bottom taxonomy and exit successfully for an inconsistent source.
    /// As with the JVM adapters, inconsistent sources have no taxonomy facts.
    ///
    /// Convert to a voter with
    /// `sroiq_conformance::oracle::ReasonerVerdict::from_canonical_facts("konclude", &facts)`.
    ///
    /// # Errors
    ///
    /// - `Konclude` fails to spawn or exits non-zero (captured stderr propagated).
    /// - The emitted output cannot be read or parsed as any supported format.
    pub fn classify_facts(&self, input: &Path) -> std::io::Result<CanonicalFacts> {
        if !self.check_consistency(input)? {
            return Ok(CanonicalFacts::new(Consistency::Inconsistent));
        }
        let output_path = unique_temp_path("konclude-tax", "owl");
        let _output_guard = TempFile(output_path.clone());
        let mut cmd = Command::new(&self.binary);
        cmd.arg(KoncludeOp::Classification.as_arg())
            .arg("-i")
            .arg(input)
            .arg("-o")
            .arg(&output_path);
        if let Some(workers) = &self.workers {
            cmd.arg("-w").arg(workers);
        }
        let output = cmd.output()?;
        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            return Err(std::io::Error::other(format!(
                "Konclude classification failed (exit {}): {}",
                output.status,
                stderr.trim(),
            )));
        }
        let bytes = std::fs::read(&output_path)?;
        let taxonomy = parse_taxonomy_bytes(&bytes).map_err(std::io::Error::other)?;
        Ok(facts_from_taxonomy(&taxonomy, true))
    }

    /// Realize `input` with Konclude and parse its inferred `ClassAssertion`
    /// facts into [`CanonicalFacts::realization`] (excluding trivial `owl:Thing`
    /// assertions).
    pub fn realize_facts(&self, input: &Path) -> std::io::Result<CanonicalFacts> {
        if !self.check_consistency(input)? {
            return Ok(CanonicalFacts::new(Consistency::Inconsistent));
        }
        let output_path = unique_temp_path("konclude-real", "owl");
        let _output_guard = TempFile(output_path.clone());
        let mut cmd = Command::new(&self.binary);
        cmd.arg(KoncludeOp::Realization.as_arg())
            .arg("-i")
            .arg(input)
            .arg("-o")
            .arg(&output_path);
        if let Some(workers) = &self.workers {
            cmd.arg("-w").arg(workers);
        }
        let output = cmd.output()?;
        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            return Err(std::io::Error::other(format!(
                "Konclude realization failed (exit {}): {}",
                output.status,
                stderr.trim(),
            )));
        }
        let bytes = std::fs::read(&output_path)?;
        let realized = parse_taxonomy_bytes(&bytes).map_err(std::io::Error::other)?;
        Ok(facts_from_realization(&realized, true))
    }
}

/// Parse a reasoner-emitted taxonomy ontology, content-sniffing across the
/// serializations Konclude might write. We try the parsers in turn and take
/// the first that succeeds rather than trusting the file extension, because
/// Konclude's output serialization varies by version/flags.
fn parse_taxonomy_bytes(bytes: &[u8]) -> Result<Ontology, String> {
    let text = String::from_utf8_lossy(bytes);
    if let Ok(o) = sroiq_io::ofn::parse(&text) {
        return Ok(o);
    }
    if let Ok(o) = sroiq_io::xml::parse_owlxml(&text) {
        return Ok(o);
    }
    if let Ok(o) = sroiq_io::rdf::parse_rdfxml(bytes) {
        return Ok(o);
    }
    if let Ok(o) = sroiq_io::rdf::parse_turtle(bytes) {
        return Ok(o);
    }
    Err("taxonomy output did not parse as OFN, OWL/XML, RDF/XML, or Turtle".to_string())
}

/// How a `Concept` in an emitted taxonomy resolves for hierarchy extraction.
enum ClassRef {
    Top,
    Bottom,
    Named(String),
    Other,
}

/// Classify a concept as Top / Bottom / a full named IRI / other,
/// recognizing both the `Concept::Top`/`Bottom` constructors AND named
/// classes whose IRI is the well-known `owl:Thing` / `owl:Nothing`.
fn classref(concept: &Concept, ontology: &Ontology) -> ClassRef {
    match concept {
        Concept::Top => ClassRef::Top,
        Concept::Bottom => ClassRef::Bottom,
        Concept::Named(cn) => match ontology.interner().resolve_concept(*cn) {
            Some(iri) if iri == OWL_THING => ClassRef::Top,
            Some(iri) if iri == OWL_NOTHING => ClassRef::Bottom,
            Some(iri) => ClassRef::Named(iri.to_owned()),
            None => ClassRef::Other,
        },
        _ => ClassRef::Other,
    }
}

fn facts_from_realization(ontology: &Ontology, consistent: bool) -> CanonicalFacts {
    let mut facts = CanonicalFacts::new(if consistent {
        Consistency::Consistent
    } else {
        Consistency::Inconsistent
    });
    for axiom in ontology.axioms_slice() {
        if let Axiom::ClassAssertion(concept, ind) = axiom {
            let ClassRef::Named(cls_iri) = classref(concept, ontology) else {
                continue;
            };
            let Some(ind_iri) = ontology.interner().resolve_individual(*ind) else {
                continue;
            };
            if ind_iri.starts_with("_:") {
                continue;
            }
            facts
                .realization
                .insert((cls_iri, ind_iri.to_owned()));
        }
    }
    facts
}

/// Extract [`CanonicalFacts`] from a reasoner-emitted taxonomy ontology:
/// `SubClassOf`/`EquivalentClasses` over named classes become (full-IRI)
/// subsumptions, a `… ⊑ owl:Nothing` makes the subclass unsatisfiable, and
/// `owl:Thing` supers are dropped as trivial — matching the convention the
/// JVM drivers' canonical output already uses (so all voters are comparable).
fn facts_from_taxonomy(ontology: &Ontology, consistent: bool) -> CanonicalFacts {
    let mut facts = CanonicalFacts::new(if consistent {
        Consistency::Consistent
    } else {
        Consistency::Inconsistent
    });
    for axiom in ontology.axioms_slice() {
        match axiom {
            Axiom::SubClassOf(sub, sup) => {
                let ClassRef::Named(s) = classref(sub, ontology) else {
                    continue;
                };
                match classref(sup, ontology) {
                    ClassRef::Bottom => {
                        facts.unsatisfiable.insert(s);
                    }
                    ClassRef::Named(p) => {
                        facts.subsumptions.insert((s, p));
                    }
                    // ⊑ owl:Thing is trivial; anonymous supers aren't taxonomy edges.
                    ClassRef::Top | ClassRef::Other => {}
                }
            }
            Axiom::EquivalentClasses(members) => {
                let has_bottom = members
                    .iter()
                    .any(|m| matches!(classref(m, ontology), ClassRef::Bottom));
                let named: Vec<String> = members
                    .iter()
                    .filter_map(|m| match classref(m, ontology) {
                        ClassRef::Named(n) => Some(n),
                        _ => None,
                    })
                    .collect();
                if has_bottom {
                    // Equivalent to owl:Nothing ⇒ every named member is unsatisfiable.
                    for n in named {
                        facts.unsatisfiable.insert(n);
                    }
                } else {
                    // Mutual subsumption between every distinct named pair.
                    for a in &named {
                        for b in &named {
                            if a != b {
                                facts.subsumptions.insert((a.clone(), b.clone()));
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    facts
}

/// Pure binary-resolution core, factored out of [`KoncludeInvocation::detect`]
/// so it can be unit-tested without touching the host's real environment
/// or `PATH`. Resolution order: explicit `env_bin` override → corpus-local
/// `.konclude/Konclude` → first `Konclude` on `path_var`.
fn resolve_binary(
    corpus_root: &Path,
    env_bin: Option<OsString>,
    path_var: Option<OsString>,
) -> Option<PathBuf> {
    // 1. Explicit override — trust the caller's path if it's a file.
    if let Some(raw) = env_bin
        && !raw.is_empty()
    {
        let path = PathBuf::from(raw);
        if path.is_file() {
            return Some(path);
        }
    }
    // 2. Corpus-local install (the download script's target).
    let local = corpus_root.join(".konclude").join(KONCLUDE_BINARY_NAME);
    if local.is_file() {
        return Some(local);
    }
    // 3. PATH search — first executable `Konclude` wins.
    if let Some(path_var) = path_var {
        for dir in std::env::split_paths(&path_var) {
            let candidate = dir.join(KONCLUDE_BINARY_NAME);
            if is_executable(&candidate) {
                return Some(candidate);
            }
        }
    }
    None
}

/// `true` iff `path` is a regular file with an execute bit set (Unix) or
/// simply a file (other platforms — `PATH` resolution there is by
/// extension, which we approximate with presence).
#[cfg(unix)]
fn is_executable(path: &Path) -> bool {
    use std::os::unix::fs::PermissionsExt;
    std::fs::metadata(path)
        .map(|m| m.is_file() && m.permissions().mode() & 0o111 != 0)
        .unwrap_or(false)
}

/// `true` iff `path` is a regular file with an execute bit set (Unix) or
/// simply a file (other platforms — `PATH` resolution there is by
/// extension, which we approximate with presence).
#[cfg(not(unix))]
fn is_executable(path: &Path) -> bool {
    path.is_file()
}

/// RAII guard: removes its path on drop, so the timed temp output is cleaned
/// up on success, the `?` early-return, and panics alike — not only on the
/// happy path. Best-effort: a failed removal (already gone, etc.) is ignored.
#[derive(Debug)]
struct TempFile(PathBuf);

impl Drop for TempFile {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// Build a collision-resistant temp path without a heavyweight tempfile
/// dependency. The suffix combines pid + a process-local monotonic
/// counter + wall-clock nanos, mirroring the `hermit.rs` test helper.
fn unique_temp_path(prefix: &str, ext: &str) -> PathBuf {
    use std::sync::atomic::{AtomicU64, Ordering};
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let pid = std::process::id();
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    std::env::temp_dir().join(format!("sroiq-{prefix}-{pid}-{seq}-{nanos}.{ext}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn op_as_arg_matches_konclude_cli() {
        assert_eq!(KoncludeOp::Classification.as_arg(), "classification");
        assert_eq!(KoncludeOp::Consistency.as_arg(), "consistency");
        assert_eq!(KoncludeOp::Realization.as_arg(), "realization");
        assert_eq!(KoncludeOp::Satisfiability.as_arg(), "satisfiability");
    }

    #[test]
    fn with_workers_sets_the_spec() {
        let inv = KoncludeInvocation {
            binary: PathBuf::from("/nonexistent/Konclude"),
            workers: None,
        }
        .with_workers("AUTO");
        assert_eq!(inv.workers.as_deref(), Some("AUTO"));
        assert_eq!(inv.binary(), Path::new("/nonexistent/Konclude"));
    }

    /// Nothing anywhere → no resolution.
    #[test]
    fn resolve_returns_none_when_absent() {
        let tmp = tempdir();
        assert!(
            resolve_binary(&tmp, None, None).is_none(),
            "expected None for empty corpus root {tmp:?} with no env/PATH"
        );
        cleanup(&tmp);
    }

    /// The `KONCLUDE_BIN` override wins and is accepted on mere file
    /// presence (the caller asserts it's the binary they want).
    #[test]
    fn resolve_prefers_env_override() {
        let tmp = tempdir();
        let bin = tmp.join("my-konclude");
        fs::write(&bin, b"").expect("write fake binary");
        let resolved = resolve_binary(&tmp, Some(bin.clone().into_os_string()), None);
        assert_eq!(resolved.as_deref(), Some(bin.as_path()));
        cleanup(&tmp);
    }

    /// An empty `KONCLUDE_BIN` is ignored (treated as unset), and a
    /// non-existent override path does not resolve.
    #[test]
    fn resolve_ignores_empty_or_missing_override() {
        let tmp = tempdir();
        assert!(resolve_binary(&tmp, Some(OsString::new()), None).is_none());
        assert!(
            resolve_binary(&tmp, Some(OsString::from("/no/such/Konclude")), None).is_none(),
            "a non-file override must not resolve"
        );
        cleanup(&tmp);
    }

    /// A corpus-local `.konclude/<binary>` install resolves with no env
    /// or PATH set.
    #[test]
    fn resolve_finds_corpus_local_install() {
        let tmp = tempdir();
        let dir = tmp.join(".konclude");
        fs::create_dir_all(&dir).expect("create .konclude");
        let bin = dir.join(KONCLUDE_BINARY_NAME);
        fs::write(&bin, b"").expect("write fake binary");
        let resolved = resolve_binary(&tmp, None, None);
        assert_eq!(resolved.as_deref(), Some(bin.as_path()));
        cleanup(&tmp);
    }

    /// A `Konclude` executable on `PATH` resolves when neither the env
    /// override nor the corpus-local install is present.
    #[test]
    fn resolve_searches_path() {
        let tmp = tempdir();
        let bindir = tmp.join("bin");
        fs::create_dir_all(&bindir).expect("create bin dir");
        let bin = bindir.join(KONCLUDE_BINARY_NAME);
        make_executable(&bin);
        // Build a PATH with an unrelated dir first to prove we scan.
        let path_var =
            std::env::join_paths([tmp.join("empty"), bindir.clone()]).expect("join_paths");
        let resolved = resolve_binary(&tmp, None, Some(path_var));
        assert_eq!(resolved.as_deref(), Some(bin.as_path()));
        cleanup(&tmp);
    }

    #[test]
    fn unique_temp_paths_differ() {
        let a = unique_temp_path("konclude-out", "owx");
        let b = unique_temp_path("konclude-out", "owx");
        assert_ne!(a, b, "monotonic counter must disambiguate temp paths");
        assert!(a.extension().is_some_and(|e| e == "owx"));
    }

    #[cfg(unix)]
    #[test]
    fn classification_requires_an_explicit_consistency_verdict() {
        for verdict in ["false", "true", "unknown", "missing", "error"] {
            let directory = tempdir();
            let binary = directory.join("Konclude");
            make_executable(&binary);
            // Classification succeeds even for an inconsistent source, just
            // like the real CLI. It must never supply the consistency verdict.
            fs::write(
                &binary,
                format!(
                    r#"#!/bin/sh
operation="$1"
shift
while [ "$#" -gt 0 ]; do
    case "$1" in
        -o) output="$2"; shift 2 ;;
        *) shift ;;
    esac
done
if [ "$operation" = consistency ]; then
    case '{verdict}' in
        error) exit 7 ;;
        missing) exit 0 ;;
        *) printf '%s\n' '{verdict}' > "$output" ;;
    esac
else
    printf '%s\n' 'Ontology(SubClassOf(<urn:A> <urn:B>))' > "$output"
fi
"#
                ),
            )
            .unwrap();
            let invocation = KoncludeInvocation {
                binary,
                workers: Some("1".into()),
            };
            let result = invocation.classify_facts(&directory.join("input.ofn"));
            match verdict {
                "false" => {
                    let facts = result.unwrap();
                    assert_eq!(facts.consistency, Consistency::Inconsistent);
                    assert!(facts.subsumptions.is_empty());
                    assert!(facts.unsatisfiable.is_empty());
                }
                "true" => {
                    let facts = result.unwrap();
                    assert_eq!(facts.consistency, Consistency::Consistent);
                    assert!(
                        facts
                            .subsumptions
                            .contains(&("urn:A".into(), "urn:B".into()))
                    );
                }
                _ => assert!(result.is_err(), "{verdict} must fail closed"),
            }
            cleanup(&directory);
        }
    }

    #[test]
    fn facts_from_taxonomy_extracts_subsumptions_equivalence_and_unsat() {
        // Build a synthetic "emitted taxonomy" ontology programmatically so the
        // pure extraction is tested without depending on any external reasoner.
        let mut o = Ontology::new();
        let cat = o.interner_mut().intern_concept("http://ex#Cat");
        let animal = o.interner_mut().intern_concept("http://ex#Animal");
        let puma = o.interner_mut().intern_concept("http://ex#Puma");
        let cougar = o.interner_mut().intern_concept("http://ex#Cougar");
        let square = o.interner_mut().intern_concept("http://ex#Square");
        // owl:Nothing surfaced as a *named* class (a parser may do this) — must
        // fold to the unsatisfiable set, not a literal "Nothing" edge.
        let nothing = o.interner_mut().intern_concept(OWL_NOTHING);
        let thing = o.interner_mut().intern_concept(OWL_THING);

        o.add_axiom(Axiom::SubClassOf(
            Concept::named(cat),
            Concept::named(animal),
        ));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(puma),
            Concept::named(cougar),
        ]));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(square),
            Concept::named(nothing),
        ));
        // Trivial: Cat ⊑ owl:Thing must be dropped.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(cat),
            Concept::named(thing),
        ));

        let facts = facts_from_taxonomy(&o, true);
        assert_eq!(facts.consistency, Consistency::Consistent);
        assert!(
            facts
                .subsumptions
                .contains(&("http://ex#Cat".into(), "http://ex#Animal".into()))
        );
        assert!(
            facts
                .subsumptions
                .contains(&("http://ex#Puma".into(), "http://ex#Cougar".into()))
        );
        assert!(
            facts
                .subsumptions
                .contains(&("http://ex#Cougar".into(), "http://ex#Puma".into()))
        );
        assert!(facts.unsatisfiable.contains("http://ex#Square"));
        // No trivial owl:Thing edge, no literal Nothing edge.
        assert!(
            !facts
                .subsumptions
                .contains(&("http://ex#Cat".into(), "Thing".into()))
        );
        assert!(!facts.subsumptions.iter().any(|(_, p)| p == "Nothing"));
    }

    #[test]
    fn parse_taxonomy_bytes_round_trips_ofn_and_owlxml() {
        // OFN
        let ofn = "Ontology(SubClassOf(<http://ex#A> <http://ex#B>))";
        let from_ofn = parse_taxonomy_bytes(ofn.as_bytes()).expect("OFN should parse");
        let facts = facts_from_taxonomy(&from_ofn, true);
        assert!(
            facts
                .subsumptions
                .contains(&("http://ex#A".into(), "http://ex#B".into())),
            "OFN path: got {:?}",
            facts.subsumptions
        );

        // OWL/XML
        let owx = r#"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex">
  <SubClassOf>
    <Class IRI="http://ex#A"/>
    <Class IRI="http://ex#B"/>
  </SubClassOf>
</Ontology>"#;
        let from_owx = parse_taxonomy_bytes(owx.as_bytes()).expect("OWL/XML should parse");
        let facts = facts_from_taxonomy(&from_owx, true);
        assert!(
            facts
                .subsumptions
                .contains(&("http://ex#A".into(), "http://ex#B".into())),
            "OWL/XML path: got {:?}",
            facts.subsumptions
        );
    }

    #[test]
    fn parse_taxonomy_bytes_rejects_garbage() {
        assert!(parse_taxonomy_bytes(b"\x00not an ontology\xff").is_err());
    }

    // ---- test helpers (mirror hermit.rs) ----

    fn make_executable(path: &Path) {
        fs::write(path, b"#!/bin/sh\nexit 0\n").expect("write fake binary");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mut perms = fs::metadata(path).expect("stat").permissions();
            perms.set_mode(0o755);
            fs::set_permissions(path, perms).expect("chmod");
        }
    }

    fn tempdir() -> PathBuf {
        use std::sync::atomic::{AtomicU64, Ordering};
        static SEQ: AtomicU64 = AtomicU64::new(0);
        let pid = std::process::id();
        let seq = SEQ.fetch_add(1, Ordering::Relaxed);
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let dir = std::env::temp_dir().join(format!("sroiq-bench-konclude-{pid}-{seq}-{nanos}"));
        fs::create_dir_all(&dir).expect("create temp dir");
        dir
    }

    fn cleanup(p: &Path) {
        let _ = fs::remove_dir_all(p);
    }
}
