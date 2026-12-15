//! Subprocess-driven HermiT invocation helper.
//!
//! Phase 15 chunk 2 (PLAN §15) — wraps the `HermitDriver` Java
//! program already shipped under `sroiq/corpus/scripts/` so the
//! `bench-vs-hermit` binary can shell out to HermiT once per fixture
//! and capture wall-clock timings.
//!
//! ## Why a subprocess
//!
//! HermiT is a Java library; bridging into the JVM in-process would
//! require JNI and would distort the comparison even more than the
//! cold-start subprocess does. The subprocess path is also what real
//! external users of HermiT pay (the official CLI is itself a
//! `java -jar`), so the timing it produces is honest about that
//! cost.
//!
//! ## Mirroring `regen-expected.sh`
//!
//! The Java classpath assembly mirrors `sroiq/corpus/scripts/
//! regen-expected.sh` byte-for-byte:
//!
//! ```text
//! java -cp <hermit_jar>:<owlapi_jar>:<hermit_dir> HermitDriver <ofn>
//! ```
//!
//! ## What lives in `.hermit/`
//!
//! The `download-hermit.sh` script populates `corpus/.hermit/` with
//! `HermiT.jar` and `owlapi.jar`. The driver's compiled `.class`
//! file is *not* downloaded — `regen-expected.sh` compiles it on
//! demand from `sroiq/corpus/scripts/HermitDriver.java` whenever
//! the source is newer than the cached `.class`. We reproduce that
//! staleness check here so a developer running the bench binary
//! after pulling fresh source doesn't need to manually invoke
//! `regen-expected.sh` first.

use sroiq_conformance::canonical::CanonicalFacts;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

/// A detected HermiT installation rooted at `<corpus_root>/.hermit/`.
///
/// Construct via [`HermitInvocation::detect`]; the call returns
/// `None` when the jars are absent so the binary can degrade
/// gracefully on hosts without HermiT (CI environments without
/// Java, fresh checkouts that haven't run `download-hermit.sh`,
/// etc.).
///
/// # Examples
///
/// ```no_run
/// use std::path::Path;
/// use sroiq_bench::hermit::HermitInvocation;
///
/// let corpus = Path::new("/path/to/sroiq/corpus");
/// match HermitInvocation::detect(corpus) {
///     Some(hermit) => {
///         let dur = hermit
///             .classify_timed(Path::new("/path/to/ontology.ofn"))
///             .expect("HermiT must succeed");
///         println!("HermiT classified in {dur:?}");
///     }
///     None => println!("HermiT not installed; skipping"),
/// }
/// ```
#[derive(Clone, Debug)]
pub struct HermitInvocation {
    /// Directory holding `HermiT.jar`, `owlapi.jar`, and (after
    /// staleness compile) `HermitDriver.class`.
    pub jar_dir: PathBuf,
    /// Path to the `HermitDriver.java` source. Used by the staleness
    /// check in [`HermitInvocation::classify_timed`] to decide
    /// whether to re-`javac` before invoking the driver.
    pub driver_source: PathBuf,
}

impl HermitInvocation {
    /// Look for a usable HermiT installation under `<corpus_root>/
    /// .hermit/`. Returns `Some` only when both `HermiT.jar` and
    /// `owlapi.jar` are present; the driver `.class` is allowed to
    /// be missing (it'll be compiled on demand).
    ///
    /// `corpus_root` is typically `sroiq/corpus/`, but the helper
    /// stays agnostic to the layout above the `.hermit/` directory
    /// so test fixtures can pass any temp dir.
    #[must_use]
    pub fn detect(corpus_root: &Path) -> Option<Self> {
        let jar_dir = corpus_root.join(".hermit");
        let hermit_jar = jar_dir.join("HermiT.jar");
        let owlapi_jar = jar_dir.join("owlapi.jar");
        if !hermit_jar.is_file() || !owlapi_jar.is_file() {
            return None;
        }
        let driver_source = corpus_root.join("scripts").join("HermitDriver.java");
        Some(Self {
            jar_dir,
            driver_source,
        })
    }

    /// Path to the HermiT distribution jar.
    #[must_use]
    pub fn hermit_jar(&self) -> PathBuf {
        self.jar_dir.join("HermiT.jar")
    }

    /// Path to the OWLAPI distribution jar (HermiT's runtime
    /// dependency).
    #[must_use]
    pub fn owlapi_jar(&self) -> PathBuf {
        self.jar_dir.join("owlapi.jar")
    }

    /// Path to the compiled driver class file. May not exist; see
    /// [`HermitInvocation::ensure_driver_compiled`].
    #[must_use]
    pub fn driver_class(&self) -> PathBuf {
        self.jar_dir.join("HermitDriver.class")
    }

    /// Run `javac` if `HermitDriver.class` is missing or older than
    /// the corresponding `.java` source, mirroring the staleness
    /// check in `regen-expected.sh`. A missing source file is a
    /// no-op so `detect`-was-`Some` plus a working pre-compiled
    /// `.class` keeps working on stripped distributions.
    ///
    /// # Errors
    ///
    /// Returns `Err` if `javac` exits non-zero or fails to spawn.
    pub fn ensure_driver_compiled(&self) -> std::io::Result<()> {
        if !self.driver_source.is_file() {
            // No source to compile from — assume the .class is
            // already present (or the caller will get a clean
            // ClassNotFoundException downstream).
            return Ok(());
        }
        if !needs_recompile(&self.driver_source, &self.driver_class()) {
            return Ok(());
        }
        // Same classpath shape as `classify_timed`: every `*.jar` in
        // jar_dir plus the canonical HermiT/OWLAPI entries. OWLAPI 5+
        // declares `IRI extends org.apache.commons.rdf.api.IRI`, so
        // javac fails to resolve `IRI` without the commons-rdf-api jar
        // visible — the gradle-driven download includes it; the auto-
        // glob picks it up.
        let classpath = self.full_classpath();
        let status = Command::new(crate::java::tool("javac"))
            .arg("-cp")
            .arg(&classpath)
            .arg("-d")
            .arg(&self.jar_dir)
            .arg(&self.driver_source)
            .status()?;
        if !status.success() {
            return Err(std::io::Error::other(format!(
                "javac for HermitDriver failed (exit {status})",
            )));
        }
        Ok(())
    }

    /// Invoke `HermitDriver` on `ofn_path`, capturing stdout (so the
    /// classification actually runs end-to-end). Wall-clock-times
    /// the subprocess from spawn to exit.
    ///
    /// JVM startup and OWLAPI parse are *included* in the returned
    /// duration. That's deliberate: the bench binary documents this
    /// in its markdown output. A future "warm" mode that excludes
    /// startup belongs to Phase 15 chunk 3.
    ///
    /// # Errors
    ///
    /// - `javac` failure during the staleness recompile.
    /// - `java` failure to spawn.
    /// - Non-zero `java` exit; the captured stderr is propagated in
    ///   the returned error.
    pub fn classify_timed(&self, ofn_path: &Path) -> std::io::Result<Duration> {
        self.ensure_driver_compiled()?;
        let classpath = self.full_classpath();
        let start = Instant::now();
        let output = Command::new(crate::java::tool("java"))
            .arg("-cp")
            .arg(&classpath)
            .arg("HermitDriver")
            .arg(ofn_path)
            .output()?;
        let elapsed = start.elapsed();
        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            return Err(std::io::Error::other(format!(
                "HermitDriver failed (exit {}): {}",
                output.status, stderr,
            )));
        }
        Ok(elapsed)
    }

    /// Classify `ofn_path` with HermiT and parse its inferred taxonomy into
    /// [`CanonicalFacts`] (consistency + unsatisfiable classes + direct
    /// subsumptions, short-named). `HermitDriver` already prints exactly the
    /// canonical-facts format `corpus/<name>/expected.txt` uses, so this is a
    /// capture-and-parse — the same output that seeds the differential corpus,
    /// now available in-process to feed the majority-vote oracle as a voter.
    ///
    /// Convert to an oracle voter with
    /// `sroiq_conformance::oracle::ReasonerVerdict::from_canonical_facts("hermit", &facts)`.
    ///
    /// # Errors
    ///
    /// - `javac` failure during the staleness recompile, or `java` spawn failure.
    /// - Non-zero `java` exit (captured stderr propagated).
    /// - The driver's stdout fails to parse as canonical facts.
    pub fn classify_facts(&self, ofn_path: &Path) -> std::io::Result<CanonicalFacts> {
        self.ensure_driver_compiled()?;
        let classpath = self.full_classpath();
        let output = Command::new(crate::java::tool("java"))
            .arg("-cp")
            .arg(&classpath)
            .arg("HermitDriver")
            .arg(ofn_path)
            .output()?;
        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            return Err(std::io::Error::other(format!(
                "HermitDriver failed (exit {}): {}",
                output.status, stderr,
            )));
        }
        String::from_utf8_lossy(&output.stdout)
            .parse::<CanonicalFacts>()
            .map_err(|e| std::io::Error::other(format!("parse HermitDriver canonical output: {e}")))
    }

    /// Assemble the classpath used by both `javac` (compile-time) and
    /// `java` (runtime): every `*.jar` in `jar_dir` plus the directory
    /// itself (for `HermitDriver.class`). Auto-globbing avoids
    /// hard-coding the OWLAPI transitive deps, which the gradle-driven
    /// download script materialises as a flat directory of versioned
    /// jars (commons-rdf-api, slf4j, caffeine, guava, hppcrt, ...).
    fn full_classpath(&self) -> std::ffi::OsString {
        let mut others: Vec<PathBuf> = Vec::new();
        if let Ok(read_dir) = std::fs::read_dir(&self.jar_dir) {
            for entry in read_dir.flatten() {
                let path = entry.path();
                if path.extension().is_some_and(|ext| ext == "jar")
                    && path != self.hermit_jar()
                    && path != self.owlapi_jar()
                {
                    others.push(path);
                }
            }
        }
        // Sort lexicographically so OWLAPI's META-INF/services
        // injector resolves to the same provider across runs. Without
        // this, filesystem-order classpath surprises produce
        // intermittent NPEs in `OWLManager.createOWLOntologyManager`
        // when multiple OWLAPI minor versions co-exist on the
        // classpath (e.g. HermiT 5.1.9 + ELK 5.1.20 in the shared
        // jar pool).
        others.sort();
        let mut entries: Vec<PathBuf> = vec![self.hermit_jar(), self.owlapi_jar()];
        entries.extend(others);
        entries.push(self.jar_dir.clone());
        classpath(&entries)
    }
}

/// Build a platform-specific classpath string. Unix uses `:`,
/// Windows uses `;`. Matches `regen-expected.sh` on Unix.
fn classpath(entries: &[PathBuf]) -> std::ffi::OsString {
    #[cfg(windows)]
    const SEP: char = ';';
    #[cfg(not(windows))]
    const SEP: char = ':';

    let mut out = std::ffi::OsString::new();
    for (i, entry) in entries.iter().enumerate() {
        if i > 0 {
            out.push(SEP.to_string());
        }
        out.push(entry);
    }
    out
}

/// Returns `true` if `target` is missing or strictly older than
/// `source`. Mirrors the `[ "$src" -nt "$tgt" ]` semantics in
/// `regen-expected.sh`.
fn needs_recompile(source: &Path, target: &Path) -> bool {
    let Ok(target_meta) = std::fs::metadata(target) else {
        return true;
    };
    let Ok(source_meta) = std::fs::metadata(source) else {
        // No source either — nothing we can do; defer to the
        // caller, who will surface a more useful error if the
        // class is also absent.
        return false;
    };
    let target_mtime = target_meta.modified().ok();
    let source_mtime = source_meta.modified().ok();
    match (source_mtime, target_mtime) {
        (Some(s), Some(t)) => s > t,
        // If either filesystem can't report mtime, conservatively
        // recompile — a redundant `javac` call is cheap compared to
        // running with a stale driver.
        _ => true,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    /// `detect` returns `None` for an empty temp directory: no
    /// `.hermit/` subtree, no jars.
    #[test]
    fn detect_returns_none_when_jars_missing() {
        let tmp = tempdir();
        assert!(
            HermitInvocation::detect(&tmp).is_none(),
            "expected None for empty corpus root {tmp:?}"
        );
        cleanup(&tmp);
    }

    /// `detect` returns `Some` once both jars exist (even as empty
    /// placeholder files — the helper doesn't validate jar
    /// contents, only presence).
    #[test]
    fn detect_returns_some_when_jars_present() {
        let tmp = tempdir();
        let jar_dir = tmp.join(".hermit");
        fs::create_dir_all(&jar_dir).expect("create .hermit");
        fs::write(jar_dir.join("HermiT.jar"), b"").expect("write HermiT.jar");
        fs::write(jar_dir.join("owlapi.jar"), b"").expect("write owlapi.jar");
        let detected = HermitInvocation::detect(&tmp);
        assert!(
            detected.is_some(),
            "expected Some for populated corpus root {tmp:?}"
        );
        let inv = detected.expect("just asserted Some");
        assert_eq!(inv.jar_dir, jar_dir);
        assert_eq!(inv.hermit_jar(), jar_dir.join("HermiT.jar"));
        assert_eq!(inv.owlapi_jar(), jar_dir.join("owlapi.jar"));
        cleanup(&tmp);
    }

    /// Allocate a unique temp directory under `std::env::temp_dir()`
    /// without pulling in a heavyweight dependency. Tests are
    /// single-threaded with respect to a given path because the
    /// suffix combines pid + nanos.
    fn tempdir() -> PathBuf {
        use std::sync::atomic::{AtomicU64, Ordering};
        static SEQ: AtomicU64 = AtomicU64::new(0);
        let pid = std::process::id();
        let seq = SEQ.fetch_add(1, Ordering::Relaxed);
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let dir = std::env::temp_dir().join(format!("sroiq-bench-hermit-{pid}-{seq}-{nanos}"));
        std::fs::create_dir_all(&dir).expect("create temp dir");
        dir
    }

    fn cleanup(p: &Path) {
        let _ = std::fs::remove_dir_all(p);
    }
}
