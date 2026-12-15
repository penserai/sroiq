//! Subprocess-driven ELK invocation helper.
//!
//! Phase 15 follow-up — mirrors `hermit.rs` but routes through ELK,
//! the Manchester EL-profile reasoner. ELK is the EL specialist's
//! reference implementation; on EL-eligible ontologies we want to
//! beat it.
//!
//! ELK only handles the OWL 2 EL profile. On non-EL fixtures (e.g.
//! pizza, which uses ∀ and ⊔), ELK either errors or produces a
//! partial classification. The wall-clock measurement is still
//! meaningful — both reasoners pay the same parse + load cost — but
//! the resulting hierarchy is incomplete.
//!
//! ## Layout
//!
//! Same `corpus/.hermit/` directory used by `HermitInvocation`. The
//! gradle resolver in `corpus/scripts/hermit-deps/` pulls
//! `io.github.liveontologies:elk-owlapi:0.6.0` alongside HermiT, so
//! one `download-hermit.sh` populates everything both invocations
//! need. The driver source lives at `corpus/scripts/ElkDriver.java`.

use sroiq_conformance::canonical::CanonicalFacts;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

/// A detected ELK installation rooted at `<corpus_root>/.hermit/`
/// (shared with HermiT — both reasoners pull from the same Gradle-
/// resolved jar pool).
///
/// Construct via [`ElkInvocation::detect`]; returns `None` when the
/// ELK jars are missing so the bench binary can degrade gracefully.
#[derive(Clone, Debug)]
pub struct ElkInvocation {
    /// Directory holding the ELK + OWLAPI jar tree, plus (after
    /// staleness compile) `ElkDriver.class`.
    pub jar_dir: PathBuf,
    /// Path to `ElkDriver.java`.
    pub driver_source: PathBuf,
}

impl ElkInvocation {
    /// Look for a usable ELK installation under `<corpus_root>/.hermit/`.
    /// Returns `Some` only when at least one `elk-*.jar` is present.
    /// The driver `.class` is allowed to be missing (compiled on demand).
    #[must_use]
    pub fn detect(corpus_root: &Path) -> Option<Self> {
        let jar_dir = corpus_root.join(".hermit");
        if !jar_dir.is_dir() {
            return None;
        }
        let has_elk = std::fs::read_dir(&jar_dir).ok()?.any(|entry| {
            entry
                .ok()
                .and_then(|e| e.file_name().into_string().ok())
                .is_some_and(|name| name.starts_with("elk-") && name.ends_with(".jar"))
        });
        if !has_elk {
            return None;
        }
        let driver_source = corpus_root.join("scripts").join("ElkDriver.java");
        Some(Self {
            jar_dir,
            driver_source,
        })
    }

    /// Path to the compiled driver class file.
    #[must_use]
    pub fn driver_class(&self) -> PathBuf {
        self.jar_dir.join("ElkDriver.class")
    }

    /// Run `javac` if `ElkDriver.class` is missing or older than the
    /// source.
    ///
    /// # Errors
    ///
    /// Returns `Err` if `javac` exits non-zero or fails to spawn.
    pub fn ensure_driver_compiled(&self) -> std::io::Result<()> {
        if !self.driver_source.is_file() {
            return Ok(());
        }
        if !needs_recompile(&self.driver_source, &self.driver_class()) {
            return Ok(());
        }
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
                "javac for ElkDriver failed (exit {status})",
            )));
        }
        Ok(())
    }

    /// Invoke `ElkDriver` on `ofn_path`, returning wall-clock duration.
    ///
    /// # Errors
    ///
    /// - `javac` failure during the staleness recompile.
    /// - `java` failure to spawn.
    /// - Non-zero `java` exit; the captured stderr is propagated.
    pub fn classify_timed(&self, ofn_path: &Path) -> std::io::Result<Duration> {
        self.ensure_driver_compiled()?;
        let classpath = self.full_classpath();
        let start = Instant::now();
        let output = Command::new(crate::java::tool("java"))
            .arg("-cp")
            .arg(&classpath)
            .arg("ElkDriver")
            .arg(ofn_path)
            .output()?;
        let elapsed = start.elapsed();
        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            return Err(std::io::Error::other(format!(
                "ElkDriver failed (exit {}): {}",
                output.status, stderr,
            )));
        }
        Ok(elapsed)
    }

    /// Classify `ofn_path` with ELK and parse its inferred taxonomy into
    /// [`CanonicalFacts`]. `ElkDriver` emits the same canonical-facts format as
    /// `HermitDriver`, so this is a capture-and-parse.
    ///
    /// NOTE: ELK is an EL-profile reasoner; on non-EL inputs it returns a
    /// *partial* classification, so as an oracle voter it will legitimately
    /// show low recall (missing subsumptions) on non-EL fixtures — that is real
    /// signal, not a bug. It stays sound, so it should never be *spurious*.
    ///
    /// # Errors
    ///
    /// - `javac`/`java` spawn or non-zero exit (captured stderr propagated).
    /// - The driver's stdout fails to parse as canonical facts.
    pub fn classify_facts(&self, ofn_path: &Path) -> std::io::Result<CanonicalFacts> {
        self.ensure_driver_compiled()?;
        let classpath = self.full_classpath();
        let output = Command::new(crate::java::tool("java"))
            .arg("-cp")
            .arg(&classpath)
            .arg("ElkDriver")
            .arg(ofn_path)
            .output()?;
        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            return Err(std::io::Error::other(format!(
                "ElkDriver failed (exit {}): {}",
                output.status, stderr,
            )));
        }
        String::from_utf8_lossy(&output.stdout)
            .parse::<CanonicalFacts>()
            .map_err(|e| std::io::Error::other(format!("parse ElkDriver canonical output: {e}")))
    }

    /// Same shape as `HermitInvocation::full_classpath`: every `*.jar`
    /// in `jar_dir` plus the directory itself. ELK + HermiT share the
    /// pool; entries are sorted lexicographically so the OWLAPI
    /// Injector resolves META-INF/services binding deterministically
    /// (when both 5.1.9 and 5.1.20 are present, sorted order keeps
    /// 5.1.9 first across runs and avoids a non-reproducible
    /// `NullPointerException` in `OWLManager.createOWLOntologyManager`
    /// from filesystem-order classpath surprises).
    fn full_classpath(&self) -> std::ffi::OsString {
        let mut entries: Vec<PathBuf> = Vec::new();
        if let Ok(read_dir) = std::fs::read_dir(&self.jar_dir) {
            for entry in read_dir.flatten() {
                let path = entry.path();
                if path.extension().is_some_and(|ext| ext == "jar") {
                    entries.push(path);
                }
            }
        }
        entries.sort();
        entries.push(self.jar_dir.clone());
        classpath(&entries)
    }
}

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

fn needs_recompile(source: &Path, target: &Path) -> bool {
    let Ok(target_meta) = std::fs::metadata(target) else {
        return true;
    };
    let Ok(source_meta) = std::fs::metadata(source) else {
        return false;
    };
    let (Ok(target_time), Ok(source_time)) = (target_meta.modified(), source_meta.modified())
    else {
        return true;
    };
    source_time > target_time
}
