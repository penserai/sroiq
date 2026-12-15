//! Invoke the pinned Openllet OWLAPI driver for fresh reference results.
use sroiq_conformance::canonical::CanonicalFacts;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

#[derive(Clone, Debug)]
pub struct OpenlletInvocation {
    jar_dir: PathBuf,
    driver_source: PathBuf,
    timeout: Duration,
}

impl OpenlletInvocation {
    #[must_use]
    pub fn detect(corpus: &Path) -> Option<Self> {
        let jar_dir = corpus.join(".openllet");
        let installed = std::fs::read_dir(&jar_dir).ok()?.flatten().any(|entry| {
            entry
                .file_name()
                .to_string_lossy()
                .starts_with("openllet-owlapi-")
                && entry.path().extension().is_some_and(|ext| ext == "jar")
        });
        installed.then(|| Self {
            jar_dir,
            driver_source: corpus.join("scripts/OpenlletDriver.java"),
            timeout: Duration::from_secs(60),
        })
    }

    #[must_use]
    pub fn with_timeout(mut self, timeout: Duration) -> Self {
        self.timeout = timeout;
        self
    }

    pub fn classify_facts(&self, ontology: &Path) -> std::io::Result<CanonicalFacts> {
        let mut jars: Vec<_> = std::fs::read_dir(&self.jar_dir)?
            .filter_map(Result::ok)
            .map(|entry| entry.path())
            .filter(|path| path.extension().is_some_and(|ext| ext == "jar"))
            .collect();
        // Put the OWLAPI distribution before component jars, matching
        // the HermiT driver and avoiding service-provider class skew.
        jars.sort_by_key(|path| {
            (
                !path
                    .file_name()
                    .unwrap_or_default()
                    .to_string_lossy()
                    .starts_with("owlapi-distribution-"),
                path.clone(),
            )
        });
        jars.push(self.jar_dir.clone());
        let classpath = std::env::join_paths(jars)
            .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidInput, e))?;
        let class = self.jar_dir.join("OpenlletDriver.class");
        let compiled_at = class.metadata().and_then(|m| m.modified()).ok();
        let source_at = self.driver_source.metadata()?.modified()?;
        if compiled_at.is_none_or(|time| time < source_at) {
            let output = crate::process::output(
                Command::new(crate::java::tool("javac"))
                    .arg("-cp")
                    .arg(&classpath)
                    .arg("-d")
                    .arg(&self.jar_dir)
                    .arg(&self.driver_source),
                self.timeout,
            )?;
            if !output.status.success() {
                return Err(std::io::Error::other(format!(
                    "OpenlletDriver compilation failed: {}",
                    String::from_utf8_lossy(&output.stderr)
                )));
            }
        }
        let output = crate::process::output(
            Command::new(crate::java::tool("java"))
                .arg("-cp")
                .arg(&classpath)
                .arg("OpenlletDriver")
                .arg(ontology),
            self.timeout,
        )?;
        if !output.status.success() {
            return Err(std::io::Error::other(format!(
                "OpenlletDriver failed ({}): {}",
                output.status,
                String::from_utf8_lossy(&output.stderr)
            )));
        }
        String::from_utf8_lossy(&output.stdout)
            .parse()
            .map_err(|e| std::io::Error::other(format!("invalid Openllet facts: {e}")))
    }
}
