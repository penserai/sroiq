//! Resolve a real JDK instead of accidentally invoking the macOS launcher stub.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

fn home_candidates() -> Vec<PathBuf> {
    let mut homes = Vec::new();
    for variable in ["SROIQ_JAVA_HOME", "JAVA_HOME"] {
        if let Some(home) = std::env::var_os(variable) {
            homes.push(PathBuf::from(home));
        }
    }
    if cfg!(target_os = "macos") {
        // Homebrew formulae are keg-only because macOS ships launcher stubs.
        // Prefer the long-term-support JDK used to qualify the OWLAPI drivers.
        for prefix in ["/opt/homebrew", "/usr/local"] {
            homes.push(Path::new(prefix).join("opt/openjdk@17/libexec/openjdk.jdk/Contents/Home"));
            homes.push(Path::new(prefix).join("opt/openjdk/libexec/openjdk.jdk/Contents/Home"));
        }
    }
    homes
}

fn from_homes(tool: &str, homes: impl IntoIterator<Item = PathBuf>) -> Option<PathBuf> {
    homes
        .into_iter()
        .map(|home| home.join("bin").join(tool))
        .find(|candidate| candidate.is_file())
}

pub(crate) fn tool(name: &str) -> PathBuf {
    from_homes(name, home_candidates()).unwrap_or_else(|| PathBuf::from(name))
}

pub(crate) fn available() -> bool {
    crate::process::output(
        Command::new(tool("java")).arg("-version"),
        Duration::from_secs(5),
    )
    .is_ok_and(|output| output.status.success())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn candidate_resolution_prefers_the_first_home_with_the_requested_tool() {
        let root = std::env::temp_dir().join(format!(
            "sroiq-java-resolution-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let missing = root.join("missing");
        let present = root.join("present");
        std::fs::create_dir_all(present.join("bin")).unwrap();
        std::fs::write(present.join("bin/java"), b"").unwrap();
        assert_eq!(
            from_homes("java", [missing, present.clone()]),
            Some(present.join("bin/java"))
        );
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn installed_runtime_is_executable_when_available_reports_true() {
        if available() {
            let output = Command::new(tool("java")).arg("-version").output().unwrap();
            assert!(output.status.success());
        }
    }
}
