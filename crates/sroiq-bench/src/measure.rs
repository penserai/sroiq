//! Wall-clock and OS peak-RSS measurement of an isolated worker process.
//!
//! `measure_to_files` preserves the timed worker's canonical result and stderr
//! for correctness-coupled acceptance. `measure` discards both streams. Files
//! avoid pipe-buffer deadlocks when a worker produces a large taxonomy.
//!
//! RSS comes from `wait4(2)` accounting for the worker and its waited children;
//! it is not simultaneous aggregate process-tree memory. Timeout measurements
//! can omit unreaped descendant usage. macOS reports bytes; Linux kibibytes.
//! Every worker has a new process group so a deadline also kills nested JVMs.

use std::process::{Command, ExitStatus, Stdio};
use std::time::{Duration, Instant};

/// One measured run of a child process.
#[derive(Clone, Copy, Debug)]
pub struct Measured {
    /// Spawn-to-exit wall-clock time.
    pub wall: Duration,
    /// Peak resident set size of the child, in bytes.
    pub peak_rss_bytes: u64,
    /// The child's exit status.
    pub status: ExitStatus,
    /// `true` if the child was SIGKILL'd for exceeding the timeout.
    pub timed_out: bool,
}

impl Measured {
    /// Did the child exit 0 (and not time out)?
    pub fn ok(&self) -> bool {
        !self.timed_out && self.status.success()
    }
}

/// Spawn `cmd`, wait for it (SIGKILL after `timeout` if set), and return its
/// wall time + peak RSS. Child stdio is redirected to null (see module docs).
/// Unix-only (uses `wait4`). A timed-out run still returns `Measured` with
/// `timed_out = true` and the RSS the child reached before the kill.
///
/// `unsafe` is unavoidable here: `wait4`/`kill` are libc FFI with no safe
/// std equivalent that also yields the child's `rusage`. Each call site
/// carries its own SAFETY note.
#[cfg(unix)]
#[allow(unsafe_code)]
pub fn measure(cmd: &mut Command, timeout: Option<Duration>) -> std::io::Result<Measured> {
    cmd.stdout(Stdio::null()).stderr(Stdio::null());
    measure_redirected(cmd, timeout)
}

/// Measure a reasoning worker while preserving its canonical result and diagnostics.
/// The child owns a new process group; a deadline kills nested reference JVMs too.
/// RSS is the OS wait4 high-water accounting, not aggregate simultaneous tree memory.
#[cfg(unix)]
pub fn measure_to_files(
    cmd: &mut Command,
    timeout: Option<Duration>,
    stdout: &std::path::Path,
    stderr: &std::path::Path,
) -> std::io::Result<Measured> {
    cmd.stdout(std::fs::File::create(stdout)?)
        .stderr(std::fs::File::create(stderr)?);
    measure_redirected(cmd, timeout)
}

#[cfg(unix)]
#[allow(unsafe_code)]
fn measure_redirected(cmd: &mut Command, timeout: Option<Duration>) -> std::io::Result<Measured> {
    use std::os::unix::process::{CommandExt, ExitStatusExt};

    cmd.stdin(Stdio::null()).process_group(0);

    let start = Instant::now();
    let child = cmd.spawn()?;
    let pid = child.id() as libc::pid_t;
    // We reap via wait4 below; std's Child::drop does NOT reap on Unix, so
    // there is no double-wait.

    let mut raw_status: libc::c_int = 0;
    let mut ru: libc::rusage = unsafe { std::mem::zeroed() };
    let mut timed_out = false;

    loop {
        // SAFETY: `pid` is a child we spawned; out-pointers are valid locals.
        let r = unsafe { libc::wait4(pid, &mut raw_status, libc::WNOHANG, &mut ru) };
        if r == pid {
            break; // exited; ru is populated.
        }
        if r < 0 {
            let error = std::io::Error::last_os_error();
            if error.kind() == std::io::ErrorKind::Interrupted {
                continue;
            }
            return Err(error);
        }
        // r == 0: still running.
        if let Some(limit) = timeout
            && start.elapsed() >= limit
            && !timed_out
        {
            // SAFETY: kill a live child we own; then fall through to a blocking
            // reap so `ru` is filled and no zombie is left.
            unsafe { libc::kill(-pid, libc::SIGKILL) };
            timed_out = true;
            loop {
                // SAFETY: this is the same owned child and valid out-pointers.
                let r2 = unsafe { libc::wait4(pid, &mut raw_status, 0, &mut ru) };
                if r2 == pid {
                    break;
                }
                let error = std::io::Error::last_os_error();
                if error.kind() != std::io::ErrorKind::Interrupted {
                    return Err(error);
                }
            }
            break;
        }
        std::thread::sleep(Duration::from_millis(4));
    }
    let wall = start.elapsed();
    drop(child);

    // macOS: ru_maxrss is bytes. Linux/BSD: kibibytes.
    let maxrss = ru.ru_maxrss.max(0) as u64;
    let peak_rss_bytes = if cfg!(target_os = "macos") {
        maxrss
    } else {
        maxrss.saturating_mul(1024)
    };

    Ok(Measured {
        wall,
        peak_rss_bytes,
        status: ExitStatus::from_raw(raw_status),
        timed_out,
    })
}

/// Median of a non-empty slice of durations (lower-middle on even counts —
/// deterministic, matches the existing bench-vs-* convention).
pub fn median(samples: &[Duration]) -> Duration {
    assert!(!samples.is_empty(), "median of empty slice");
    let mut v: Vec<Duration> = samples.to_vec();
    v.sort_unstable();
    v[(v.len() - 1) / 2]
}

/// `(p25, median, p75)` of a non-empty slice — the IQR band the report shows so
/// single-run noise (±10% on small fixtures) is visible rather than hidden.
pub fn quartiles(samples: &[Duration]) -> (Duration, Duration, Duration) {
    assert!(!samples.is_empty(), "quartiles of empty slice");
    let mut v: Vec<Duration> = samples.to_vec();
    v.sort_unstable();
    let n = v.len();
    (
        v[n / 4],
        v[(n - 1) / 2],
        v[(3 * n) / 4 - usize::from(n.is_multiple_of(4))],
    )
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};
    static NEXT: AtomicU64 = AtomicU64::new(0);

    struct TestDir(std::path::PathBuf);
    impl Drop for TestDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
    struct OwnedChild(std::process::Child);
    impl Drop for OwnedChild {
        fn drop(&mut self) {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }

    fn terminal_ps(status: ExitStatus, stdout: &str, stderr: &str) -> Result<bool, String> {
        match (status.code(), stdout.trim(), stderr.trim()) {
            (Some(1), "", "") => Ok(true), // ps uses exit 1 for no matching PID
            (Some(0), state, "") if !state.is_empty() => Ok(state.starts_with('Z')),
            _ => Err(format!(
                "ps failed: status={status}, stdout={stdout:?}, stderr={stderr:?}"
            )),
        }
    }
    fn poll_exit(
        timeout: Duration,
        mut observe: impl FnMut() -> Result<bool, String>,
    ) -> Result<(), String> {
        let start = Instant::now();
        loop {
            if observe()? {
                return Ok(());
            }
            if start.elapsed() >= timeout {
                return Err("process remained live or exiting beyond cleanup deadline".into());
            }
            std::thread::sleep(
                Duration::from_millis(5).min(timeout.saturating_sub(start.elapsed())),
            );
        }
    }
    fn await_exit(pid: &str, timeout: Duration) -> Result<(), String> {
        let mut states = Vec::new();
        let result = poll_exit(timeout, || {
            let status = Command::new("ps")
                .args(["-o", "stat=", "-p", pid])
                .output()
                .map_err(|e| e.to_string())?;
            let stdout = String::from_utf8(status.stdout).map_err(|e| e.to_string())?;
            let stderr = String::from_utf8(status.stderr).map_err(|e| e.to_string())?;
            states.push(stdout.trim().to_owned());
            terminal_ps(status.status, &stdout, &stderr)
        });
        result.map_err(|e| format!("pid {pid}: {e}; observed states={states:?}"))
    }

    #[test]
    fn cleanup_poll_requires_terminal_state_and_reports_ps_errors() {
        use std::os::unix::process::ExitStatusExt;
        let ok = ExitStatus::from_raw(0);
        assert!(!terminal_ps(ok, "?E", "").unwrap());
        assert!(terminal_ps(ok, "Z+", "").unwrap());
        assert!(terminal_ps(ExitStatus::from_raw(1 << 8), "", "").unwrap());
        assert!(terminal_ps(ok, "", "").is_err());
        assert!(terminal_ps(ExitStatus::from_raw(2 << 8), "", "denied").is_err());
        let mut states = ["?E", "?E", "Z"].into_iter();
        poll_exit(Duration::from_secs(1), || {
            terminal_ps(ok, states.next().unwrap(), "")
        })
        .unwrap();
        assert!(poll_exit(Duration::ZERO, || terminal_ps(ok, "?E", "")).is_err());
        assert!(
            poll_exit(Duration::from_secs(1), || Err("ps unavailable".into()))
                .unwrap_err()
                .contains("ps unavailable")
        );
    }

    #[test]
    fn cleanup_poll_rejects_a_live_owned_child_then_accepts_its_exit() {
        let mut child = OwnedChild(Command::new("sleep").arg("30").spawn().unwrap());
        let pid = child.0.id().to_string();
        let result = await_exit(&pid, Duration::from_millis(40));
        assert!(result.is_err(), "live process incorrectly accepted");
        child.0.kill().unwrap();
        child.0.wait().unwrap();
        await_exit(&pid, Duration::from_secs(2)).unwrap();
    }

    #[test]
    fn captured_results_preserve_exit_status_and_kill_nested_children() {
        let dir = std::env::temp_dir().join(format!(
            "sroiq-measure-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir(&dir).unwrap();
        let _cleanup = TestDir(dir.clone());
        let stdout = dir.join("stdout");
        let stderr = dir.join("stderr");
        let result = measure_to_files(
            Command::new("sh").args(["-c", "printf facts; printf diagnostics >&2; exit 7"]),
            Some(Duration::from_secs(2)),
            &stdout,
            &stderr,
        )
        .unwrap();
        assert_eq!(result.status.code(), Some(7));
        assert!(!result.timed_out);
        assert_eq!(std::fs::read_to_string(&stdout).unwrap(), "facts");
        assert_eq!(std::fs::read_to_string(&stderr).unwrap(), "diagnostics");
        let result = measure_to_files(
            Command::new("sh").args(["-c", "sleep 30 & echo $!; wait"]),
            Some(Duration::from_millis(150)),
            &stdout,
            &stderr,
        )
        .unwrap();
        assert!(result.timed_out);
        assert!(result.wall < Duration::from_secs(5));
        let pid = std::fs::read_to_string(&stdout).unwrap();
        // Darwin can briefly report ?E (trying to exit) after SIGKILL.
        // It must become absent/zombie within the bounded cleanup interval.
        await_exit(pid.trim(), Duration::from_secs(2)).unwrap();
    }
}
