//! Shared `tracing` initialisation for the bench / diagnostic binaries.
//!
//! These binaries are meant to run as jobs on a **distributed system with
//! hundreds of nodes**, where scattered `println!`/`eprintln!` to stdout is
//! useless: output from every node interleaves on the collector with no
//! structure, no severity, and no way to filter or aggregate. So every binary
//! emits **structured `tracing` events** instead:
//!
//! - **Filtering** is by `RUST_LOG` (e.g. `RUST_LOG=info`,
//!   `RUST_LOG=sroiq::classify=debug`); default `info`.
//! - **Format** is line-oriented + human-readable by default, but switches to
//!   **JSON** (one object per event, machine-parseable for cluster log
//!   aggregation) when `SROIQ_LOG_FORMAT=json`. Set that on the nodes.
//! - Events carry **structured fields** (e.g. `closed = 27997`, `unsound = 0`)
//!   rather than pre-formatted prose, so they can be queried/aggregated.
//!
//! Results that a caller must consume programmatically are still exposed via
//! the process **exit code** (gate bins) — also distributed-friendly.

/// Initialise the global tracing subscriber for a bench/diagnostic binary.
///
/// Idempotent (`try_init`): safe to call once at the top of `main`; a no-op if
/// a subscriber is already installed. Honours `RUST_LOG` (default `info`) and
/// `SROIQ_LOG_FORMAT=json`.
pub fn init() {
    let filter = tracing_subscriber::EnvFilter::try_from_default_env()
        .unwrap_or_else(|_| tracing_subscriber::EnvFilter::new("info"));
    let json = std::env::var("SROIQ_LOG_FORMAT")
        .map(|v| v.eq_ignore_ascii_case("json"))
        .unwrap_or(false);
    if json {
        // One JSON object per event — flattened so fields sit at the top level
        // for the log pipeline to index across nodes.
        let _ = tracing_subscriber::fmt()
            .json()
            .flatten_event(true)
            .with_current_span(true)
            .with_env_filter(filter)
            .try_init();
    } else {
        let _ = tracing_subscriber::fmt()
            .with_target(false)
            .with_env_filter(filter)
            .try_init();
    }
}
