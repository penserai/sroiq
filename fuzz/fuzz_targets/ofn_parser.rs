#![no_main]

//! Fuzz target for the OFN parser (Phase 8 mandate, PLAN §8).
//!
//! Property: `sroiq_io::ofn::parse` accepts arbitrary byte
//! sequences without panicking, stack-overflowing, OOM-crashing,
//! or exhibiting any other forms of undefined behaviour. Returns
//! either `Ok(Ontology)` or `Err(Vec<ParseError>)`.
//!
//! Run with the `cargo-fuzz` toolchain (nightly required):
//!
//! ```bash
//! cargo install cargo-fuzz
//! cd sroiq/fuzz
//! cargo +nightly fuzz run ofn_parser -- -max_total_time=60
//! ```
//!
//! Companion to the proptest in `crates/sroiq-io/tests/
//! proptest_parser.rs`. Proptest stresses semantically-shaped
//! inputs; this fuzz target stresses arbitrary bytes including
//! adversarial UTF-8 boundaries, very long tokens, and weird
//! mixes of `(`, `)`, comments, and quoted strings.

use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    // Convert the raw bytes to a `&str` if they happen to be
    // valid UTF-8. The OFN parser API takes `&str`, so non-UTF-8
    // input falls outside the fuzzer's scope here. (A separate
    // target could probe what happens with intentionally-invalid
    // UTF-8 if we ever want it.)
    if let Ok(input) = std::str::from_utf8(data) {
        let _ = sroiq_io::ofn::parse(input);
    }
});
