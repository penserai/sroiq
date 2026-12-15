//! Shared fixture loaders for the SROIQ reasoner benchmarks.
//!
//! Phase 15 chunk 1 (PLAN §15) — scaffold the criterion harness over
//! the small fixtures already vendored in
//! [`sroiq_conformance::ontologies`]. Each entry pairs a fixture name
//! with a thunk that re-builds the [`Ontology`] from scratch so the
//! per-iteration `b.iter_with_setup` closure in each bench gets a
//! fresh `Ontology` to feed the reasoner.
//!
//! No new fixture builders live here — that would duplicate the
//! conformance corpus. Phase 15 chunk 4 will add a SNOMED-class
//! corpus loader; until then, this module's job is to centralise the
//! fixture list so the four bench binaries stay in lock-step.
//!
//! ## Convention
//!
//! Fixtures are returned in ascending size order (alc-toy <
//! existentials-toy < pizza-toy < pizza). Criterion groups them by
//! benchmark id, so this ordering controls the report order — keep
//! it stable.
//!
//! ## Submodules
//!
//! - [`hermit`] — Phase 15 chunk 2 subprocess wrapper for HermiT,
//!   used by the `bench-vs-hermit` binary to compare wall-clock
//!   classification timings.
//! - [`elk`] — same shape, routed through the ELK EL-profile reasoner.
//! - [`konclude`] — native-binary wrapper for Konclude, the OWL 2 DL
//!   state of the art (no JVM cold-start); the comparison that makes a
//!   "matches/beats SOTA" claim credible.

pub mod acceptance;
pub mod agenda_branch_family;
pub mod agenda_counting_family;
pub mod agenda_data_witness_family;
pub mod agenda_panel;
pub mod discovery;
pub mod elk;
pub mod expression_discovery;
mod expression_format;
pub mod frontier;
pub mod hermit;
mod java;
pub mod konclude;
pub mod logging;
pub mod measure;
pub mod openllet;
mod process;

use sroiq_conformance::ontologies::{alc_toy, existentials_toy, pizza, pizza_toy};
use sroiq_syntax::Ontology;

/// A fixture entry: `(name, builder)` where `builder` re-constructs
/// the ontology each call. The bench harness invokes the builder
/// inside `b.iter_with_setup` so the per-iteration measurement
/// excludes builder cost.
///
/// The builder is `fn() -> Ontology` (a function pointer, not a
/// boxed closure) so the iterator stays `Copy`-cheap and the bench
/// loop pays no allocation.
pub type Fixture = (&'static str, fn() -> Ontology);

/// All small fixtures shipped in the workspace, in ascending-size
/// order. See module docs for the ordering contract.
///
/// # Examples
///
/// ```
/// use sroiq_bench::fixtures;
///
/// let names: Vec<&'static str> = fixtures().iter().map(|(n, _)| *n).collect();
/// assert_eq!(
///     names,
///     ["alc-toy", "existentials-toy", "pizza-toy", "pizza"]
/// );
/// ```
#[must_use]
pub fn fixtures() -> [Fixture; 4] {
    [
        (alc_toy::NAME, alc_toy::build),
        (existentials_toy::NAME, existentials_toy::build),
        (pizza_toy::NAME, pizza_toy::build),
        (pizza::NAME, pizza::build),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_fixture_builds() {
        for (name, build) in fixtures() {
            let o = build();
            assert!(!o.is_empty(), "fixture {name} produced an empty ontology");
        }
    }

    #[test]
    fn fixture_names_are_unique() {
        let names: Vec<&'static str> = fixtures().iter().map(|(n, _)| *n).collect();
        let mut sorted = names.clone();
        sorted.sort_unstable();
        sorted.dedup();
        assert_eq!(sorted.len(), names.len(), "duplicate fixture name");
    }
}
