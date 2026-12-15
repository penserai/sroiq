//! Per-ontology Rust constructors mirroring `corpus/<entry>/ontology.ofn`.
//!
//! **Parity invariant:** every axiom emitted by `build()` must correspond to
//! a syntactic axiom in the matching `.ofn` file. Until `sroiq-loader` lands
//! and we delete this module, the two representations are duplicate sources
//! of truth. Touch one, touch the other.

pub mod alc_toy;
pub mod existentials_toy;
pub mod pizza;
pub mod pizza_toy;
pub mod snomed_shaped;
