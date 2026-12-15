//! Normalization passes for the SROIQ reasoner.
//!
//! The normalization pipeline runs in three stages, each consuming the output
//! of the previous one (PLAN §3, Phase 1):
//!
//! 1. **NNF** ([`nnf`]) — push negations inward so they only appear directly
//!    on atomic literals.
//! 2. **Structural transformation** ([`structural`]) — Plaisted/Greenbaum-style
//!    introduction of fresh internal concept names so every concept under a
//!    role restriction is atomic. The result is a set of "shallow" GCIs.
//! 3. **Clausification** ([`clausify`]) — turn each shallow GCI into a
//!    [`sroiq_syntax::DlClause`].
//!
//! All three stages preserve equisatisfiability with respect to the original
//! ontology (modulo fresh concept names).

pub mod absorption;
pub mod clausify;
pub mod definitions;
pub mod nnf;
pub mod shared_definitions;
pub mod structural;
pub mod validate;

pub use absorption::{AbsorptionPass, AbsorptionResult};
pub use clausify::{Clausification, Clausifier, ClausifierExtension, ClausifierState};
pub use nnf::{NnfError, nnf, nnf_axiom, simplify};
pub use structural::{Definition, StructuralTransformer, structural_transform};
pub use validate::{SimpleRolePosition, SimpleRoleViolation, validate_simple_roles};
