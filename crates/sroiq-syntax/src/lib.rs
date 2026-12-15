//! Foundational types for the SROIQ hypertableau reasoner.
//!
//! This is the bottom of the dependency stack: every other crate in the
//! workspace pulls from here. Keep deps minimal (no horned-owl, no rayon, no
//! I/O) so we never accidentally couple syntax to the loader or the tableau.
//!
//! See `docs/` for architecture, development, and roadmap documentation.
//!
//! # What lives here
//!
//! | Module          | Purpose                                                            |
//! |-----------------|--------------------------------------------------------------------|
//! | [`collections`] | `FxMap` / `FxSet` deterministic-iteration aliases.                 |
//! | [`polarity`]    | `Pos` / `Neg` flag on atoms.                                       |
//! | [`name`]        | `ConceptName` / `RoleName` / `IndividualName` and slotmap keys.    |
//! | [`deps`]        | `DependencySet` for backjumping.                                   |
//! | [`intern`]      | `Interner` — IRI → typed `u32` newtype.                            |
//! | [`role`]        | `Role` expressions: atomic, inverse, universal.                    |
//! | [`concept`]     | `Concept` AST: SROIQ class expressions.                            |
//! | [`axiom`]       | `Axiom` enum and `AxiomId`.                                        |
//! | [`ontology`]    | `Ontology` container (interner + axioms).                          |
//! | [`clause`]      | DL-clause types: `Term`, `Atom`, `DlClause`.                       |
//!
//! # Determinism contract
//!
//! Anything exported from this crate must produce byte-identical observable
//! output across runs given the same inputs. That means:
//!
//! - Maps iterate in insertion order ([`collections::FxMap`]) or key order
//!   (`BTreeMap`).
//! - All IDs are assigned by deterministic processes (interner, slotmap).
//! - No randomized hashers are reachable from the reasoning core.

pub mod axiom;
pub mod clause;
pub mod collections;
pub mod concept;
pub mod datatype;
pub mod deps;
pub mod expr;
pub mod intern;
pub mod name;
pub mod ontology;
pub mod polarity;
pub mod role;

pub use axiom::{Axiom, AxiomId, DlSafeRule, MAX_DL_SAFE_RULE_VARS, SubRoleExpression};
pub use clause::{Atom, DlClause, Term, VarId};
pub use collections::{FxMap, FxSet};
pub use concept::Concept;
pub use datatype::{
    DataAxiom, DataRange, DataRestriction, DataVarId, Datatype, Facet, Literal, SymbolicAssignment,
    SymbolicComponentId, SymbolicConstraintId, SymbolicDataConflict, SymbolicDataError,
    SymbolicDataModel, SymbolicDataNetwork, SymbolicDataOutcome, SymbolicDataUnknown,
    SymbolicReasonId,
};
pub use deps::DependencySet;
pub use intern::{Interner, MAX_INTERNED, StringInterner};
pub use name::{
    ClauseId, ConceptName, DataPropertyName, IndividualName, LiteralId, NodeId, ProofNodeId,
    RoleName,
};
pub use ontology::Ontology;
pub use polarity::Polarity;
pub use role::Role;
