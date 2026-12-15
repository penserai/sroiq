//! Name newtypes and tableau slotmap keys.
//!
//! ## Two flavours
//!
//! 1. **Interner-derived names** — `ConceptName`, `RoleName`, `IndividualName`.
//!    Tiny `u32` newtypes that index into a [`crate::intern::StringInterner`].
//!    Two equal IRIs always produce the same name within a session, so equality
//!    on names is sound and cheap.
//!
//! 2. **Tableau slotmap keys** — `NodeId`, `ProofNodeId`. Allocated by
//!    `slotmap::SlotMap` and carry a generation counter to detect
//!    use-after-free. Stable across merges (the merge mechanism uses
//!    forwarding pointers, not key reuse).
//!
//! Keep the two flavours distinct: the type system prevents passing a
//! `ConceptName` where a `NodeId` is expected.

use std::fmt;

macro_rules! interner_name {
    (
        $(#[$meta:meta])*
        $vis:vis struct $name:ident
    ) => {
        $(#[$meta])*
        #[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash)]
        $vis struct $name(u32);

        impl $name {
            /// Wraps a raw `u32` ID. The [`crate::intern`] module is the
            /// canonical source for `ConceptName` / `RoleName` /
            /// `IndividualName`; downstream code receives them by value.
            /// `ClauseId` is minted by `sroiq-normalize`.
            #[inline]
            pub const fn from_raw(id: u32) -> Self {
                Self(id)
            }

            /// Raw interner index. Useful as a stable key in deterministic
            /// `FxMap<u32, _>` tables.
            #[inline]
            pub const fn as_u32(self) -> u32 {
                self.0
            }
        }

        impl fmt::Debug for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, concat!(stringify!($name), "({})"), self.0)
            }
        }
    };
}

interner_name! {
    /// Index of a concept (atomic class) name in the [`crate::intern::Interner`].
    pub struct ConceptName
}

interner_name! {
    /// Index of a role (object property) name in the [`crate::intern::Interner`].
    pub struct RoleName
}

interner_name! {
    /// Index of a named individual in the [`crate::intern::Interner`].
    pub struct IndividualName
}

interner_name! {
    /// Index of a data property name in the [`crate::intern::Interner`].
    /// Phase 10 chunk 1 — disjoint from `RoleName`'s id space so a
    /// data property can never collide with an object property.
    pub struct DataPropertyName
}

interner_name! {
    /// Stable index of a clausified DL-clause within the clausification
    /// output. Plain `u32` — clauses are not deleted during reasoning, so
    /// slotmap-style versioning is unnecessary and would just complicate
    /// `Vec` indexing in the matcher.
    pub struct ClauseId
}

interner_name! {
    /// Index of a literal value (lexical + type + lang) in the
    /// [`crate::intern::Interner`]. Phase 10 hardening — interning
    /// literals makes [`crate::clause::Term`] Copy again and avoids
    /// redundant string cloning in the matcher hot path.
    pub struct LiteralId
}

slotmap::new_key_type! {
    /// Tableau ABox node. Allocated by the tableau's `SlotMap`. Stable across
    /// merges — merging redirects the *forwarding map*, not the key itself.
    pub struct NodeId;

    /// Proof-DAG node. Append-only within a reasoning session: backjumps drop
    /// references but never delete nodes.
    pub struct ProofNodeId;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_are_equal_iff_raw_equal() {
        assert_eq!(ConceptName::from_raw(7), ConceptName::from_raw(7));
        assert_ne!(ConceptName::from_raw(7), ConceptName::from_raw(8));
    }

    #[test]
    fn names_round_trip_raw() {
        let n = RoleName::from_raw(42);
        assert_eq!(n.as_u32(), 42);
    }

    #[test]
    fn name_ord_matches_raw_ord() {
        // Determinism: sort orders on names must agree with raw u32 ordering.
        let mut v = vec![
            IndividualName::from_raw(3),
            IndividualName::from_raw(1),
            IndividualName::from_raw(2),
        ];
        v.sort();
        assert_eq!(
            v,
            vec![
                IndividualName::from_raw(1),
                IndividualName::from_raw(2),
                IndividualName::from_raw(3),
            ]
        );
    }

    #[test]
    fn slotmap_keys_compile_and_distinct_types() {
        // A NodeId cannot be substituted for a ProofNodeId. This test exists
        // mostly so the macro expansion is exercised.
        let mut nodes: slotmap::SlotMap<NodeId, &'static str> = slotmap::SlotMap::with_key();
        let mut proofs: slotmap::SlotMap<ProofNodeId, &'static str> = slotmap::SlotMap::with_key();
        let n = nodes.insert("node");
        let p = proofs.insert("proof");
        assert_eq!(nodes[n], "node");
        assert_eq!(proofs[p], "proof");
    }
}
