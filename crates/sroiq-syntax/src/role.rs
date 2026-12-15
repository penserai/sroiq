//! Role expressions used in concept restrictions and RBox axioms.
//!
//! SROIQ permits **only atomic role inversions** — `(R⁻)⁻` is not a separate
//! syntactic form, it canonicalizes back to `R`. This is reflected in the
//! [`Role`] enum: `Inverse` always wraps a `RoleName`, never another `Role`.
//!
//! The universal role `U` (`Top`) is included; it is required for SROIQ.

use crate::name::RoleName;
use std::fmt;

/// A role expression.
///
/// # Equality
///
/// Two `Role` values are equal iff they denote the same extension: `Atomic(R)`
/// equals `Atomic(R)` but never `Inverse(R)`. The fact that `(R⁻)⁻ = R`
/// does not surface here because we forbid double inversion at construction
/// time (via [`Role::invert`]).
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
pub enum Role {
    /// Named atomic role `R`.
    Atomic(RoleName),
    /// Inverse of an atomic role: `R⁻`.
    Inverse(RoleName),
    /// Universal role `U`. Symmetric: `U⁻ = U`.
    Top,
}

impl Role {
    /// Return the underlying `RoleName` for atomic and inverse roles. The
    /// universal role has no name, so this returns `None`.
    #[inline]
    pub fn name(self) -> Option<RoleName> {
        match self {
            Self::Atomic(r) | Self::Inverse(r) => Some(r),
            Self::Top => None,
        }
    }

    /// Compute the inverse role. `(R⁻)⁻ = R` and `U⁻ = U`.
    #[inline]
    pub fn invert(self) -> Self {
        match self {
            Self::Atomic(r) => Self::Inverse(r),
            Self::Inverse(r) => Self::Atomic(r),
            Self::Top => Self::Top,
        }
    }

    #[inline]
    pub fn is_atomic(self) -> bool {
        matches!(self, Self::Atomic(_))
    }

    #[inline]
    pub fn is_inverse(self) -> bool {
        matches!(self, Self::Inverse(_))
    }

    #[inline]
    pub fn is_universal(self) -> bool {
        matches!(self, Self::Top)
    }
}

impl fmt::Display for Role {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Atomic(r) => write!(f, "R{}", r.as_u32()),
            Self::Inverse(r) => write!(f, "R{}⁻", r.as_u32()),
            Self::Top => f.write_str("U"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn r(id: u32) -> RoleName {
        RoleName::from_raw(id)
    }

    #[test]
    fn invert_is_involution_on_atomic_and_inverse() {
        assert_eq!(Role::Atomic(r(0)).invert().invert(), Role::Atomic(r(0)));
        assert_eq!(Role::Inverse(r(0)).invert().invert(), Role::Inverse(r(0)));
    }

    #[test]
    fn invert_swaps_atomic_and_inverse() {
        assert_eq!(Role::Atomic(r(7)).invert(), Role::Inverse(r(7)));
        assert_eq!(Role::Inverse(r(7)).invert(), Role::Atomic(r(7)));
    }

    #[test]
    fn universal_role_is_self_inverse() {
        assert_eq!(Role::Top.invert(), Role::Top);
    }

    #[test]
    fn name_extracts_role_id() {
        assert_eq!(Role::Atomic(r(3)).name(), Some(r(3)));
        assert_eq!(Role::Inverse(r(3)).name(), Some(r(3)));
        assert_eq!(Role::Top.name(), None);
    }

    #[test]
    fn role_kind_predicates() {
        let a = Role::Atomic(r(1));
        let i = Role::Inverse(r(1));
        let u = Role::Top;
        assert!(a.is_atomic() && !a.is_inverse() && !a.is_universal());
        assert!(!i.is_atomic() && i.is_inverse() && !i.is_universal());
        assert!(!u.is_atomic() && !u.is_inverse() && u.is_universal());
    }
}
