//! Atom polarity: positive (`A(x)`) or negative (`¬A(x)`).
//!
//! Used in concept atoms, self-role atoms, and anywhere we need to record
//! whether a fact asserts membership or non-membership.

use std::fmt;
use std::ops::Not;

#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
pub enum Polarity {
    Pos,
    Neg,
}

impl Polarity {
    #[inline]
    pub const fn flip(self) -> Self {
        match self {
            Self::Pos => Self::Neg,
            Self::Neg => Self::Pos,
        }
    }

    #[inline]
    pub const fn is_pos(self) -> bool {
        matches!(self, Self::Pos)
    }

    #[inline]
    pub const fn is_neg(self) -> bool {
        matches!(self, Self::Neg)
    }
}

impl Not for Polarity {
    type Output = Self;

    #[inline]
    fn not(self) -> Self::Output {
        self.flip()
    }
}

impl fmt::Display for Polarity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Pos => f.write_str("+"),
            Self::Neg => f.write_str("-"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn flip_is_involution() {
        assert_eq!(Polarity::Pos.flip().flip(), Polarity::Pos);
        assert_eq!(Polarity::Neg.flip().flip(), Polarity::Neg);
    }

    #[test]
    fn not_matches_flip() {
        assert_eq!(!Polarity::Pos, Polarity::Neg);
        assert_eq!(!Polarity::Neg, Polarity::Pos);
    }

    #[test]
    fn ordering_is_pos_then_neg() {
        // Determinism: ensure pos < neg so sort orders are predictable.
        assert!(Polarity::Pos < Polarity::Neg);
    }
}
