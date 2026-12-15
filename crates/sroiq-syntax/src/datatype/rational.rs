//! Exact rational values shared by literal equality and canonical identity.
//! Decimal conversion is permitted only when the reduced denominator has
//! factors 2 and 5; constructing its coefficient never performs division.

use bigdecimal::BigDecimal;
use bigdecimal::num_bigint::{BigInt, Sign};
use std::cmp::Ordering;
use std::str::FromStr;

/// Reduced arbitrary-precision rational used by the ordered dense-domain
/// solver and source-AST range-inclusion verifier.  The denominator is always
/// positive.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct ExactRational {
    numerator: BigInt,
    denominator: BigInt,
}

impl ExactRational {
    pub(super) fn new(numerator: BigInt, denominator: BigInt) -> Option<Self> {
        let (numerator, denominator) = reduce(numerator, denominator)?;
        Some(Self {
            numerator,
            denominator,
        })
    }

    /// Construct an exact integer value without rounding or overflow.
    #[must_use]
    pub fn from_i128(value: i128) -> Self {
        Self {
            numerator: BigInt::from(value),
            denominator: BigInt::from(1u8),
        }
    }

    /// Parse an `owl:rational` (`n/d` or `n`) lexical string into reduced form.
    #[must_use]
    pub fn from_fraction_lexical(lexical: &str) -> Option<Self> {
        let (numerator, denominator) = reduced(lexical)?;
        Some(Self {
            numerator,
            denominator,
        })
    }

    /// Parse an integer or decimal lexical string into reduced rational form.
    #[must_use]
    pub fn from_decimal_lexical(lexical: &str) -> Option<Self> {
        let normalized = lexical.trim().strip_prefix('+').unwrap_or(lexical.trim());
        let value = BigDecimal::from_str(normalized).ok()?;
        let (mut numerator, exponent) = value.into_bigint_and_exponent();
        let mut denominator = BigInt::from(1u8);
        if exponent >= 0 {
            let exponent = u32::try_from(exponent).ok()?;
            // Keep adversarial exponents inside the datatype work budget.
            if exponent > 10_000 {
                return None;
            }
            denominator = BigInt::from(10u8).pow(exponent);
        } else {
            let exponent = u32::try_from(exponent.checked_neg()?).ok()?;
            if exponent > 10_000 {
                return None;
            }
            numerator *= BigInt::from(10u8).pow(exponent);
        }
        Self::new(numerator, denominator)
    }

    pub(super) fn zero() -> Self {
        Self {
            numerator: BigInt::from(0u8),
            denominator: BigInt::from(1u8),
        }
    }

    pub(super) fn floor(&self) -> BigInt {
        self.scaled_floor(&BigInt::from(1u8))
    }

    /// Return true iff the reduced denominator is `1`.
    #[must_use]
    pub fn is_integer(&self) -> bool {
        self.denominator == BigInt::from(1u8)
    }

    pub(super) fn midpoint(&self, other: &Self) -> Self {
        Self::new(
            &self.numerator * &other.denominator + &other.numerator * &self.denominator,
            BigInt::from(2u8) * &self.denominator * &other.denominator,
        )
        .expect("positive rational denominators remain positive")
    }

    /// Shift this exact rational by a signed integer offset.
    #[must_use]
    pub fn add_integer(&self, value: i64) -> Self {
        Self::new(
            &self.numerator + BigInt::from(value) * &self.denominator,
            self.denominator.clone(),
        )
        .expect("positive rational denominator remains positive")
    }

    /// Conservative heap + struct byte footprint for proof-verifier budgets.
    #[must_use]
    pub fn estimated_bytes(&self) -> usize {
        let limb_bytes =
            usize::try_from((self.numerator.bits() + self.denominator.bits()).div_ceil(8))
                .unwrap_or(usize::MAX);
        std::mem::size_of::<Self>().saturating_add(limb_bytes)
    }

    pub(super) fn fraction_lexical(&self) -> String {
        format!("{}/{}", self.numerator, self.denominator)
    }

    pub(super) fn decimal_value(&self) -> Option<BigDecimal> {
        decimal_parts(self.numerator.clone(), self.denominator.clone())
    }

    pub(super) fn scaled_floor(&self, factor: &BigInt) -> BigInt {
        let scaled = &self.numerator * factor;
        let quotient = &scaled / &self.denominator;
        let remainder = scaled % &self.denominator;
        if remainder.sign() == Sign::Minus {
            quotient - 1u8
        } else {
            quotient
        }
    }

    pub(super) fn is_scaled_integer(&self, factor: &BigInt) -> bool {
        (&self.numerator * factor) % &self.denominator == BigInt::from(0u8)
    }

    pub(super) fn from_scaled_integer(coefficient: BigInt, factor: BigInt) -> Self {
        Self::new(coefficient, factor).expect("positive decimal scale factor")
    }
}

impl Ord for ExactRational {
    fn cmp(&self, other: &Self) -> Ordering {
        (&self.numerator * &other.denominator).cmp(&(&other.numerator * &self.denominator))
    }
}

impl PartialOrd for ExactRational {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

pub(super) fn reduced(lexical: &str) -> Option<(BigInt, BigInt)> {
    let lexical = lexical.trim();
    // Preserve the checker's existing integer-spelling compatibility.
    let (numerator, denominator) = match lexical.split_once('/') {
        Some((numerator, denominator)) => {
            if denominator.is_empty()
                || denominator.starts_with(['+', '-'])
                || !denominator.bytes().all(|byte| byte.is_ascii_digit())
            {
                return None;
            }
            (
                BigInt::from_str(numerator).ok()?,
                BigInt::from_str(denominator).ok()?,
            )
        }
        None => (BigInt::from_str(lexical).ok()?, BigInt::from(1u8)),
    };
    reduce(numerator, denominator)
}

fn reduce(numerator: BigInt, denominator: BigInt) -> Option<(BigInt, BigInt)> {
    if denominator.sign() != Sign::Plus {
        return None;
    }
    let mut left = if numerator.sign() == Sign::Minus {
        -&numerator
    } else {
        numerator.clone()
    };
    let mut right = denominator.clone();
    while right != BigInt::from(0u8) {
        let remainder = &left % &right;
        left = right;
        right = remainder;
    }
    Some((numerator / &left, denominator / left))
}

pub(super) fn decimal(lexical: &str) -> Option<BigDecimal> {
    let (numerator, denominator) = reduced(lexical)?;
    decimal_parts(numerator, denominator)
}

fn decimal_parts(mut numerator: BigInt, mut denominator: BigInt) -> Option<BigDecimal> {
    let mut twos = 0u32;
    let mut fives = 0u32;
    for (factor, count) in [(2u8, &mut twos), (5u8, &mut fives)] {
        while &denominator % factor == BigInt::from(0u8) {
            denominator /= factor;
            *count = count.checked_add(1)?;
        }
    }
    if denominator != BigInt::from(1u8) {
        return None;
    }
    let scale = twos.max(fives);
    numerator *= BigInt::from(2u8).pow(scale - twos);
    numerator *= BigInt::from(5u8).pow(scale - fives);
    Some(BigDecimal::new(numerator, i64::from(scale)))
}
