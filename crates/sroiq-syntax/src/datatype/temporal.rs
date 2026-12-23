//! Exact OWL date/time value identity and XSD timeline ordering.
//!
//! OWL cardinality uses the seven-property value, including the optional
//! timezone offset. Facets instead use the timeline partial order. In
//! particular, two different offsets can have equal timeline positions while
//! denoting distinct OWL data values.
//!
//! References: OWL 2 Structural Specification §4.7 and XSD 1.1 Part 2 §3.3.7,
//! §D.2.1. Calendar years and fractional seconds are arbitrary precision.

use super::CheckerError;
use super::constraints::FiniteDomainUnknown;
use bigdecimal::num_bigint::{BigInt, Sign};
use bigdecimal::{BigDecimal, ToPrimitive};
use std::cmp::Ordering;
use std::str::FromStr;

/// The total ordering derived here is only for canonical keys. Semantic
/// ordering must use `compare`, which can return incomparability.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct TemporalValue {
    year: BigInt,
    month: u8,
    day: u8,
    hour: u8,
    minute: u8,
    second: BigDecimal,
    timezone: Option<i16>,
}

impl TemporalValue {
    pub(super) fn parse(lexical: &str, require_timezone: bool) -> Result<Self, CheckerError> {
        Self::parse_inner(lexical, require_timezone)
            .ok_or_else(|| CheckerError::BadLexical(lexical.to_owned()))
    }

    fn parse_inner(lexical: &str, require_timezone: bool) -> Option<Self> {
        // XSD whiteSpace=collapse permits only XML whitespace, not arbitrary
        // Unicode whitespace. Internal whitespace cannot occur in dateTime.
        let lexical = lexical.trim_matches([' ', '\t', '\r', '\n']);
        let (date, clock) = lexical.split_once('T')?;
        let mut date_parts = date.rsplitn(3, '-');
        let day = two_digits(date_parts.next()?)?;
        let month = two_digits(date_parts.next()?)?;
        let year_text = date_parts.next()?;
        let year_digits = year_text.strip_prefix('-').unwrap_or(year_text);
        if year_digits.len() < 4
            || (year_digits.len() > 4 && year_digits.starts_with('0'))
            || !year_digits.bytes().all(|byte| byte.is_ascii_digit())
        {
            return None;
        }
        let year = BigInt::from_str(year_text).ok()?;
        if !(1..=12).contains(&month) || !(1..=month_days(&year, month)).contains(&day) {
            return None;
        }

        let (clock, timezone) = if let Some(clock) = clock.strip_suffix('Z') {
            (clock, Some(0))
        } else if let Some(position) = clock.find(['+', '-']) {
            let (clock, zone) = clock.split_at(position);
            if !zone.is_ascii() || zone.len() != 6 || zone.as_bytes()[3] != b':' {
                return None;
            }
            let hours = two_digits(&zone[1..3])?;
            let minutes = two_digits(&zone[4..6])?;
            if hours > 14 || minutes > 59 || (hours == 14 && minutes != 0) {
                return None;
            }
            let offset = i16::from(hours) * 60 + i16::from(minutes);
            (
                clock,
                Some(if zone.starts_with('-') {
                    -offset
                } else {
                    offset
                }),
            )
        } else {
            (clock, None)
        };
        if require_timezone && timezone.is_none() {
            return None;
        }
        if !clock.is_ascii()
            || clock.len() < 8
            || clock.as_bytes()[2] != b':'
            || clock.as_bytes()[5] != b':'
        {
            return None;
        }
        let hour = two_digits(&clock[..2])?;
        let minute = two_digits(&clock[3..5])?;
        let seconds = two_digits(&clock[6..8])?;
        if hour > 24 || minute > 59 || seconds > 59 {
            return None;
        }
        if clock.len() > 8
            && (clock.as_bytes()[8] != b'.'
                || clock.len() == 9
                || !clock.as_bytes()[9..].iter().all(u8::is_ascii_digit))
        {
            return None;
        }
        let second = BigDecimal::from_str(&clock[6..]).ok()?.normalized();
        let mut value = Self {
            year,
            month,
            day,
            hour,
            minute,
            second,
            timezone,
        };
        if hour == 24 {
            if minute != 0 || value.second != 0 {
                return None;
            }
            value.hour = 0;
            value.day += 1;
            if value.day > month_days(&value.year, value.month) {
                value.day = 1;
                value.month += 1;
                if value.month == 13 {
                    value.month = 1;
                    value.year += 1;
                }
            }
        }
        Some(value)
    }

    pub(super) fn timezone_present(&self) -> bool {
        self.timezone.is_some()
    }

    /// Seconds since 0000-01-01: UTC for a zoned value, local calendar
    /// seconds for a value without a timezone. Coordinates alone do not
    /// identify OWL values: the offset remains part of their identity.
    pub(super) fn coordinate(&self) -> BigDecimal {
        self.local_seconds() - i64::from(self.timezone.unwrap_or(0)) * 60
    }

    /// Invert an exact timeline coordinate with the requested offset.
    /// Decimal expansion and calendar storage are bounded before allocating;
    /// exhausting that budget is undecided, never evidence of an empty range.
    pub(super) fn from_coordinate(
        coordinate: &BigDecimal,
        timezone: Option<i16>,
        byte_budget: usize,
    ) -> Result<Self, FiniteDomainUnknown> {
        if timezone.is_some_and(|offset| !(-840..=840).contains(&offset)) {
            return Err(FiniteDomainUnknown::Checker(CheckerError::BadLexical(
                format!("dateTime timezone offset outside -840..=840: {timezone:?}"),
            )));
        }
        if byte_budget < 19 + timezone_lexical_length(timezone) {
            return Err(FiniteDomainUnknown::ValueLimit);
        }
        let (coefficient, scale) = bounded_coordinate_parts(coordinate, byte_budget)?;
        let (mut seconds, fraction) = if scale > 0 {
            let divisor = BigInt::from(10u8).pow(scale.unsigned_abs());
            let mut integer = &coefficient / &divisor;
            let mut remainder = coefficient % &divisor;
            if remainder.sign() == Sign::Minus {
                integer -= 1;
                remainder += &divisor;
            }
            (integer, BigDecimal::new(remainder, i64::from(scale)))
        } else {
            (
                coefficient * BigInt::from(10u8).pow(scale.unsigned_abs()),
                BigDecimal::from(0),
            )
        };
        seconds += i64::from(timezone.unwrap_or(0)) * 60;

        // Euclidean days keep time-of-day nonnegative on both sides of the
        // origin. A Gregorian 400-year era has exactly 146097 days, including
        // the leap day in its initial year (year zero is a leap year).
        let days = floor_div(&seconds, 86_400);
        let time_of_day = (&seconds - &days * 86_400u32)
            .to_u32()
            .expect("Euclidean time of day lies in 0..86400");
        let era = floor_div(&days, 146_097);
        let day_of_era = (&days - &era * 146_097u32)
            .to_u32()
            .expect("Euclidean day of era lies in 0..146097");
        let year_start =
            |year: u32| 365 * year + year.div_ceil(4) - year.div_ceil(100) + year.div_ceil(400);
        let (mut lower, mut upper) = (0, 400);
        while lower + 1 < upper {
            let middle = (lower + upper) / 2;
            if year_start(middle) <= day_of_era {
                lower = middle;
            } else {
                upper = middle;
            }
        }
        let year = era * 400u16 + lower;
        let mut remaining_days = day_of_era - year_start(lower);
        let mut month = 1;
        while remaining_days >= u32::from(month_days(&year, month)) {
            remaining_days -= u32::from(month_days(&year, month));
            month += 1;
        }
        let value = Self {
            year,
            month,
            day: u8::try_from(remaining_days + 1).expect("day of month fits in u8"),
            hour: u8::try_from(time_of_day / 3_600).expect("hour fits in u8"),
            minute: u8::try_from(time_of_day / 60 % 60).expect("minute fits in u8"),
            second: (BigDecimal::from(time_of_day % 60) + fraction).normalized(),
            timezone,
        };
        value.check_lexical_budget(byte_budget)?;
        Ok(value)
    }

    /// Produce the same identity-preserving spelling as `lexical`, without
    /// expanding a year or fractional component beyond the supplied budget.
    pub(super) fn lexical_bounded(
        &self,
        byte_budget: usize,
    ) -> Result<String, FiniteDomainUnknown> {
        self.check_lexical_budget(byte_budget)?;
        Ok(self.lexical())
    }

    fn check_lexical_budget(&self, byte_budget: usize) -> Result<(), FiniteDomainUnknown> {
        let fraction_digits = usize::try_from(self.second.fractional_digit_count().max(0))
            .map_err(|_| FiniteDomainUnknown::ValueLimit)?;
        let fixed = 15usize
            .checked_add(timezone_lexical_length(self.timezone))
            .and_then(|length| length.checked_add(fraction_digits))
            .and_then(|length| length.checked_add(usize::from(fraction_digits != 0)))
            .ok_or(FiniteDomainUnknown::ValueLimit)?;
        // Four bits per decimal digit is a conservative, allocation-free
        // precheck. The exact digit length is measured only after that guard.
        if fixed
            .checked_add(4)
            .is_none_or(|length| length > byte_budget)
            || self.year.bits().div_ceil(4) > byte_budget as u64
        {
            return Err(FiniteDomainUnknown::ValueLimit);
        }
        let year = self.year.to_string();
        let year_length = match year.strip_prefix('-') {
            Some(digits) => digits.len().max(4) + 1,
            None => year.len().max(4),
        };
        if fixed
            .checked_add(year_length)
            .is_none_or(|length| length > byte_budget)
        {
            return Err(FiniteDomainUnknown::ValueLimit);
        }
        Ok(())
    }

    /// Compare instants for constraining facets. Mixed timezone presence uses
    /// strict comparisons against both extreme imputed offsets; equality at
    /// either endpoint still means incomparability.
    pub(super) fn compare(&self, other: &Self) -> Option<Ordering> {
        let left = self.local_seconds();
        let right = other.local_seconds();
        match (self.timezone, other.timezone) {
            (None, None) => Some(left.cmp(&right)),
            (Some(left_offset), Some(right_offset)) => Some(
                (left - i64::from(left_offset) * 60).cmp(&(right - i64::from(right_offset) * 60)),
            ),
            (Some(offset), None) => {
                let instant = left - i64::from(offset) * 60;
                if instant < &right - 50_400i64 {
                    Some(Ordering::Less)
                } else if instant > right + 50_400i64 {
                    Some(Ordering::Greater)
                } else {
                    None
                }
            }
            (None, Some(_)) => other.compare(self).map(Ordering::reverse),
        }
    }

    fn local_seconds(&self) -> BigDecimal {
        // Days since 0000-01-01 in the proleptic Gregorian calendar. Floor
        // division is necessary for BCE dates; truncation toward zero gives
        // the wrong leap-year count across the origin.
        let previous_year = &self.year - 1;
        let mut days = &self.year * 365 + floor_div(&previous_year, 4)
            - floor_div(&previous_year, 100)
            + floor_div(&previous_year, 400)
            + 1;
        for month in 1..self.month {
            days += month_days(&self.year, month);
        }
        days += self.day - 1;
        BigDecimal::from(days * 86_400)
            + i64::from(self.hour) * 3_600
            + i64::from(self.minute) * 60
            + &self.second
    }

    /// An identity-preserving XSD lexical form, with normalized fractional
    /// seconds and end-of-day spelling. A supplied offset is never erased.
    pub(super) fn lexical(&self) -> String {
        let year = self.year.to_string();
        let year = match year.strip_prefix('-') {
            Some(digits) => format!("-{digits:0>4}"),
            None => format!("{year:0>4}"),
        };
        let seconds = self.second.to_plain_string();
        let seconds = if self.second < 10 {
            format!("0{seconds}")
        } else {
            seconds
        };
        let timezone = match self.timezone {
            None => String::new(),
            Some(0) => "Z".to_owned(),
            Some(offset) => format!(
                "{}{:02}:{:02}",
                if offset < 0 { '-' } else { '+' },
                offset.unsigned_abs() / 60,
                offset.unsigned_abs() % 60,
            ),
        };
        format!(
            "{year}-{:02}-{:02}T{:02}:{:02}:{seconds}{timezone}",
            self.month, self.day, self.hour, self.minute,
        )
    }
}

fn two_digits(value: &str) -> Option<u8> {
    let bytes = value.as_bytes();
    (bytes.len() == 2 && bytes.iter().all(u8::is_ascii_digit))
        .then(|| (bytes[0] - b'0') * 10 + bytes[1] - b'0')
}

fn month_days(year: &BigInt, month: u8) -> u8 {
    match month {
        4 | 6 | 9 | 11 => 30,
        2 if (year % 400u16).sign() == Sign::NoSign
            || ((year % 4u8).sign() == Sign::NoSign && (year % 100u8).sign() != Sign::NoSign) =>
        {
            29
        }
        2 => 28,
        _ => 31,
    }
}

fn floor_div(value: &BigInt, divisor: u32) -> BigInt {
    let quotient = value / divisor;
    if (value % divisor).sign() == Sign::Minus {
        quotient - 1
    } else {
        quotient
    }
}

fn timezone_lexical_length(timezone: Option<i16>) -> usize {
    match timezone {
        None => 0,
        Some(0) => 1,
        Some(_) => 6,
    }
}

/// Normalize a decimal without allowing an extreme scale (including i64::MIN)
/// to trigger BigDecimal's unchecked expansion or normalization arithmetic.
/// The small slack accounts for converting seconds into calendar years.
fn bounded_coordinate_parts(
    coordinate: &BigDecimal,
    byte_budget: usize,
) -> Result<(BigInt, i32), FiniteDomainUnknown> {
    let (coefficient, scale) = coordinate.as_bigint_and_scale();
    if coefficient.sign() == Sign::NoSign {
        return Ok((BigInt::from(0), 0));
    }
    let work_limit = byte_budget.saturating_add(16);
    if coefficient.bits().div_ceil(4) > work_limit as u64 {
        return Err(FiniteDomainUnknown::ValueLimit);
    }
    let digits = coefficient.to_string();
    let trimmed = digits.trim_end_matches('0');
    let scale = i128::from(scale) - (digits.len() - trimmed.len()) as i128;
    if scale.unsigned_abs() > work_limit as u128 {
        return Err(FiniteDomainUnknown::ValueLimit);
    }
    let scale = i32::try_from(scale).map_err(|_| FiniteDomainUnknown::ValueLimit)?;
    let coefficient = BigInt::from_str(trimmed).expect("normalized BigInt digits remain valid");
    Ok((coefficient, scale))
}

/// Parse a timezone-qualified `xsd:dateTime` or `xsd:dateTimeStamp` literal
/// into an exact UTC timeline coordinate in integer nanoseconds
/// (`coordinate * 10^9`).
///
/// Fails closed (`None`) if the literal has no timezone offset (since mixing
/// zoned and unzoned `xsd:dateTime` is only partially ordered in OWL 2 §4.7),
/// has more than 9 fractional second digits, or overflows `i128`.
#[must_use]
pub fn parse_zoned_datetime_nanos(lexical: &str) -> Option<i128> {
    let val = TemporalValue::parse(lexical, true).ok()?;
    temporal_value_to_nanos(&val)
}

/// Parse any `xsd:dateTime` or `xsd:dateTimeStamp` literal (zoned OR unzoned)
/// into `(timeline_nanos, has_timezone)`:
/// - If `has_timezone == true`, `timeline_nanos` is the exact UTC instant in nanoseconds.
/// - If `has_timezone == false`, `timeline_nanos` is the local timeline coordinate in
///   nanoseconds (whose imputed UTC offset spans `±14h = ±50_400_000_000_000 ns` per
///   W3C XSD 1.1 Part 2 §3.3.7.4).
///
/// Fails closed (`None`) if the lexical form is invalid, has > 9 fractional digits,
/// or overflows `i128`.
#[must_use]
pub fn parse_datetime_nanos_with_tz(lexical: &str) -> Option<(i128, bool)> {
    let val = TemporalValue::parse(lexical, false).ok()?;
    let nanos = temporal_value_to_nanos(&val)?;
    Some((nanos, val.timezone_present()))
}

fn temporal_value_to_nanos(val: &TemporalValue) -> Option<i128> {
    let coord = val.coordinate().normalized();
    let (coeff, scale) = coord.into_bigint_and_exponent();
    // value = coeff * 10^(-scale), so nanos = coeff * 10^(9 - scale).
    if scale > 9 {
        return None;
    }
    let exp = u32::try_from(9i64.checked_sub(scale)?).ok()?;
    if exp > 30 {
        return None;
    }
    let factor = BigInt::from(10u8).pow(exp);
    (coeff * factor).to_i128()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn value(lexical: &str) -> TemporalValue {
        TemporalValue::parse(lexical, false).unwrap()
    }

    #[test]
    fn timeline_equality_does_not_collapse_offset_identity() {
        let left = value("1956-06-25T04:00:00-05:00");
        let right = value("1956-06-25T10:00:00+01:00");
        assert_ne!(left, right);
        assert_eq!(left.compare(&right), Some(Ordering::Equal));
        assert_eq!(left, value("1956-06-25T04:00:00.000-05:00"));
        assert_eq!(
            value("1956-06-25T09:00:00Z"),
            value("1956-06-25T09:00:00-00:00")
        );
    }

    #[test]
    fn arbitrary_years_and_seconds_survive_canonical_roundtrip() {
        for lexical in [
            "12345678901234567890-02-28T23:59:59.12345678901234567890123456789+14:00",
            "-12345678901234567890-02-28T23:59:59.00000000000000000000000000001-14:00",
            "0000-02-29T00:00:00.00000000001",
            "-0001-12-31T24:00:00.000Z",
            "2024-02-29T24:00:00+05:30",
        ] {
            let parsed = value(lexical);
            assert_eq!(parsed, value(&parsed.lexical()));
        }
        assert_eq!(
            value("-0001-12-31T24:00:00Z"),
            value("0000-01-01T00:00:00Z")
        );
        assert_eq!(value("0000-12-31T24:00:00Z"), value("0001-01-01T00:00:00Z"));
    }

    #[test]
    fn timeline_comparison_crosses_calendar_boundaries_exactly() {
        for (left, right) in [
            ("-0001-12-31T23:00:00-01:00", "0000-01-01T00:00:00Z"),
            ("0000-02-28T23:00:00-01:00", "0000-02-29T00:00:00Z"),
            ("1900-02-28T23:00:00-01:00", "1900-03-01T00:00:00Z"),
            ("2000-02-28T23:00:00-01:00", "2000-02-29T00:00:00Z"),
            ("-0400-02-28T23:00:00-01:00", "-0400-02-29T00:00:00Z"),
            ("-0100-02-28T23:00:00-01:00", "-0100-03-01T00:00:00Z"),
        ] {
            assert_eq!(
                value(left).compare(&value(right)),
                Some(Ordering::Equal),
                "{left} / {right}"
            );
        }
    }

    #[test]
    fn coordinate_roundtrip_preserves_every_timezone_offset() {
        for lexical in [
            "-0400-02-29T23:59:59.12345678901234567890123456789",
            "-0100-03-01T00:00:00",
            "-0001-12-31T23:59:59.99999999999999999999999999999",
            "0000-01-01T00:00:00",
            "0000-02-29T00:00:00.00000000000000000000000000001",
            "0001-01-01T00:00:00",
            "0400-01-01T00:00:00",
            "1900-03-01T00:00:00",
            "2000-02-29T12:34:56.5",
        ] {
            let local = value(lexical);
            for offset in -840..=840 {
                let mut original = local.clone();
                original.timezone = Some(offset);
                let reconstructed =
                    TemporalValue::from_coordinate(&original.coordinate(), Some(offset), 128)
                        .unwrap();
                assert_eq!(original, reconstructed, "{lexical}, offset {offset}");
                assert_eq!(
                    original,
                    value(&reconstructed.lexical_bounded(128).unwrap())
                );
            }
            assert_eq!(
                local,
                TemporalValue::from_coordinate(&local.coordinate(), None, 128).unwrap()
            );
        }
    }

    #[test]
    fn coordinate_roundtrip_covers_gregorian_era_boundaries() {
        for year in [
            -801, -800, -401, -400, -101, -100, -4, -1, 0, 1, 4, 99, 100, 399, 400, 800,
        ] {
            let year_text = if year < 0 {
                format!("-{:04}", -year)
            } else {
                format!("{year:04}")
            };
            for month in 1..=12 {
                for day in [1, month_days(&BigInt::from(year), month)] {
                    let original =
                        value(&format!("{year_text}-{month:02}-{day:02}T23:59:59.0001Z"));
                    assert_eq!(
                        original,
                        TemporalValue::from_coordinate(&original.coordinate(), Some(0), 128)
                            .unwrap(),
                        "{}",
                        original.lexical()
                    );
                }
            }
        }
        assert_eq!(
            TemporalValue::from_coordinate(&BigDecimal::from(-1), None, 128)
                .unwrap()
                .lexical(),
            "-0001-12-31T23:59:59"
        );
        assert_eq!(
            TemporalValue::from_coordinate(&BigDecimal::new(BigInt::from(-1), 30), None, 128)
                .unwrap()
                .lexical(),
            format!("-0001-12-31T23:59:59.{}", "9".repeat(30))
        );
    }

    #[test]
    fn coordinate_roundtrip_preserves_huge_years_and_tiny_fractions() {
        for sign in ["", "-"] {
            for zone in ["", "Z", "-14:00", "+14:00"] {
                let lexical = format!(
                    "{sign}1{}-02-28T23:59:59.{}1{zone}",
                    "0".repeat(511),
                    "0".repeat(2_047)
                );
                let original = value(&lexical);
                let reconstructed = TemporalValue::from_coordinate(
                    &original.coordinate(),
                    original.timezone,
                    lexical.len(),
                )
                .unwrap();
                assert_eq!(original, reconstructed);
                assert_eq!(
                    reconstructed.lexical_bounded(lexical.len()).unwrap(),
                    lexical
                );
                assert_eq!(
                    reconstructed.lexical_bounded(lexical.len() - 1),
                    Err(FiniteDomainUnknown::ValueLimit)
                );
            }
        }
    }

    #[test]
    fn coordinate_and_lexical_budgets_are_checked_before_expansion() {
        for scale in [i64::MIN, i64::MIN + 1, i64::MAX] {
            for coefficient in [-10, -1, 1, 10] {
                assert_eq!(
                    TemporalValue::from_coordinate(
                        &BigDecimal::new(BigInt::from(coefficient), scale),
                        Some(0),
                        128
                    ),
                    Err(FiniteDomainUnknown::ValueLimit)
                );
            }
            // Zero has no significant scale, including at both i64 limits.
            assert_eq!(
                TemporalValue::from_coordinate(&BigDecimal::new(BigInt::from(0), scale), None, 19)
                    .unwrap(),
                value("0000-01-01T00:00:00")
            );
        }
        for (zone, budget) in [(None, 19), (Some(0), 20), (Some(1), 25)] {
            let original =
                TemporalValue::from_coordinate(&BigDecimal::from(0), zone, budget).unwrap();
            assert_eq!(original.lexical_bounded(budget).unwrap().len(), budget);
            assert_eq!(
                TemporalValue::from_coordinate(&BigDecimal::from(0), zone, budget - 1),
                Err(FiniteDomainUnknown::ValueLimit)
            );
            assert_eq!(
                original.lexical_bounded(budget - 1),
                Err(FiniteDomainUnknown::ValueLimit)
            );
        }
        let huge = BigDecimal::new(BigInt::from(10u8).pow(20_000), 0);
        assert_eq!(
            TemporalValue::from_coordinate(&huge, None, 128),
            Err(FiniteDomainUnknown::ValueLimit)
        );
        let huge_calendar = value(&format!("1{}-01-01T00:00:00", "0".repeat(20_000)));
        assert_eq!(
            huge_calendar.lexical_bounded(128),
            Err(FiniteDomainUnknown::ValueLimit)
        );
        for offset in [-841, 841, i16::MIN, i16::MAX] {
            assert!(matches!(
                TemporalValue::from_coordinate(&BigDecimal::from(0), Some(offset), 128),
                Err(FiniteDomainUnknown::Checker(_))
            ));
        }
    }
}
