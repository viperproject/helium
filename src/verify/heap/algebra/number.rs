//! Exact rational numbers that need no allocation as long as they are small. The numbers in a
//! sum of permission amounts nearly always are, and there are many of them.

use std::cmp::Ordering;
use std::ops::Neg;

use num::rational::Ratio;
use num::{BigInt, BigRational, CheckedAdd, CheckedMul, One, Signed, ToPrimitive, Zero};

/// `Large` only where `Small` does not fit, so that equal numbers are equal. No `Small` one has
/// the least `i64`, which has no negation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Number {
    Small(Ratio<i64>),
    Large(Box<BigRational>),
}

use Number::{Large, Small};

impl Number {
    pub(super) fn zero() -> Self {
        Small(Zero::zero())
    }

    pub(super) fn one() -> Self {
        Small(One::one())
    }

    fn small(number: Option<Ratio<i64>>) -> Option<Self> {
        number
            .filter(|number| *number.numer() != i64::MIN)
            .map(Small)
    }

    pub(super) fn plus(&self, other: &Self) -> Self {
        match (self, other) {
            (Small(x), Small(y)) => Self::small(x.checked_add(y)),
            _ => None,
        }
        .unwrap_or_else(|| (self.to_big() + other.to_big()).into())
    }

    pub(super) fn times(&self, other: &Self) -> Self {
        match (self, other) {
            (Small(x), Small(y)) => Self::small(x.checked_mul(y)),
            _ => None,
        }
        .unwrap_or_else(|| (self.to_big() * other.to_big()).into())
    }

    /// `1 / self`, of a number that is not zero.
    pub(super) fn recip(&self) -> Self {
        self.to_big().recip().into()
    }

    pub(super) fn abs(&self) -> Self {
        if self.is_negative() {
            -self
        } else {
            self.clone()
        }
    }

    pub(super) fn is_zero(&self) -> bool {
        matches!(self, Small(number) if number.is_zero())
    }

    pub(super) fn is_positive(&self) -> bool {
        match self {
            Small(number) => number.is_positive(),
            Large(number) => number.is_positive(),
        }
    }

    pub(super) fn is_negative(&self) -> bool {
        !self.is_zero() && !self.is_positive()
    }

    pub(super) fn to_big(&self) -> BigRational {
        match self {
            Small(number) => {
                BigRational::new_raw(BigInt::from(*number.numer()), BigInt::from(*number.denom()))
            }
            Large(number) => BigRational::clone(number),
        }
    }
}

impl From<BigRational> for Number {
    fn from(number: BigRational) -> Self {
        let small = number.numer().to_i64().zip(number.denom().to_i64());
        // It is reduced already.
        Self::small(small.map(|(numer, denom)| Ratio::new_raw(numer, denom)))
            .unwrap_or_else(|| Large(Box::new(number)))
    }
}

impl Neg for &Number {
    type Output = Number;

    fn neg(self) -> Number {
        match self {
            Small(number) => Small(-*number),
            Large(number) => (-&**number).into(),
        }
    }
}

impl PartialOrd for Number {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Number {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Small(x), Small(y)) => x.cmp(y),
            _ => self.to_big().cmp(&other.to_big()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn big(numer: i128, denom: i128) -> BigRational {
        BigRational::new(numer.into(), denom.into())
    }

    /// Every operation gives what it gives on big numbers, in the one form of the result, also
    /// where it stops to fit and where it fits again.
    #[test]
    fn agrees_with_big_numbers() {
        let max = i128::from(i64::MAX);
        let numers = [0, 1, -1, 2, -3, 7, max - 1, max, -max, -max - 1, max + 1];
        let denoms = [1, 2, 3, 4, 64, max - 1, max, max + 1];
        let all = numers.iter().flat_map(|&n| denoms.map(|d| big(n, d)));
        let all: Vec<BigRational> = all.collect();
        for x in &all {
            let a = Number::from(x.clone());
            assert_eq!(a.to_big(), *x);
            assert_eq!(-&a, Number::from(-x));
            assert_eq!(a.abs(), Number::from(x.abs()));
            assert_eq!(
                (a.is_zero(), a.is_positive(), a.is_negative()),
                (x.is_zero(), x.is_positive(), x.is_negative())
            );
            if !x.is_zero() {
                assert_eq!(a.recip(), Number::from(x.recip()));
            }
            for y in &all {
                let b = Number::from(y.clone());
                assert_eq!(a.plus(&b), Number::from(x + y));
                assert_eq!(a.times(&b), Number::from(x * y));
                assert_eq!(a.cmp(&b), x.cmp(y));
                assert_eq!(a.plus(&b).plus(&-&b), a);
            }
        }
    }
}
