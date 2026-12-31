use serde::{Deserialize, Serialize};

#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct CanonF64(u64);

impl CanonF64 {
    pub const CANON_NAN_BITS: u64 = 0x7ff8_0000_0000_0000;
    pub const POS_ZERO_BITS: u64 = 0x0000_0000_0000_0000;
    pub const NEG_ZERO_BITS: u64 = 0x8000_0000_0000_0000;
    pub const POS_ZERO: Self = Self(Self::POS_ZERO_BITS);
    pub const NEG_ZERO: Self = Self(Self::NEG_ZERO_BITS);
    pub const NAN: Self = Self(Self::CANON_NAN_BITS);

    #[inline]
    pub fn from_f64(v: f64) -> Self {
        if v.is_nan() {
            Self(Self::CANON_NAN_BITS)
        } else {
            Self(v.to_bits())
        }
    }

    #[inline]
    pub fn from_wire_bits(bits: u64) -> Self {
        if f64::from_bits(bits).is_nan() {
            Self(Self::CANON_NAN_BITS)
        } else {
            Self(bits)
        }
    }

    #[inline]
    pub const fn to_f64(self) -> f64 {
        f64::from_bits(self.0)
    }

    #[inline]
    pub const fn bits(self) -> u64 {
        self.0
    }

    #[inline]
    pub const fn is_neg_zero(self) -> bool {
        self.0 == Self::NEG_ZERO_BITS
    }

    #[inline]
    pub const fn is_pos_zero(self) -> bool {
        self.0 == Self::POS_ZERO_BITS
    }

    #[inline]
    pub const fn is_any_zero(self) -> bool {
        self.0 == Self::POS_ZERO_BITS || self.0 == Self::NEG_ZERO_BITS
    }

    #[inline]
    pub fn is_nan(self) -> bool {
        self.0 == Self::CANON_NAN_BITS
    }

    #[inline]
    pub const fn same_value_zero(self) -> Self {
        if self.0 == Self::NEG_ZERO_BITS {
            Self(Self::POS_ZERO_BITS)
        } else {
            self
        }
    }
}

impl std::ops::Neg for CanonF64 {
    type Output = Self;

    #[inline]
    fn neg(self) -> Self {
        Self::from_f64(-self.to_f64())
    }
}
