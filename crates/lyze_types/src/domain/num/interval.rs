use std::cmp::Ordering;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum BoundVal {
    NegInf,
    Finite(u64),
    PosInf,
}

impl BoundVal {
    pub fn finite(v: f64) -> Self {
        debug_assert!(!v.is_nan());
        if v == f64::NEG_INFINITY {
            Self::NegInf
        } else if v == f64::INFINITY {
            Self::PosInf
        } else {
            Self::Finite(canon_bits(v))
        }
    }

    pub fn as_f64(self) -> f64 {
        match self {
            Self::NegInf => f64::NEG_INFINITY,
            Self::Finite(bits) => f64::from_bits(bits),
            Self::PosInf => f64::INFINITY,
        }
    }

    pub fn is_finite(self) -> bool {
        matches!(self, Self::Finite(_))
    }

    pub fn cmp_val(self, other: Self) -> Ordering {
        match (self, other) {
            (Self::NegInf, Self::NegInf) | (Self::PosInf, Self::PosInf) => Ordering::Equal,
            (Self::NegInf, _) | (_, Self::PosInf) => Ordering::Less,
            (Self::PosInf, _) | (_, Self::NegInf) => Ordering::Greater,
            (Self::Finite(a), Self::Finite(b)) => {
                let fa = f64::from_bits(a);
                let fb = f64::from_bits(b);
                fa.total_cmp(&fb)
            }
        }
    }
}

#[inline]
pub(crate) fn canon_bits(v: f64) -> u64 {
    if v == 0.0 {
        0.0f64.to_bits()
    } else {
        v.to_bits()
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct Bound {
    pub val: BoundVal,
    pub inclusive: bool,
}

impl Bound {
    pub const fn neg_inf(inclusive: bool) -> Self {
        Self {
            val: BoundVal::NegInf,
            inclusive,
        }
    }

    pub const fn pos_inf(inclusive: bool) -> Self {
        Self {
            val: BoundVal::PosInf,
            inclusive,
        }
    }

    pub fn finite(v: f64, inclusive: bool) -> Self {
        if v.is_infinite() {
            if v.is_sign_negative() {
                Self::neg_inf(inclusive)
            } else {
                Self::pos_inf(inclusive)
            }
        } else {
            Self {
                val: BoundVal::Finite(canon_bits(v)),
                inclusive,
            }
        }
    }

    pub fn cmp_as_lo(self, other: Self) -> Ordering {
        self.val
            .cmp_val(other.val)
            .then_with(|| match (self.inclusive, other.inclusive) {
                (true, false) => Ordering::Less,
                (false, true) => Ordering::Greater,
                _ => Ordering::Equal,
            })
    }

    pub fn cmp_as_hi(self, other: Self) -> Ordering {
        self.val
            .cmp_val(other.val)
            .then_with(|| match (self.inclusive, other.inclusive) {
                (false, true) => Ordering::Less,
                (true, false) => Ordering::Greater,
                _ => Ordering::Equal,
            })
    }

    pub fn is_unbounded_lo(self) -> bool {
        matches!(self.val, BoundVal::NegInf) && self.inclusive
    }

    pub fn is_unbounded_hi(self) -> bool {
        matches!(self.val, BoundVal::PosInf) && self.inclusive
    }

    pub fn format_val(self) -> String {
        match self.val {
            BoundVal::NegInf => "-∞".to_string(),
            BoundVal::PosInf => "+∞".to_string(),
            BoundVal::Finite(bits) => format_num(f64::from_bits(bits)),
        }
    }
}

pub(crate) fn format_num(n: f64) -> String {
    if n.is_nan() {
        return "NaN".to_string();
    }
    if n == 0.0 {
        return "0".to_string();
    }
    if n.is_infinite() {
        return if n.is_sign_negative() {
            "-Infinity".to_string()
        } else {
            "Infinity".to_string()
        };
    }
    let abs = n.abs();
    if !(1e-6..1e21).contains(&abs) {
        let s = format!("{n:e}");
        if let Some((mant, exp_str)) = s.split_once('e')
            && let Ok(exp) = exp_str.parse::<i32>()
        {
            let sign = if exp >= 0 { "+" } else { "" };
            return format!("{mant}e{sign}{exp}");
        }
        return s;
    }
    if n.fract() == 0.0 && abs < 1e21 {
        format!("{n:.0}")
    } else {
        format!("{n}")
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct Interval {
    pub lo: Bound,
    pub hi: Bound,
}

impl Interval {
    pub const fn all() -> Self {
        Self {
            lo: Bound::neg_inf(true),
            hi: Bound::pos_inf(true),
        }
    }

    pub const fn all_finite() -> Self {
        Self {
            lo: Bound::neg_inf(false),
            hi: Bound::pos_inf(false),
        }
    }

    pub fn singleton(v: f64) -> Self {
        let b = Bound::finite(v, true);
        Self { lo: b, hi: b }
    }

    pub fn is_empty(self) -> bool {
        match self.lo.val.cmp_val(self.hi.val) {
            Ordering::Greater => true,
            Ordering::Equal => !(self.lo.inclusive && self.hi.inclusive),
            Ordering::Less => false,
        }
    }

    pub fn tighten_int(mut self) -> Option<Self> {
        match self.lo.val {
            BoundVal::NegInf => {
                self.lo.inclusive = false;
            }
            BoundVal::PosInf => return None,
            BoundVal::Finite(bits) => {
                let v = f64::from_bits(bits);
                let next = if self.lo.inclusive {
                    v.ceil()
                } else {
                    v.floor() + 1.0
                };
                if next.is_infinite() {
                    return None;
                }
                self.lo = Bound::finite(next, true);
            }
        }
        match self.hi.val {
            BoundVal::PosInf => {
                self.hi.inclusive = false;
            }
            BoundVal::NegInf => return None,
            BoundVal::Finite(bits) => {
                let v = f64::from_bits(bits);
                let next = if self.hi.inclusive {
                    v.floor()
                } else {
                    v.ceil() - 1.0
                };
                if next.is_infinite() {
                    return None;
                }
                self.hi = Bound::finite(next, true);
            }
        }
        if self.is_empty() { None } else { Some(self) }
    }

    pub fn contains(self, v: f64) -> bool {
        if v.is_nan() {
            return false;
        }
        let b = Bound::finite(v, true);
        self.lo.cmp_as_lo(b) != Ordering::Greater && b.cmp_as_hi(self.hi) != Ordering::Greater
    }

    pub fn intersect(self, other: Self) -> Option<Self> {
        let lo = if self.lo.cmp_as_lo(other.lo) == Ordering::Greater {
            self.lo
        } else {
            other.lo
        };
        let hi = if self.hi.cmp_as_hi(other.hi) == Ordering::Less {
            self.hi
        } else {
            other.hi
        };
        let iv = Self { lo, hi };
        if iv.is_empty() { None } else { Some(iv) }
    }

    pub fn is_subset(self, other: Self) -> bool {
        other.lo.cmp_as_lo(self.lo) != Ordering::Greater
            && self.hi.cmp_as_hi(other.hi) != Ordering::Greater
    }

    pub fn overlaps_or_adjacent(self, other: Self, is_int: bool) -> bool {
        match self.hi.val.cmp_val(other.lo.val) {
            Ordering::Greater => true,
            Ordering::Equal => self.hi.inclusive || other.lo.inclusive,
            Ordering::Less => {
                if is_int
                    && let (BoundVal::Finite(a), BoundVal::Finite(b)) = (self.hi.val, other.lo.val)
                {
                    let fa = f64::from_bits(a);
                    let fb = f64::from_bits(b);
                    return self.hi.inclusive && other.lo.inclusive && fb - fa <= 1.0;
                }
                false
            }
        }
    }

    pub fn gap_to(self, other: Self) -> f64 {
        let a = self.hi.val.as_f64();
        let b = other.lo.val.as_f64();
        if a.is_infinite() || b.is_infinite() {
            f64::INFINITY
        } else {
            (b - a).max(0.0)
        }
    }

    pub fn is_singleton(self) -> Option<u64> {
        if self.lo.inclusive
            && self.hi.inclusive
            && let (BoundVal::Finite(a), BoundVal::Finite(b)) = (self.lo.val, self.hi.val)
            && a == b
        {
            return Some(a);
        }
        None
    }

    pub(super) fn format_short(self) -> String {
        if let Some(bits) = self.is_singleton() {
            return format_num(f64::from_bits(bits));
        }
        if self.lo.inclusive
            && self.hi.inclusive
            && matches!(self.lo.val, BoundVal::PosInf)
            && matches!(self.hi.val, BoundVal::PosInf)
        {
            return "+∞".to_string();
        }
        if self.lo.inclusive
            && self.hi.inclusive
            && matches!(self.lo.val, BoundVal::NegInf)
            && matches!(self.hi.val, BoundVal::NegInf)
        {
            return "-∞".to_string();
        }
        let lb = if self.lo.inclusive && !matches!(self.lo.val, BoundVal::NegInf) {
            '['
        } else {
            '('
        };
        let rb = if self.hi.inclusive && !matches!(self.hi.val, BoundVal::PosInf) {
            ']'
        } else {
            ')'
        };
        format!("{lb}{}, {}{rb}", self.lo.format_val(), self.hi.format_val())
    }
}
