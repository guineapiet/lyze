mod arith;
mod display;
mod interval;

use std::cmp::Ordering;

pub(crate) use interval::format_num;
pub use interval::{Bound, BoundVal, Interval};

const MAX_INTERVALS: usize = 4;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum NanState {
    Absent,
    Latent,
    Explicit,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum ZeroSign {
    Pos,
    Neg,
    Both,
}

impl ZeroSign {
    pub fn join(self, other: Self) -> Self {
        if self == other { self } else { Self::Both }
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct CmpMask(pub u8);

impl CmpMask {
    pub const LT: u8 = 1 << 0;
    pub const EQ: u8 = 1 << 1;
    pub const GT: u8 = 1 << 2;
    pub const UNORD: u8 = 1 << 3;
    pub const ALL: u8 = Self::LT | Self::EQ | Self::GT | Self::UNORD;

    pub const fn has(self, bit: u8) -> bool {
        (self.0 & bit) != 0
    }

    pub const fn complement(self) -> Self {
        Self((!self.0) & Self::ALL)
    }

    pub const fn lt() -> Self {
        Self(Self::LT)
    }

    pub const fn lte() -> Self {
        Self(Self::LT | Self::EQ)
    }

    pub const fn gt() -> Self {
        Self(Self::GT)
    }

    pub const fn gte() -> Self {
        Self(Self::GT | Self::EQ)
    }

    pub const fn eq() -> Self {
        Self(Self::EQ)
    }

    pub const fn neq() -> Self {
        Self(Self::LT | Self::GT | Self::UNORD)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct NumDomain {
    pub intervals: Vec<Interval>,
    pub is_int: bool,
    pub nan: NanState,
    pub zero_sign: ZeroSign,
}

impl NumDomain {
    pub fn top() -> Self {
        Self {
            intervals: vec![Interval::all()],
            is_int: false,
            nan: NanState::Latent,
            zero_sign: ZeroSign::Both,
        }
    }

    pub fn top_explicit_nan() -> Self {
        Self {
            intervals: vec![Interval::all()],
            is_int: false,
            nan: NanState::Explicit,
            zero_sign: ZeroSign::Both,
        }
    }

    pub fn nan_only() -> Self {
        Self {
            intervals: Vec::new(),
            is_int: false,
            nan: NanState::Explicit,
            zero_sign: ZeroSign::Both,
        }
    }

    pub fn explicit_nan() -> Self {
        Self::nan_only()
    }

    pub fn pos_inf() -> Self {
        Self {
            intervals: vec![Interval::singleton(f64::INFINITY)],
            is_int: false,
            nan: NanState::Absent,
            zero_sign: ZeroSign::Both,
        }
    }

    pub fn bottom() -> Self {
        Self {
            intervals: Vec::new(),
            is_int: false,
            nan: NanState::Absent,
            zero_sign: ZeroSign::Both,
        }
    }

    pub fn singleton(v: f64) -> Self {
        if v.is_nan() {
            return Self::nan_only();
        }
        let is_int = v.is_finite() && v.fract() == 0.0;
        let zero_sign = if v == 0.0 {
            if v.is_sign_negative() {
                ZeroSign::Neg
            } else {
                ZeroSign::Pos
            }
        } else {
            ZeroSign::Both
        };
        Self {
            intervals: vec![Interval::singleton(v)],
            is_int,
            nan: NanState::Absent,
            zero_sign,
        }
    }

    pub fn range(lo: Bound, hi: Bound, is_int: bool, nan: NanState) -> Self {
        let mut d = Self {
            intervals: vec![Interval { lo, hi }],
            is_int,
            nan,
            zero_sign: ZeroSign::Both,
        };
        d.normalize();
        d
    }

    pub fn closed(lo: f64, hi: f64, is_int: bool, nan: NanState) -> Self {
        Self::range(
            Bound::finite(lo, true),
            Bound::finite(hi, true),
            is_int,
            nan,
        )
    }

    pub fn non_negative_int() -> Self {
        Self::range(
            Bound::finite(0.0, true),
            Bound::pos_inf(false),
            true,
            NanState::Absent,
        )
    }

    pub fn all_ints() -> Self {
        Self::range(
            Bound::neg_inf(false),
            Bound::pos_inf(false),
            true,
            NanState::Absent,
        )
    }

    pub fn finite() -> Self {
        Self::range(
            Bound::neg_inf(false),
            Bound::pos_inf(false),
            false,
            NanState::Absent,
        )
    }

    pub fn unit_open_hi() -> Self {
        Self::range(
            Bound::finite(0.0, true),
            Bound::finite(1.0, false),
            false,
            NanState::Absent,
        )
    }

    pub fn int32() -> Self {
        Self::closed(i32::MIN as f64, i32::MAX as f64, true, NanState::Absent)
    }

    pub fn uint32() -> Self {
        Self::closed(0.0, u32::MAX as f64, true, NanState::Absent)
    }

    pub fn not_zero(is_int: bool, nan: NanState) -> Self {
        let mut d = Self {
            intervals: vec![
                Interval {
                    lo: Bound::neg_inf(true),
                    hi: Bound::finite(0.0, false),
                },
                Interval {
                    lo: Bound::finite(0.0, false),
                    hi: Bound::pos_inf(true),
                },
            ],
            is_int,
            nan,
            zero_sign: ZeroSign::Both,
        };
        d.normalize();
        d
    }

    pub fn normalize(&mut self) {
        if self.is_int {
            self.intervals = self
                .intervals
                .iter()
                .filter_map(|iv| iv.tighten_int())
                .collect();
        } else {
            self.intervals.retain(|iv| !iv.is_empty());
        }

        if self.intervals.is_empty() {
            self.is_int = false;
            self.zero_sign = ZeroSign::Both;
            return;
        }

        self.intervals
            .sort_by(|a, b| a.lo.cmp_as_lo(b.lo).then_with(|| a.hi.cmp_as_hi(b.hi)));

        let mut merged: Vec<Interval> = Vec::with_capacity(self.intervals.len());
        for iv in self.intervals.drain(..) {
            if let Some(last) = merged.last_mut()
                && last.overlaps_or_adjacent(iv, self.is_int)
            {
                if iv.hi.cmp_as_hi(last.hi) == Ordering::Greater {
                    last.hi = iv.hi;
                }
                continue;
            }
            merged.push(iv);
        }

        while merged.len() > MAX_INTERVALS {
            let mut best_idx = 0usize;
            let mut best_gap = f64::INFINITY;
            for i in 0..merged.len() - 1 {
                let g = merged[i].gap_to(merged[i + 1]);
                if g < best_gap || (g == best_gap && i == 0) {
                    best_gap = g;
                    best_idx = i;
                }
            }
            let right = merged.remove(best_idx + 1);
            merged[best_idx].hi = right.hi;
        }

        self.intervals = merged;
        if !self.contains_finite(0.0) {
            self.zero_sign = ZeroSign::Both;
        }
    }

    pub fn is_bottom(&self) -> bool {
        self.intervals.is_empty() && self.nan == NanState::Absent
    }

    pub fn is_top(&self) -> bool {
        !self.is_int
            && self.nan == NanState::Latent
            && self.zero_sign == ZeroSign::Both
            && self.intervals.len() == 1
            && self.intervals[0].lo.is_unbounded_lo()
            && self.intervals[0].hi.is_unbounded_hi()
    }

    pub fn singleton_f64(&self) -> Option<u64> {
        if self.nan == NanState::Absent && self.intervals.len() == 1 {
            let bits = self.intervals[0].is_singleton()?;
            if bits == 0 && self.zero_sign == ZeroSign::Neg {
                return Some(0x8000_0000_0000_0000);
            }
            return Some(bits);
        }
        None
    }

    pub fn exact_singleton_f64(&self) -> Option<u64> {
        if self.nan == NanState::Absent && self.intervals.len() == 1 {
            let bits = self.intervals[0].is_singleton()?;
            if bits == 0 {
                return match self.zero_sign {
                    ZeroSign::Pos => Some(0x0000_0000_0000_0000),
                    ZeroSign::Neg => Some(0x8000_0000_0000_0000),
                    ZeroSign::Both => None,
                };
            }
            return Some(bits);
        }
        None
    }

    pub fn contains_finite(&self, v: f64) -> bool {
        self.intervals.iter().any(|iv| iv.contains(v))
    }

    pub fn min_bound(&self) -> Option<Bound> {
        self.intervals.first().map(|iv| iv.lo)
    }

    pub fn max_bound(&self) -> Option<Bound> {
        self.intervals.last().map(|iv| iv.hi)
    }

    pub fn union(&self, other: &Self) -> Self {
        if self.is_bottom() {
            return other.clone();
        }
        if other.is_bottom() {
            return self.clone();
        }
        let mut intervals = Vec::with_capacity(self.intervals.len() + other.intervals.len());
        intervals.extend_from_slice(&self.intervals);
        intervals.extend_from_slice(&other.intervals);
        let is_int = match (self.intervals.is_empty(), other.intervals.is_empty()) {
            (true, false) => other.is_int,
            (false, true) => self.is_int,
            _ => self.is_int && other.is_int,
        };
        let nan = self.nan.max(other.nan);
        let zero_sign = self.zero_sign.join(other.zero_sign);
        let mut d = Self {
            intervals,
            is_int,
            nan,
            zero_sign,
        };
        d.normalize();
        d
    }

    pub fn intersect(&self, other: &Self) -> Self {
        let mut intervals = Vec::new();
        for &a in &self.intervals {
            for &b in &other.intervals {
                if let Some(c) = a.intersect(b) {
                    intervals.push(c);
                }
            }
        }
        let is_int = self.is_int || other.is_int;
        let nan = self.nan.min(other.nan);
        let zero_sign = match (self.zero_sign, other.zero_sign) {
            (ZeroSign::Both, z) | (z, ZeroSign::Both) => z,
            (a, b) if a == b => a,
            _ => ZeroSign::Both,
        };
        let mut d = Self {
            intervals,
            is_int,
            nan,
            zero_sign,
        };
        d.normalize();
        d
    }

    pub fn is_subset(&self, other: &Self) -> bool {
        if self.is_bottom() {
            return true;
        }
        if other.is_bottom() {
            return false;
        }
        if other.is_int && !self.is_int && !self.intervals.is_empty() {
            return false;
        }
        if self.nan > other.nan {
            return false;
        }
        if self.contains_finite(0.0)
            && other.contains_finite(0.0)
            && other.zero_sign != ZeroSign::Both
            && self.zero_sign != other.zero_sign
        {
            return false;
        }
        self.intervals
            .iter()
            .all(|&a| other.intervals.iter().any(|&b| a.is_subset(b)))
    }

    pub fn is_disjoint(&self, other: &Self) -> bool {
        if self.is_bottom() || other.is_bottom() {
            return true;
        }
        if self.nan != NanState::Absent && other.nan != NanState::Absent {
            return false;
        }
        self.intersect(other).intervals.is_empty()
    }

    pub fn exclude_singleton(&self, v: f64) -> Self {
        if v.is_nan() {
            let mut d = self.clone();
            d.nan = NanState::Absent;
            d.normalize();
            return d;
        }
        let mut out = Vec::new();
        for &iv in &self.intervals {
            if !iv.contains(v) {
                out.push(iv);
                continue;
            }
            let left = Interval {
                lo: iv.lo,
                hi: Bound::finite(v, false),
            };
            if !left.is_empty() {
                out.push(left);
            }
            let right = Interval {
                lo: Bound::finite(v, false),
                hi: iv.hi,
            };
            if !right.is_empty() {
                out.push(right);
            }
        }
        let mut d = Self {
            intervals: out,
            is_int: self.is_int,
            nan: self.nan,
            zero_sign: self.zero_sign,
        };
        d.normalize();
        d
    }

    pub fn widen_with_thresholds(&self, other: &Self, thresholds: &[f64]) -> Self {
        if self.is_bottom() {
            return other.clone();
        }
        if other.is_subset(self) {
            return self.clone();
        }
        let (Some(a_lo), Some(a_hi)) = (self.min_bound(), self.max_bound()) else {
            return self.union(other);
        };
        let (Some(b_lo), Some(b_hi)) = (other.min_bound(), other.max_bound()) else {
            return self.union(other);
        };

        let lo = if b_lo.cmp_as_lo(a_lo) == Ordering::Less {
            let bv = b_lo.val.as_f64();
            let mut picked = Bound::neg_inf(true);
            for &t in thresholds {
                if t.is_finite() && t <= bv {
                    let cand = Bound::finite(t, true);
                    if cand.cmp_as_lo(picked) == Ordering::Greater {
                        picked = cand;
                    }
                }
            }
            picked
        } else {
            a_lo
        };

        let hi = if b_hi.cmp_as_hi(a_hi) == Ordering::Greater {
            let bv = b_hi.val.as_f64();
            let mut picked = Bound::pos_inf(true);
            for &t in thresholds {
                if t.is_finite() && t >= bv {
                    let cand = Bound::finite(t, true);
                    if cand.cmp_as_hi(picked) == Ordering::Less {
                        picked = cand;
                    }
                }
            }
            picked
        } else {
            a_hi
        };

        let mut d = Self {
            intervals: vec![Interval { lo, hi }],
            is_int: self.is_int && other.is_int,
            nan: self.nan.max(other.nan),
            zero_sign: self.zero_sign.join(other.zero_sign),
        };
        d.normalize();
        d
    }
}
