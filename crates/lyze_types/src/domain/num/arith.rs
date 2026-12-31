use std::cmp::Ordering;

use super::{Bound, BoundVal, Interval, NanState, NumDomain, ZeroSign};

fn add_bound_inc(a: Bound, b: Bound, sum: f64) -> bool {
    if sum.is_infinite() {
        let a_inf = !a.val.is_finite();
        let b_inf = !b.val.is_finite();
        if a_inf || b_inf {
            (a_inf && a.inclusive) || (b_inf && b.inclusive)
        } else {
            true
        }
    } else {
        a.inclusive && b.inclusive
    }
}

fn js_math_round(x: f64) -> f64 {
    if !x.is_finite() || x.abs() >= 4_503_599_627_370_496.0 {
        return x;
    }
    if (-0.5..0.5).contains(&x) {
        return 0.0;
    }
    let f = x.floor();
    if x - f >= 0.5 { f + 1.0 } else { f }
}

impl NumDomain {
    pub fn neg(&self) -> Self {
        let intervals = self
            .intervals
            .iter()
            .map(|&iv| Interval {
                lo: Bound::finite(-iv.hi.val.as_f64(), iv.hi.inclusive),
                hi: Bound::finite(-iv.lo.val.as_f64(), iv.lo.inclusive),
            })
            .collect();
        let zero_sign = match self.zero_sign {
            ZeroSign::Pos => ZeroSign::Neg,
            ZeroSign::Neg => ZeroSign::Pos,
            ZeroSign::Both => ZeroSign::Both,
        };
        let mut d = Self {
            intervals,
            is_int: self.is_int,
            nan: self.nan,
            zero_sign,
        };
        d.normalize();
        d
    }

    pub fn add(&self, other: &Self) -> Self {
        if self.is_bottom() || other.is_bottom() {
            return Self::bottom();
        }
        if self.is_pure_nan() || other.is_pure_nan() {
            return Self::explicit_nan();
        }
        if (self.is_only_pos_inf() && other.is_only_neg_inf())
            || (self.is_only_neg_inf() && other.is_only_pos_inf())
        {
            return Self::explicit_nan();
        }
        let mut out = Vec::new();
        for &a in &self.intervals {
            for &b in &other.intervals {
                let lo_v = a.lo.val.as_f64() + b.lo.val.as_f64();
                let hi_v = a.hi.val.as_f64() + b.hi.val.as_f64();
                if lo_v.is_nan() || hi_v.is_nan() {
                    out.push(Interval::all());
                } else {
                    out.push(Interval {
                        lo: Bound::finite(lo_v, add_bound_inc(a.lo, b.lo, lo_v)),
                        hi: Bound::finite(hi_v, add_bound_inc(a.hi, b.hi, hi_v)),
                    });
                }
            }
        }
        let mut nan = self.nan.max(other.nan);
        let has_inf_pair =
            self.has_pos_inf() && other.has_neg_inf() || self.has_neg_inf() && other.has_pos_inf();
        if has_inf_pair {
            nan = NanState::Explicit;
        }
        let any_inclusive_inf = out.iter().any(|iv| {
            (!iv.lo.val.is_finite() && iv.lo.inclusive)
                || (!iv.hi.val.is_finite() && iv.hi.inclusive)
        });
        let mut d = Self {
            intervals: out,
            is_int: self.is_int && other.is_int && !any_inclusive_inf,
            nan,
            zero_sign: ZeroSign::Both,
        };
        d.normalize();
        d
    }

    pub fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    pub fn mul(&self, other: &Self) -> Self {
        if self.is_bottom() || other.is_bottom() {
            return Self::bottom();
        }
        if self.is_pure_nan() || other.is_pure_nan() {
            return Self::explicit_nan();
        }
        if (self.is_only_inf() && other.is_only_zero())
            || (self.is_only_zero() && other.is_only_inf())
        {
            return Self::explicit_nan();
        }
        let mut out = Vec::new();
        let mut nan = self.nan.max(other.nan);
        for &a in &self.intervals {
            for &b in &other.intervals {
                let corners = [
                    (
                        a.lo.val.as_f64(),
                        a.lo.inclusive,
                        b.lo.val.as_f64(),
                        b.lo.inclusive,
                    ),
                    (
                        a.lo.val.as_f64(),
                        a.lo.inclusive,
                        b.hi.val.as_f64(),
                        b.hi.inclusive,
                    ),
                    (
                        a.hi.val.as_f64(),
                        a.hi.inclusive,
                        b.lo.val.as_f64(),
                        b.lo.inclusive,
                    ),
                    (
                        a.hi.val.as_f64(),
                        a.hi.inclusive,
                        b.hi.val.as_f64(),
                        b.hi.inclusive,
                    ),
                ];
                let mut any_nan = false;
                let mut min_b: Option<Bound> = None;
                let mut max_b: Option<Bound> = None;
                for (x, xi, y, yi) in corners {
                    let p = x * y;
                    if p.is_nan() {
                        any_nan = true;
                        continue;
                    }
                    let inc = if p.is_infinite() {
                        let x_inf = x.is_infinite();
                        let y_inf = y.is_infinite();
                        if x_inf || y_inf {
                            (x_inf && xi) || (y_inf && yi)
                        } else {
                            true
                        }
                    } else if x == 0.0 && y.is_finite() {
                        xi
                    } else if y == 0.0 && x.is_finite() {
                        yi
                    } else {
                        xi && yi
                    };
                    let cb = Bound::finite(p, inc);
                    min_b = Some(match min_b {
                        Some(m) if cb.cmp_as_lo(m) == Ordering::Less => cb,
                        Some(m) => m,
                        None => cb,
                    });
                    max_b = Some(match max_b {
                        Some(m) if cb.cmp_as_hi(m) == Ordering::Greater => cb,
                        Some(m) => m,
                        None => cb,
                    });
                }
                if any_nan {
                    nan = NanState::Explicit;
                    out.push(Interval::all());
                } else if let (Some(lo), Some(hi)) = (min_b, max_b) {
                    out.push(Interval { lo, hi });
                }
            }
        }
        let any_inclusive_inf = out.iter().any(|iv| {
            (!iv.lo.val.is_finite() && iv.lo.inclusive)
                || (!iv.hi.val.is_finite() && iv.hi.inclusive)
        });
        let mut d = Self {
            intervals: out,
            is_int: self.is_int
                && other.is_int
                && self.is_all_finite()
                && other.is_all_finite()
                && !any_inclusive_inf,
            nan,
            zero_sign: ZeroSign::Both,
        };
        d.normalize();
        d
    }

    pub fn div(&self, other: &Self) -> Self {
        if self.is_bottom() || other.is_bottom() {
            return Self::bottom();
        }
        if self.is_pure_nan() || other.is_pure_nan() {
            return Self::explicit_nan();
        }
        if (self.is_only_zero() && other.is_only_zero())
            || (self.is_only_inf() && other.is_only_inf())
        {
            return Self::explicit_nan();
        }
        if let (Some(a), Some(b)) = (self.exact_singleton_f64(), other.exact_singleton_f64()) {
            return Self::singleton(f64::from_bits(a) / f64::from_bits(b));
        }
        let mut nan = self.nan.max(other.nan);
        if other.contains_finite(0.0) {
            if self.contains_finite(0.0) {
                nan = NanState::Explicit;
            }
            return Self {
                intervals: vec![Interval::all()],
                is_int: false,
                nan,
                zero_sign: ZeroSign::Both,
            };
        }
        if let Some(c_bits) = other.singleton_f64() {
            let c = f64::from_bits(c_bits);
            if c.is_finite() && c != 0.0 {
                let mut out = Vec::with_capacity(self.intervals.len());
                for &iv in &self.intervals {
                    let lo_v = iv.lo.val.as_f64() / c;
                    let hi_v = iv.hi.val.as_f64() / c;
                    if c > 0.0 {
                        out.push(Interval {
                            lo: Bound::finite(lo_v, iv.lo.inclusive),
                            hi: Bound::finite(hi_v, iv.hi.inclusive),
                        });
                    } else {
                        out.push(Interval {
                            lo: Bound::finite(hi_v, iv.hi.inclusive),
                            hi: Bound::finite(lo_v, iv.lo.inclusive),
                        });
                    }
                }
                let mut d = Self {
                    intervals: out,
                    is_int: false,
                    nan,
                    zero_sign: ZeroSign::Both,
                };
                d.normalize();
                return d;
            }
        }
        Self {
            intervals: vec![Interval::all()],
            is_int: false,
            nan,
            zero_sign: ZeroSign::Both,
        }
    }

    pub fn rem(&self, other: &Self) -> Self {
        if self.is_bottom() || other.is_bottom() {
            return Self::bottom();
        }
        if self.is_pure_nan() || other.is_pure_nan() {
            return Self::explicit_nan();
        }
        if self.is_only_inf() || other.is_only_zero() {
            return Self::explicit_nan();
        }
        let mut nan = self.nan.max(other.nan);
        if self.has_pos_inf() || self.has_neg_inf() || other.contains_finite(0.0) {
            nan = NanState::Explicit;
        }
        if let (Some(a_lo), Some(a_hi), Some(b_lo), Some(b_hi)) = (
            self.min_bound(),
            self.max_bound(),
            other.min_bound(),
            other.max_bound(),
        ) && b_lo.val.is_finite()
            && b_hi.val.is_finite()
        {
            let max_abs_b = b_lo.val.as_f64().abs().max(b_hi.val.as_f64().abs());
            if max_abs_b > 0.0 {
                let both_int = self.is_int && other.is_int;
                let lo_val = if a_lo.val.as_f64() < 0.0 {
                    if both_int {
                        -(max_abs_b.floor() - 1.0)
                    } else {
                        -max_abs_b
                    }
                } else {
                    0.0
                };
                let hi_val = if a_hi.val.as_f64() > 0.0 {
                    if both_int {
                        max_abs_b.floor() - 1.0
                    } else {
                        max_abs_b
                    }
                } else {
                    0.0
                };
                let lo_inc = both_int || a_lo.val.as_f64() >= 0.0;
                let hi_inc = both_int || a_hi.val.as_f64() <= 0.0;
                let mut d = Self {
                    intervals: vec![Interval {
                        lo: Bound::finite(lo_val, lo_inc),
                        hi: Bound::finite(hi_val, hi_inc),
                    }],
                    is_int: both_int,
                    nan,
                    zero_sign: ZeroSign::Both,
                };
                d.normalize();
                return d;
            }
        }
        Self {
            intervals: vec![Interval::all()],
            is_int: false,
            nan,
            zero_sign: ZeroSign::Both,
        }
    }

    pub fn pow(&self, other: &Self) -> Self {
        if self.is_bottom() || other.is_bottom() {
            return Self::bottom();
        }
        if (other.is_only_pos_inf() || other.is_only_neg_inf())
            && self
                .exact_singleton_f64()
                .is_some_and(|b| f64::from_bits(b).abs() == 1.0)
        {
            return Self::explicit_nan();
        }
        if let (Some(a), Some(b)) = (self.exact_singleton_f64(), other.exact_singleton_f64()) {
            let base = f64::from_bits(a);
            let exp = f64::from_bits(b);
            if exp == 0.0 {
                return Self::singleton(1.0);
            }
            if exp.is_nan() {
                return Self::explicit_nan();
            }
            if exp.is_infinite() && base.abs() == 1.0 {
                return Self::explicit_nan();
            }
            return Self::singleton(base.powf(exp));
        }
        if let Some(exp_bits) = other.singleton_f64() {
            let exp = f64::from_bits(exp_bits);
            if exp == 2.0 {
                return self.mul(self);
            }
            if exp == 0.0 {
                return Self::singleton(1.0);
            }
        }
        let mut nan = self.nan.max(other.nan);
        if (other.has_pos_inf() || other.has_neg_inf())
            && (self.contains_finite(1.0) || self.contains_finite(-1.0))
        {
            nan = NanState::Explicit;
        }
        if self.min_bound().is_some_and(|b| b.val.as_f64() < 0.0) && !other.is_int {
            nan = NanState::Explicit;
        }
        Self {
            intervals: vec![Interval::all()],
            is_int: false,
            nan,
            zero_sign: ZeroSign::Both,
        }
    }

    pub fn bit_or_zero(&self) -> Self {
        Self::int32()
    }

    pub fn ushr_zero(&self) -> Self {
        Self::uint32()
    }

    fn finalize_rounding(out: Vec<Interval>, nan: NanState) -> Self {
        let has_inf = out.iter().any(|iv| {
            (matches!(iv.lo.val, BoundVal::NegInf) && iv.lo.inclusive)
                || (matches!(iv.hi.val, BoundVal::PosInf) && iv.hi.inclusive)
        });
        let mut d = Self {
            intervals: out,
            is_int: !has_inf,
            nan,
            zero_sign: ZeroSign::Both,
        };
        d.normalize();
        d
    }

    pub fn math_floor(&self) -> Self {
        if self.is_pure_nan() {
            return Self::explicit_nan();
        }
        let out = self
            .intervals
            .iter()
            .map(|&iv| {
                let lo_v = iv.lo.val.as_f64();
                let hi_v = iv.hi.val.as_f64();
                let new_lo = lo_v.floor();
                let new_hi = if !iv.hi.inclusive && hi_v.is_finite() && hi_v.fract() == 0.0 {
                    hi_v - 1.0
                } else {
                    hi_v.floor()
                };
                Interval {
                    lo: Bound::finite(
                        new_lo,
                        if new_lo.is_finite() {
                            true
                        } else {
                            iv.lo.inclusive
                        },
                    ),
                    hi: Bound::finite(
                        new_hi,
                        if new_hi.is_finite() {
                            true
                        } else {
                            iv.hi.inclusive
                        },
                    ),
                }
            })
            .collect();
        Self::finalize_rounding(out, self.nan)
    }

    pub fn math_ceil(&self) -> Self {
        if self.is_pure_nan() {
            return Self::explicit_nan();
        }
        let out = self
            .intervals
            .iter()
            .map(|&iv| {
                let lo_v = iv.lo.val.as_f64();
                let hi_v = iv.hi.val.as_f64();
                let new_lo = if !iv.lo.inclusive && lo_v.is_finite() && lo_v.fract() == 0.0 {
                    lo_v + 1.0
                } else {
                    lo_v.ceil()
                };
                let new_hi = hi_v.ceil();
                Interval {
                    lo: Bound::finite(
                        new_lo,
                        if new_lo.is_finite() {
                            true
                        } else {
                            iv.lo.inclusive
                        },
                    ),
                    hi: Bound::finite(
                        new_hi,
                        if new_hi.is_finite() {
                            true
                        } else {
                            iv.hi.inclusive
                        },
                    ),
                }
            })
            .collect();
        Self::finalize_rounding(out, self.nan)
    }

    pub fn math_trunc(&self) -> Self {
        if self.is_pure_nan() {
            return Self::explicit_nan();
        }
        let out = self
            .intervals
            .iter()
            .map(|&iv| {
                let new_lo = iv.lo.val.as_f64().trunc();
                let new_hi = iv.hi.val.as_f64().trunc();
                Interval {
                    lo: Bound::finite(
                        new_lo,
                        if new_lo.is_finite() {
                            true
                        } else {
                            iv.lo.inclusive
                        },
                    ),
                    hi: Bound::finite(
                        new_hi,
                        if new_hi.is_finite() {
                            true
                        } else {
                            iv.hi.inclusive
                        },
                    ),
                }
            })
            .collect();
        Self::finalize_rounding(out, self.nan)
    }

    pub fn math_round(&self) -> Self {
        if self.is_pure_nan() {
            return Self::explicit_nan();
        }
        let out = self
            .intervals
            .iter()
            .map(|&iv| {
                let new_lo = js_math_round(iv.lo.val.as_f64());
                let new_hi = js_math_round(iv.hi.val.as_f64());
                Interval {
                    lo: Bound::finite(
                        new_lo,
                        if new_lo.is_finite() {
                            true
                        } else {
                            iv.lo.inclusive
                        },
                    ),
                    hi: Bound::finite(
                        new_hi,
                        if new_hi.is_finite() {
                            true
                        } else {
                            iv.hi.inclusive
                        },
                    ),
                }
            })
            .collect();
        Self::finalize_rounding(out, self.nan)
    }

    pub fn math_abs(&self) -> Self {
        if self.is_pure_nan() {
            return Self::explicit_nan();
        }
        let mut out = Vec::new();
        for &iv in &self.intervals {
            let lo = iv.lo.val.as_f64();
            let hi = iv.hi.val.as_f64();
            if lo >= 0.0 {
                out.push(iv);
            } else if hi <= 0.0 {
                out.push(Interval {
                    lo: Bound::finite(-hi, iv.hi.inclusive),
                    hi: Bound::finite(-lo, iv.lo.inclusive),
                });
            } else {
                let max_b = if (-lo) > hi {
                    Bound::finite(-lo, iv.lo.inclusive)
                } else if hi > (-lo) {
                    Bound::finite(hi, iv.hi.inclusive)
                } else {
                    Bound::finite(hi, iv.lo.inclusive || iv.hi.inclusive)
                };
                out.push(Interval {
                    lo: Bound::finite(0.0, true),
                    hi: max_b,
                });
            }
        }
        let mut d = Self {
            intervals: out,
            is_int: self.is_int,
            nan: self.nan,
            zero_sign: ZeroSign::Pos,
        };
        d.normalize();
        d
    }

    pub fn math_sqrt(&self) -> Self {
        let mut nan = self.nan;
        let mut out = Vec::new();
        for &iv in &self.intervals {
            if iv.lo.val.as_f64() < 0.0 {
                nan = NanState::Explicit;
            }
            if iv.hi.val.as_f64() >= 0.0 {
                let lo_v = iv.lo.val.as_f64().max(0.0).sqrt();
                let hi_v = iv.hi.val.as_f64().sqrt();
                out.push(Interval {
                    lo: Bound::finite(lo_v, iv.lo.val.as_f64() < 0.0 || iv.lo.inclusive),
                    hi: Bound::finite(hi_v, iv.hi.inclusive),
                });
            }
        }
        let mut d = Self {
            intervals: out,
            is_int: false,
            nan,
            zero_sign: ZeroSign::Both,
        };
        d.normalize();
        d
    }

    pub fn math_min(&self, other: &Self) -> Self {
        let (Some(a_lo), Some(a_hi), Some(b_lo), Some(b_hi)) = (
            self.min_bound(),
            self.max_bound(),
            other.min_bound(),
            other.max_bound(),
        ) else {
            return Self::nan_only();
        };
        let lo = if a_lo.cmp_as_lo(b_lo) == Ordering::Less {
            a_lo
        } else {
            b_lo
        };
        let hi = if a_hi.cmp_as_hi(b_hi) == Ordering::Less {
            a_hi
        } else {
            b_hi
        };
        let mut d = Self {
            intervals: vec![Interval { lo, hi }],
            is_int: self.is_int && other.is_int,
            nan: self.nan.max(other.nan),
            zero_sign: ZeroSign::Both,
        };
        d.normalize();
        d
    }

    pub fn math_max(&self, other: &Self) -> Self {
        let (Some(a_lo), Some(a_hi), Some(b_lo), Some(b_hi)) = (
            self.min_bound(),
            self.max_bound(),
            other.min_bound(),
            other.max_bound(),
        ) else {
            return Self::nan_only();
        };
        let lo = if a_lo.cmp_as_lo(b_lo) == Ordering::Greater {
            a_lo
        } else {
            b_lo
        };
        let hi = if a_hi.cmp_as_hi(b_hi) == Ordering::Greater {
            a_hi
        } else {
            b_hi
        };
        let mut d = Self {
            intervals: vec![Interval { lo, hi }],
            is_int: self.is_int && other.is_int,
            nan: self.nan.max(other.nan),
            zero_sign: ZeroSign::Both,
        };
        d.normalize();
        d
    }

    pub fn has_pos_inf(&self) -> bool {
        self.intervals
            .iter()
            .any(|iv| matches!(iv.hi.val, BoundVal::PosInf) && iv.hi.inclusive)
    }

    fn has_neg_inf(&self) -> bool {
        self.intervals
            .iter()
            .any(|iv| matches!(iv.lo.val, BoundVal::NegInf) && iv.lo.inclusive)
    }

    fn is_all_finite(&self) -> bool {
        self.intervals
            .iter()
            .all(|iv| iv.lo.val.is_finite() && iv.hi.val.is_finite())
    }

    pub fn is_pure_nan(&self) -> bool {
        self.intervals.is_empty() && self.nan != NanState::Absent
    }

    fn is_only_zero(&self) -> bool {
        self.nan == NanState::Absent
            && self
                .singleton_f64()
                .is_some_and(|b| f64::from_bits(b) == 0.0)
    }

    fn is_only_pos_inf(&self) -> bool {
        self.nan == NanState::Absent
            && self.intervals.len() == 1
            && matches!(self.intervals[0].lo.val, BoundVal::PosInf)
            && matches!(self.intervals[0].hi.val, BoundVal::PosInf)
    }

    fn is_only_neg_inf(&self) -> bool {
        self.nan == NanState::Absent
            && self.intervals.len() == 1
            && matches!(self.intervals[0].lo.val, BoundVal::NegInf)
            && matches!(self.intervals[0].hi.val, BoundVal::NegInf)
    }

    fn is_only_inf(&self) -> bool {
        self.is_only_pos_inf() || self.is_only_neg_inf()
    }
}
