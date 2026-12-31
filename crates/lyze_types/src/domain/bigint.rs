use std::cmp::Ordering;

use super::num::CmpMask;

const MAX_BIGINT_INTERVALS: usize = 4;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct BigIntInterval {
    pub lo: Option<i128>,
    pub hi: Option<i128>,
}

impl BigIntInterval {
    pub fn all() -> Self {
        Self { lo: None, hi: None }
    }

    pub fn singleton(v: i128) -> Self {
        Self {
            lo: Some(v),
            hi: Some(v),
        }
    }

    pub fn is_empty(&self) -> bool {
        matches!((self.lo, self.hi), (Some(a), Some(b)) if a > b)
    }

    pub fn contains(&self, v: i128) -> bool {
        let lo_ok = self.lo.is_none_or(|a| v >= a);
        let hi_ok = self.hi.is_none_or(|b| v <= b);
        lo_ok && hi_ok
    }

    pub fn intersect(&self, other: &Self) -> Option<Self> {
        let lo = match (self.lo, other.lo) {
            (Some(a), Some(b)) => Some(a.max(b)),
            (Some(a), None) | (None, Some(a)) => Some(a),
            (None, None) => None,
        };
        let hi = match (self.hi, other.hi) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) | (None, Some(a)) => Some(a),
            (None, None) => None,
        };
        let iv = Self { lo, hi };
        if iv.is_empty() { None } else { Some(iv) }
    }

    pub fn is_subset(&self, other: &Self) -> bool {
        let lo_ok = match (self.lo, other.lo) {
            (_, None) => true,
            (None, Some(_)) => false,
            (Some(a), Some(b)) => a >= b,
        };
        let hi_ok = match (self.hi, other.hi) {
            (_, None) => true,
            (None, Some(_)) => false,
            (Some(a), Some(b)) => a <= b,
        };
        lo_ok && hi_ok
    }

    pub fn overlaps_or_adjacent(&self, other: &Self) -> bool {
        match (self.hi, other.lo) {
            (Some(a), Some(b)) => a.saturating_add(1) >= b,
            _ => true,
        }
    }

    pub fn gap_to(&self, other: &Self) -> u128 {
        match (self.hi, other.lo) {
            (Some(a), Some(b)) => {
                if b > a {
                    b.abs_diff(a)
                } else {
                    0
                }
            }
            _ => u128::MAX,
        }
    }

    fn cmp_lo(a: Option<i128>, b: Option<i128>) -> Ordering {
        match (a, b) {
            (None, None) => Ordering::Equal,
            (None, Some(_)) => Ordering::Less,
            (Some(_), None) => Ordering::Greater,
            (Some(x), Some(y)) => x.cmp(&y),
        }
    }

    fn cmp_hi(a: Option<i128>, b: Option<i128>) -> Ordering {
        match (a, b) {
            (None, None) => Ordering::Equal,
            (None, Some(_)) => Ordering::Greater,
            (Some(_), None) => Ordering::Less,
            (Some(x), Some(y)) => x.cmp(&y),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BigIntDomain {
    pub intervals: Vec<BigIntInterval>,
}

impl BigIntDomain {
    pub fn top() -> Self {
        Self {
            intervals: vec![BigIntInterval::all()],
        }
    }

    pub fn bottom() -> Self {
        Self {
            intervals: Vec::new(),
        }
    }

    pub fn singleton(v: i128) -> Self {
        Self {
            intervals: vec![BigIntInterval::singleton(v)],
        }
    }

    pub fn from_intervals(intervals: Vec<BigIntInterval>) -> Self {
        let mut d = Self { intervals };
        d.normalize();
        d
    }

    pub fn range(lo: Option<i128>, hi: Option<i128>) -> Self {
        Self::from_intervals(vec![BigIntInterval { lo, hi }])
    }

    pub fn not_zero() -> Self {
        Self::from_intervals(vec![
            BigIntInterval {
                lo: None,
                hi: Some(-1),
            },
            BigIntInterval {
                lo: Some(1),
                hi: None,
            },
        ])
    }

    pub fn normalize(&mut self) {
        self.intervals.retain(|iv| !iv.is_empty());
        if self.intervals.is_empty() {
            return;
        }
        self.intervals.sort_by(|a, b| {
            BigIntInterval::cmp_lo(a.lo, b.lo).then_with(|| BigIntInterval::cmp_hi(a.hi, b.hi))
        });

        let mut merged: Vec<BigIntInterval> = Vec::with_capacity(self.intervals.len());
        for iv in self.intervals.drain(..) {
            if let Some(last) = merged.last_mut()
                && last.overlaps_or_adjacent(&iv)
            {
                if BigIntInterval::cmp_hi(iv.hi, last.hi) == Ordering::Greater {
                    last.hi = iv.hi;
                }
                continue;
            }
            merged.push(iv);
        }

        while merged.len() > MAX_BIGINT_INTERVALS {
            let mut best_idx = 0usize;
            let mut best_gap = u128::MAX;
            for i in 0..merged.len() - 1 {
                let g = merged[i].gap_to(&merged[i + 1]);
                if g < best_gap {
                    best_gap = g;
                    best_idx = i;
                }
            }
            let right = merged.remove(best_idx + 1);
            merged[best_idx].hi = right.hi;
        }

        self.intervals = merged;
    }

    pub fn is_bottom(&self) -> bool {
        self.intervals.is_empty()
    }

    pub fn is_top(&self) -> bool {
        self.intervals.len() == 1
            && self.intervals[0].lo.is_none()
            && self.intervals[0].hi.is_none()
    }

    pub fn singleton_value(&self) -> Option<i128> {
        if self.intervals.len() == 1
            && let (Some(a), Some(b)) = (self.intervals[0].lo, self.intervals[0].hi)
            && a == b
        {
            return Some(a);
        }
        None
    }

    pub fn union(&self, other: &Self) -> Self {
        let mut ivs = Vec::with_capacity(self.intervals.len() + other.intervals.len());
        ivs.extend_from_slice(&self.intervals);
        ivs.extend_from_slice(&other.intervals);
        Self::from_intervals(ivs)
    }

    pub fn intersect(&self, other: &Self) -> Self {
        let mut ivs = Vec::new();
        for a in &self.intervals {
            for b in &other.intervals {
                if let Some(c) = a.intersect(b) {
                    ivs.push(c);
                }
            }
        }
        Self::from_intervals(ivs)
    }

    pub fn is_subset(&self, other: &Self) -> bool {
        self.intervals
            .iter()
            .all(|a| other.intervals.iter().any(|b| a.is_subset(b)))
    }

    pub fn is_disjoint(&self, other: &Self) -> bool {
        self.intersect(other).is_bottom()
    }

    pub fn contains(&self, v: i128) -> bool {
        self.intervals.iter().any(|iv| iv.contains(v))
    }

    pub fn exclude_singleton(&self, v: i128) -> Self {
        let mut out = Vec::new();
        for iv in &self.intervals {
            if !iv.contains(v) {
                out.push(*iv);
                continue;
            }
            if let Some(lo_hi) = v.checked_sub(1) {
                let left = BigIntInterval {
                    lo: iv.lo,
                    hi: Some(lo_hi),
                };
                if !left.is_empty() {
                    out.push(left);
                }
            }
            if let Some(hi_lo) = v.checked_add(1) {
                let right = BigIntInterval {
                    lo: Some(hi_lo),
                    hi: iv.hi,
                };
                if !right.is_empty() {
                    out.push(right);
                }
            }
        }
        Self::from_intervals(out)
    }

    pub fn narrow_cmp(&self, mask: CmpMask, c: i128) -> Self {
        let lt = mask.has(CmpMask::LT);
        let eq = mask.has(CmpMask::EQ);
        let gt = mask.has(CmpMask::GT);

        match (lt, eq, gt) {
            (true, true, true) => self.clone(),
            (false, false, false) => Self::bottom(),
            (true, false, false) => match c.checked_sub(1) {
                Some(hi) => self.intersect(&Self::range(None, Some(hi))),
                None => Self::bottom(),
            },
            (true, true, false) => self.intersect(&Self::range(None, Some(c))),
            (false, false, true) => match c.checked_add(1) {
                Some(lo) => self.intersect(&Self::range(Some(lo), None)),
                None => Self::bottom(),
            },
            (false, true, true) => self.intersect(&Self::range(Some(c), None)),
            (false, true, false) => self.intersect(&Self::singleton(c)),
            (true, false, true) => self.exclude_singleton(c),
        }
    }

    pub fn neg(&self) -> Self {
        let mut out = Vec::with_capacity(self.intervals.len());
        for iv in &self.intervals {
            let lo = iv.hi.and_then(|v| v.checked_neg());
            let hi = iv.lo.and_then(|v| v.checked_neg());
            out.push(BigIntInterval { lo, hi });
        }
        Self::from_intervals(out)
    }

    pub fn add(&self, other: &Self) -> Self {
        if self.is_bottom() || other.is_bottom() {
            return Self::bottom();
        }
        let mut out = Vec::new();
        for a in &self.intervals {
            for b in &other.intervals {
                let lo = match (a.lo, b.lo) {
                    (Some(x), Some(y)) => x.checked_add(y),
                    _ => None,
                };
                let hi = match (a.hi, b.hi) {
                    (Some(x), Some(y)) => x.checked_add(y),
                    _ => None,
                };
                out.push(BigIntInterval { lo, hi });
            }
        }
        Self::from_intervals(out)
    }

    pub fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    pub fn mul(&self, other: &Self) -> Self {
        if self.is_bottom() || other.is_bottom() {
            return Self::bottom();
        }
        let mut out = Vec::new();
        for a in &self.intervals {
            for b in &other.intervals {
                let (Some(a0), Some(a1), Some(b0), Some(b1)) = (a.lo, a.hi, b.lo, b.hi) else {
                    if a.lo == Some(0) && a.hi == Some(0) || b.lo == Some(0) && b.hi == Some(0) {
                        out.push(BigIntInterval::singleton(0));
                    } else {
                        out.push(BigIntInterval::all());
                    }
                    continue;
                };
                let products = [
                    a0.checked_mul(b0),
                    a0.checked_mul(b1),
                    a1.checked_mul(b0),
                    a1.checked_mul(b1),
                ];
                if let (Some(p0), Some(p1), Some(p2), Some(p3)) =
                    (products[0], products[1], products[2], products[3])
                {
                    let lo = p0.min(p1).min(p2).min(p3);
                    let hi = p0.max(p1).max(p2).max(p3);
                    out.push(BigIntInterval {
                        lo: Some(lo),
                        hi: Some(hi),
                    });
                } else {
                    out.push(BigIntInterval::all());
                }
            }
        }
        Self::from_intervals(out)
    }

    pub fn div(&self, other: &Self) -> Self {
        if self.is_bottom() || other.is_bottom() {
            return Self::bottom();
        }
        if other.singleton_value() == Some(0) {
            return Self::bottom();
        }
        let mut out = Vec::new();
        for a in &self.intervals {
            for b in &other.intervals {
                if b.contains(0) {
                    out.push(BigIntInterval::all());
                    continue;
                }
                let (Some(a0), Some(a1), Some(b0), Some(b1)) = (a.lo, a.hi, b.lo, b.hi) else {
                    out.push(BigIntInterval::all());
                    continue;
                };
                let qs = [
                    a0.checked_div(b0),
                    a0.checked_div(b1),
                    a1.checked_div(b0),
                    a1.checked_div(b1),
                ];
                if let (Some(q0), Some(q1), Some(q2), Some(q3)) = (qs[0], qs[1], qs[2], qs[3]) {
                    let lo = q0.min(q1).min(q2).min(q3);
                    let hi = q0.max(q1).max(q2).max(q3);
                    out.push(BigIntInterval {
                        lo: Some(lo),
                        hi: Some(hi),
                    });
                } else {
                    out.push(BigIntInterval::all());
                }
            }
        }
        Self::from_intervals(out)
    }

    pub fn bit_not(&self) -> Self {
        if let Some(v) = self.singleton_value() {
            Self::singleton(!v)
        } else if self.is_bottom() {
            Self::bottom()
        } else {
            Self::top()
        }
    }

    pub fn bit_and(&self, other: &Self) -> Self {
        if let (Some(a), Some(b)) = (self.singleton_value(), other.singleton_value()) {
            Self::singleton(a & b)
        } else if self.is_bottom() || other.is_bottom() {
            Self::bottom()
        } else {
            Self::top()
        }
    }

    pub fn bit_or(&self, other: &Self) -> Self {
        if let (Some(a), Some(b)) = (self.singleton_value(), other.singleton_value()) {
            Self::singleton(a | b)
        } else if self.is_bottom() || other.is_bottom() {
            Self::bottom()
        } else {
            Self::top()
        }
    }

    pub fn bit_xor(&self, other: &Self) -> Self {
        if let (Some(a), Some(b)) = (self.singleton_value(), other.singleton_value()) {
            Self::singleton(a ^ b)
        } else if self.is_bottom() || other.is_bottom() {
            Self::bottom()
        } else {
            Self::top()
        }
    }

    pub fn shl(&self, other: &Self) -> Self {
        if self.is_bottom() || other.is_bottom() {
            return Self::bottom();
        }
        if let (Some(a), Some(b)) = (self.singleton_value(), other.singleton_value()) {
            if a == 0 {
                return Self::singleton(0);
            }
            if b == 0 {
                return Self::singleton(a);
            }
            if (1..=126).contains(&b)
                && let Some(res) = a.checked_mul(1i128 << (b as u32))
            {
                return Self::singleton(res);
            }
            if b > 0 {
                return if a > 0 {
                    Self::from_intervals(vec![BigIntInterval {
                        lo: Some(1),
                        hi: None,
                    }])
                } else {
                    Self::from_intervals(vec![BigIntInterval {
                        lo: None,
                        hi: Some(-1),
                    }])
                };
            }
        }
        Self::top()
    }

    pub fn shr(&self, other: &Self) -> Self {
        if self.is_bottom() || other.is_bottom() {
            return Self::bottom();
        }
        if let (Some(a), Some(b)) = (self.singleton_value(), other.singleton_value())
            && b >= 0
        {
            if b >= 127 {
                return Self::singleton(if a < 0 { -1 } else { 0 });
            }
            return Self::singleton(a >> (b as u32));
        }
        Self::top()
    }

    pub fn display(&self) -> String {
        if self.is_bottom() {
            return "never".to_string();
        }
        if self.is_top() {
            return "bigint".to_string();
        }
        if let Some(v) = self.singleton_value() {
            return format!("{v}n");
        }
        if self.intervals.len() == 2
            && self.intervals[0].lo.is_none()
            && self.intervals[0].hi == Some(-1)
            && self.intervals[1].lo == Some(1)
            && self.intervals[1].hi.is_none()
        {
            return "bigint (!= 0n)".to_string();
        }
        if self.intervals.len() == 1 {
            let iv = self.intervals[0];
            return match (iv.lo, iv.hi) {
                (Some(a), None) => format!("bigint (>= {a}n)"),
                (None, Some(b)) => format!("bigint (<= {b}n)"),
                (Some(a), Some(b)) => format!("bigint ([{a}n, {b}n])"),
                (None, None) => "bigint".to_string(),
            };
        }
        let parts: Vec<String> = self
            .intervals
            .iter()
            .map(|iv| match (iv.lo, iv.hi) {
                (None, Some(b)) => format!("(-∞, {b}n]"),
                (Some(a), None) => format!("[{a}n, +∞)"),
                (Some(a), Some(b)) if a == b => format!("{a}n"),
                (Some(a), Some(b)) => format!("[{a}n, {b}n]"),
                (None, None) => "(-∞, +∞)".to_string(),
            })
            .collect();
        format!("bigint ({})", parts.join(" ∪ "))
    }
}
