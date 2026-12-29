use super::{Bound, BoundVal, CmpMask, Interval, NanState, NumDomain, ZeroSign, format_num};

impl NumDomain {
    pub fn narrow_cmp(&self, mask: CmpMask, c: f64) -> Self {
        let keep_nan = if mask.has(CmpMask::UNORD) {
            self.nan
        } else {
            NanState::Absent
        };
        if c.is_nan() {
            return if mask.has(CmpMask::UNORD) {
                self.clone()
            } else {
                Self::bottom()
            };
        }

        let lt = mask.has(CmpMask::LT);
        let eq = mask.has(CmpMask::EQ);
        let gt = mask.has(CmpMask::GT);

        let mut out = match (lt, eq, gt) {
            (true, true, true) => self.clone(),
            (false, false, false) => Self {
                intervals: Vec::new(),
                is_int: false,
                nan: keep_nan,
                zero_sign: ZeroSign::Both,
            },
            (true, false, false) => {
                let bound = Interval {
                    lo: Bound::neg_inf(true),
                    hi: Bound::finite(c, false),
                };
                self.intersect_interval_keep_nan(bound, keep_nan)
            }
            (true, true, false) => {
                let bound = Interval {
                    lo: Bound::neg_inf(true),
                    hi: Bound::finite(c, true),
                };
                self.intersect_interval_keep_nan(bound, keep_nan)
            }
            (false, false, true) => {
                let bound = Interval {
                    lo: Bound::finite(c, false),
                    hi: Bound::pos_inf(true),
                };
                self.intersect_interval_keep_nan(bound, keep_nan)
            }
            (false, true, true) => {
                let bound = Interval {
                    lo: Bound::finite(c, true),
                    hi: Bound::pos_inf(true),
                };
                self.intersect_interval_keep_nan(bound, keep_nan)
            }
            (false, true, false) => {
                let bound = Interval::singleton(c);
                self.intersect_interval_keep_nan(bound, keep_nan)
            }
            (true, false, true) => {
                let mut d = self.exclude_singleton(c);
                d.nan = keep_nan;
                d
            }
        };
        out.nan = keep_nan;
        out.normalize();
        out
    }

    fn intersect_interval_keep_nan(&self, bound: Interval, nan: NanState) -> Self {
        let intervals: Vec<Interval> = self
            .intervals
            .iter()
            .filter_map(|&iv| iv.intersect(bound))
            .collect();
        let mut d = Self {
            intervals,
            is_int: self.is_int,
            nan,
            zero_sign: self.zero_sign,
        };
        d.normalize();
        d
    }

    pub fn narrow_is_finite(&self, truthy: bool) -> Self {
        if truthy {
            self.intersect_interval_keep_nan(Interval::all_finite(), NanState::Absent)
        } else {
            self.clone()
        }
    }

    pub fn narrow_is_integer(&self, truthy: bool) -> Self {
        if truthy {
            let mut d = self.intersect_interval_keep_nan(Interval::all_finite(), NanState::Absent);
            d.is_int = true;
            d.normalize();
            d
        } else {
            self.clone()
        }
    }

    pub fn narrow_is_safe_integer(&self, truthy: bool) -> Self {
        if truthy {
            let safe = Interval {
                lo: Bound::finite(-9_007_199_254_740_991.0, true),
                hi: Bound::finite(9_007_199_254_740_991.0, true),
            };
            let mut d = self.intersect_interval_keep_nan(safe, NanState::Absent);
            d.is_int = true;
            d.normalize();
            d
        } else {
            self.clone()
        }
    }

    pub fn narrow_is_nan(&self, truthy: bool) -> Self {
        if truthy {
            if self.nan == NanState::Absent {
                Self::bottom()
            } else {
                Self::nan_only()
            }
        } else {
            let mut d = self.clone();
            d.nan = NanState::Absent;
            d.normalize();
            d
        }
    }

    pub fn keep_truthy(&self) -> Self {
        let mut d = self.exclude_singleton(0.0);
        d.nan = NanState::Absent;
        d.normalize();
        d
    }

    pub fn keep_falsy(&self) -> Self {
        let mut d = self.intersect(&Self {
            intervals: vec![Interval::singleton(0.0)],
            is_int: true,
            nan: self.nan,
            zero_sign: ZeroSign::Both,
        });
        if self.contains_finite(0.0) && self.nan != NanState::Absent {
            d.is_int = false;
        }
        d.normalize();
        d
    }

    pub fn display(&self, strict: bool) -> String {
        if self.is_bottom() {
            return "never".to_string();
        }
        let show_nan = self.nan == NanState::Explicit || (strict && self.nan == NanState::Latent);
        if self.intervals.is_empty() {
            return "NaN".to_string();
        }
        if self.intervals.len() == 1
            && matches!(self.intervals[0].lo.val, BoundVal::PosInf)
            && matches!(self.intervals[0].hi.val, BoundVal::PosInf)
            && !show_nan
        {
            return "+∞".to_string();
        }
        if self.intervals.len() == 1
            && matches!(self.intervals[0].lo.val, BoundVal::NegInf)
            && matches!(self.intervals[0].hi.val, BoundVal::NegInf)
            && !show_nan
        {
            return "-∞".to_string();
        }
        if let Some(bits) = self.singleton_f64() {
            return format_num(f64::from_bits(bits));
        }

        let mut clauses: Vec<String> = Vec::new();
        let is_unbounded_all = self.intervals.len() == 1
            && matches!(self.intervals[0].lo.val, BoundVal::NegInf)
            && matches!(self.intervals[0].hi.val, BoundVal::PosInf);

        if is_unbounded_all {
            if self.is_int {
                clauses.push("int".to_string());
            } else if show_nan {
                return "number ([-∞, +∞] | NaN)".to_string();
            } else {
                return "number".to_string();
            }
        } else if self.intervals.len() == 2
            && matches!(self.intervals[0].lo.val, BoundVal::NegInf)
            && matches!(self.intervals[1].hi.val, BoundVal::PosInf)
            && self
                .is_hole_at(&self.intervals[0], &self.intervals[1])
                .is_some()
        {
            let hole = self
                .is_hole_at(&self.intervals[0], &self.intervals[1])
                .unwrap();
            clauses.push(format!("!= {}", format_num(hole)));
            if self.is_int {
                clauses.push("int".to_string());
            }
        } else if self.intervals.len() == 2
            && let Some(hole) = self.is_hole_at(&self.intervals[0], &self.intervals[1])
        {
            let outer = Interval {
                lo: self.intervals[0].lo,
                hi: self.intervals[1].hi,
            };
            clauses.push(outer.format_short());
            clauses.push(format!("!= {}", format_num(hole)));
        } else if self.intervals.len() == 1 {
            let iv = self.intervals[0];
            let s = if matches!(iv.lo.val, BoundVal::NegInf) && iv.hi.val.is_finite() {
                let op = if iv.hi.inclusive { "<=" } else { "<" };
                format!("{op} {}", iv.hi.format_val())
            } else if iv.lo.val.is_finite() && matches!(iv.hi.val, BoundVal::PosInf) {
                let op = if iv.lo.inclusive { ">=" } else { ">" };
                format!("{op} {}", iv.lo.format_val())
            } else {
                iv.format_short()
            };
            clauses.push(s);
            if self.is_int {
                clauses.push("int".to_string());
            }
        } else {
            let union_str: Vec<String> =
                self.intervals.iter().map(|iv| iv.format_short()).collect();
            clauses.push(union_str.join(" ∪ "));
            if self.is_int {
                clauses.push("int".to_string());
            }
        }

        let body = clauses.join(", ");
        if show_nan {
            format!("number ({body} | NaN)")
        } else {
            format!("number ({body})")
        }
    }

    fn is_hole_at(&self, left: &Interval, right: &Interval) -> Option<f64> {
        if let (BoundVal::Finite(a), BoundVal::Finite(b)) = (left.hi.val, right.lo.val) {
            let fa = f64::from_bits(a);
            let fb = f64::from_bits(b);
            if !left.hi.inclusive && !right.lo.inclusive && a == b {
                return Some(fa);
            }
            if self.is_int && left.hi.inclusive && right.lo.inclusive && fb - fa == 2.0 {
                return Some(fa + 1.0);
            }
        }
        None
    }
}
