use crate::domain::{Bound, NanState, NumDomain, StrDomain};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReduceThrow {
    Always(Box<str>),
    Never,
    FnOnly,
    May(Box<str>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArrayFact {
    pub dense: bool,
    pub len: NumDomain,
}

impl ArrayFact {
    pub fn literal(len: usize) -> Self {
        Self {
            dense: true,
            len: NumDomain::singleton(len as f64),
        }
    }

    pub fn sparse(len: NumDomain) -> Self {
        Self {
            dense: false,
            len: len.intersect(&NumDomain::non_negative_int()),
        }
    }

    pub fn unknown() -> Self {
        Self {
            dense: true,
            len: NumDomain::non_negative_int(),
        }
    }

    pub fn unknown_maybe_sparse() -> Self {
        Self {
            dense: false,
            len: NumDomain::non_negative_int(),
        }
    }

    pub fn min_len(&self) -> Option<f64> {
        let min_b = self.len.min_bound()?;
        match min_b.val {
            crate::domain::BoundVal::Finite(bits) => {
                let v = f64::from_bits(bits);
                Some(if min_b.inclusive { v } else { v + 1.0 })
            }
            _ => None,
        }
    }

    pub fn max_len(&self) -> Option<f64> {
        let max_b = self.len.max_bound()?;
        match max_b.val {
            crate::domain::BoundVal::Finite(bits) => {
                let v = f64::from_bits(bits);
                Some(if max_b.inclusive { v } else { v - 1.0 })
            }
            _ => None,
        }
    }

    pub fn is_index_in_bounds(&self, idx: &NumDomain) -> bool {
        if !self.dense || !idx.is_int || idx.nan != NanState::Absent {
            return false;
        }
        let Some(idx_lo) = idx.min_bound() else {
            return false;
        };
        let Some(idx_hi) = idx.max_bound() else {
            return false;
        };
        let lo = match idx_lo.val {
            crate::domain::BoundVal::Finite(bits) => {
                let v = f64::from_bits(bits);
                if idx_lo.inclusive { v } else { v + 1.0 }
            }
            _ => return false,
        };
        let hi = match idx_hi.val {
            crate::domain::BoundVal::Finite(bits) => {
                let v = f64::from_bits(bits);
                if idx_hi.inclusive { v } else { v - 1.0 }
            }
            _ => return false,
        };
        if lo < 0.0 {
            return false;
        }
        match self.min_len() {
            Some(len_lo) => hi < len_lo,
            None => false,
        }
    }

    pub fn push(&mut self, count: usize) {
        self.len = self
            .len
            .add(&NumDomain::singleton(count as f64))
            .intersect(&NumDomain::non_negative_int());
    }

    pub fn pop_or_shift(&mut self) -> bool {
        let guaranteed_non_empty = self.dense && self.min_len().is_some_and(|l| l >= 1.0);
        let next = self
            .len
            .sub(&NumDomain::singleton(1.0))
            .intersect(&NumDomain::non_negative_int());
        self.len = if next.is_bottom() {
            NumDomain::singleton(0.0)
        } else {
            next
        };
        guaranteed_non_empty
    }

    pub fn mapped(&self) -> Self {
        Self {
            dense: self.dense,
            len: self.len.clone(),
        }
    }

    pub fn filtered(&self) -> Self {
        let hi = self
            .len
            .max_bound()
            .unwrap_or_else(|| Bound::pos_inf(false));
        let len = NumDomain::range(Bound::finite(0.0, true), hi, true, NanState::Absent);
        Self { dense: true, len }
    }

    pub fn reduce_no_init_throw(&self) -> ReduceThrow {
        let min_l = self.min_len();
        let max_l = self.max_len();
        if max_l == Some(0.0) {
            return ReduceThrow::Always("TypeError".into());
        }
        if min_l == Some(1.0) && max_l == Some(1.0) && self.dense {
            return ReduceThrow::Never;
        }
        if min_l.is_some_and(|l| l >= 2.0) && self.dense {
            return ReduceThrow::FnOnly;
        }
        ReduceThrow::May("TypeError".into())
    }

    pub fn from_split(s: &StrDomain, delim: &str) -> Self {
        if delim.is_empty() {
            return Self {
                dense: true,
                len: NumDomain::non_negative_int(),
            };
        }
        if s.contains.iter().any(|c| c.as_ref() == delim) {
            return Self {
                dense: true,
                len: NumDomain::range(
                    Bound::finite(2.0, true),
                    Bound::pos_inf(false),
                    true,
                    NanState::Absent,
                ),
            };
        }
        if s.excludes_sub.iter().any(|e| e.as_ref() == delim) {
            return Self {
                dense: true,
                len: NumDomain::singleton(1.0),
            };
        }
        Self {
            dense: true,
            len: NumDomain::range(
                Bound::finite(1.0, true),
                Bound::pos_inf(false),
                true,
                NanState::Absent,
            ),
        }
    }

    pub fn invalidate_len(&mut self) {
        self.len = NumDomain::non_negative_int();
    }

    pub fn join(&self, other: &Self) -> Self {
        Self {
            dense: self.dense && other.dense,
            len: self.len.union(&other.len),
        }
    }

    pub fn widen(&self, other: &Self, thresholds: &[f64]) -> Self {
        Self {
            dense: self.dense && other.dense,
            len: self.len.widen_with_thresholds(&other.len, thresholds),
        }
    }
}
