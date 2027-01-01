use std::sync::Arc;

use crate::domain::{BigIntDomain, CmpMask, NumDomain, StrDomain};
use crate::ty::ExportedTy;

pub type HeapDelta = Vec<(Box<str>, ExportedTy)>;

pub(crate) const MAX_SYM_NODES: usize = 64;
pub(crate) const MAX_BDD_NODES: usize = 128;
pub(crate) const MAX_INSTANTIATION_DEPTH: u8 = 6;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SymId(pub u16);

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct GuardId(pub u16);

impl GuardId {
    pub const FALSE: Self = Self(0);
    pub const TRUE: Self = Self(1);
    pub const UNKNOWN: Self = Self(2);
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum SymUnaryOp {
    Typeof,
    Not,
    Neg,
    Plus,
    BitNot,
    Await,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum SymBinOp {
    JsAdd,
    Sub,
    Mul,
    Div,
    Mod,
    Pow,
    BitOr,
    BitAnd,
    BitXor,
    Shl,
    Shr,
    Ushr,
    StrictEq,
    StrictNeq,
    Eq,
    Neq,
    Lt,
    Lte,
    Gt,
    Gte,
    Instanceof,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SymNode {
    Const(ExportedTy),
    Param(u16),
    This,
    Prop {
        base: SymId,
        key: Box<str>,
    },
    Unary {
        op: SymUnaryOp,
        arg: SymId,
    },
    Binary {
        op: SymBinOp,
        lhs: SymId,
        rhs: SymId,
    },
    CallMethod {
        receiver: SymId,
        method: Box<str>,
        args: Vec<SymId>,
    },
    CallCallee {
        summary_ref: Option<Arc<ExportedFnSummary>>,
        callee_param: Option<u16>,
        args: Vec<SymId>,
    },
    Object(Vec<(Box<str>, SymId)>),
    Tuple(Vec<SymId>),
    Phi(Vec<(GuardId, SymId)>),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum GuardAtom {
    TypeOf {
        sym: SymId,
        tag: Box<str>,
    },
    InNumDomain {
        sym: SymId,
        domain: NumDomain,
    },
    InStrDomain {
        sym: SymId,
        domain: StrDomain,
    },
    InStringSet {
        sym: SymId,
        allowed: Vec<Box<str>>,
    },
    InBigIntDomain {
        sym: SymId,
        domain: BigIntDomain,
    },
    InstanceOf {
        sym: SymId,
        nominal_name: Box<str>,
    },
    RelCmp {
        mask: CmpMask,
        lhs: SymId,
        rhs: SymId,
    },
    Truthy(SymId),
    Nullish(SymId),
}

impl GuardAtom {
    pub fn kind_rank(&self) -> u8 {
        match self {
            Self::TypeOf { .. } => 0,
            Self::Nullish(_) => 1,
            Self::InstanceOf { .. } => 2,
            Self::InNumDomain { .. } => 3,
            Self::InStrDomain { .. } => 4,
            Self::InStringSet { .. } => 4,
            Self::InBigIntDomain { .. } => 5,
            Self::RelCmp { .. } => 6,
            Self::Truthy(_) => 7,
        }
    }

    pub fn primary_sym(&self) -> SymId {
        match self {
            Self::TypeOf { sym, .. }
            | Self::InNumDomain { sym, .. }
            | Self::InStrDomain { sym, .. }
            | Self::InStringSet { sym, .. }
            | Self::InBigIntDomain { sym, .. }
            | Self::InstanceOf { sym, .. }
            | Self::Truthy(sym)
            | Self::Nullish(sym) => *sym,
            Self::RelCmp { lhs, .. } => *lhs,
        }
    }

    pub fn for_each_sym(&self, f: &mut impl FnMut(SymId)) {
        match self {
            Self::TypeOf { sym, .. }
            | Self::InNumDomain { sym, .. }
            | Self::InStrDomain { sym, .. }
            | Self::InStringSet { sym, .. }
            | Self::InBigIntDomain { sym, .. }
            | Self::InstanceOf { sym, .. }
            | Self::Truthy(sym)
            | Self::Nullish(sym) => f(*sym),
            Self::RelCmp { lhs, rhs, .. } => {
                f(*lhs);
                f(*rhs);
            }
        }
    }

    pub fn remap_syms(&self, mut f: impl FnMut(SymId) -> SymId) -> Self {
        match self {
            Self::TypeOf { sym, tag } => Self::TypeOf {
                sym: f(*sym),
                tag: tag.clone(),
            },
            Self::InNumDomain { sym, domain } => Self::InNumDomain {
                sym: f(*sym),
                domain: domain.clone(),
            },
            Self::InStrDomain { sym, domain } => Self::InStrDomain {
                sym: f(*sym),
                domain: domain.clone(),
            },
            Self::InStringSet { sym, allowed } => Self::InStringSet {
                sym: f(*sym),
                allowed: allowed.clone(),
            },
            Self::InBigIntDomain { sym, domain } => Self::InBigIntDomain {
                sym: f(*sym),
                domain: domain.clone(),
            },
            Self::InstanceOf { sym, nominal_name } => Self::InstanceOf {
                sym: f(*sym),
                nominal_name: nominal_name.clone(),
            },
            Self::RelCmp { mask, lhs, rhs } => Self::RelCmp {
                mask: *mask,
                lhs: f(*lhs),
                rhs: f(*rhs),
            },
            Self::Truthy(sym) => Self::Truthy(f(*sym)),
            Self::Nullish(sym) => Self::Nullish(f(*sym)),
        }
    }

    pub fn detail_key(&self) -> String {
        match self {
            Self::TypeOf { tag, .. } => format!("t:{tag}"),
            Self::InNumDomain { domain, .. } => format!("n:{}", domain.display(false)),
            Self::InStrDomain { domain, .. } => format!("s:{}", domain.display()),
            Self::InStringSet { allowed, .. } => format!("ss:{}", allowed.join(",")),
            Self::InBigIntDomain { domain, .. } => format!("b:{}", domain.display()),
            Self::InstanceOf { nominal_name, .. } => format!("i:{nominal_name}"),
            Self::RelCmp { mask, rhs, .. } => format!("r:{}:{}", mask.0, rhs.0),
            Self::Truthy(_) => "y".to_string(),
            Self::Nullish(_) => "u".to_string(),
        }
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum ThrowKind {
    GuardCheck,
    DomainFailure,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ErrShape {
    Nominal(Box<str>),
    Arbitrary(ExportedTy),
}

impl ErrShape {
    pub fn display_name(&self) -> &str {
        match self {
            Self::Nominal(name) => name.as_ref(),
            Self::Arbitrary(_) => "Error",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct GuardedThrow {
    pub guard: GuardId,
    pub err_shape: ErrShape,
    pub kind: ThrowKind,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum ParamMutation {
    ReadOnly,
    PropWrite,
    LengthGrowOnly,
    ElemWrite,
    MayMutate,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum EscapeKind {
    NoEscape,
    ReturnAlias,
    HeapEscapes,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum CallbackTemporal {
    NotCalled,
    SyncOnce,
    SyncMany,
    DeferredEscaped,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct ParamContract {
    pub mutation: ParamMutation,
    pub calls_methods: bool,
    pub escape: EscapeKind,
    pub callback: CallbackTemporal,
}

impl Default for ParamContract {
    fn default() -> Self {
        Self {
            mutation: ParamMutation::ReadOnly,
            calls_methods: false,
            escape: EscapeKind::NoEscape,
            callback: CallbackTemporal::NotCalled,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BddNode {
    pub atom_idx: u16,
    pub low: GuardId,
    pub high: GuardId,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BddArena {
    pub atoms: Vec<GuardAtom>,
    pub nodes: Vec<BddNode>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ParamElemWrite {
    Elem {
        param: u8,
        sym: Option<SymId>,
        fallback: ExportedTy,
    },
    SpreadElem {
        param: u8,
        sym: Option<SymId>,
        fallback: ExportedTy,
    },
    MapEntry {
        param: u8,
        key_sym: Option<SymId>,
        val_sym: Option<SymId>,
        key_fallback: ExportedTy,
        val_fallback: ExportedTy,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ExportedFnSummary {
    pub nodes: Vec<SymNode>,
    pub bdd: BddArena,
    pub returns: Vec<(GuardId, SymId, HeapDelta)>,
    pub effects: Vec<(GuardId, SymId)>,
    pub can_return: GuardId,
    pub throws: Vec<GuardedThrow>,
    pub post_guard: GuardId,
    pub pred_corr: Option<(GuardId, GuardId)>,
    pub params: Vec<ParamContract>,
    pub inferred_params: Vec<Option<ExportedTy>>,
    pub param_field_deltas: Vec<(u8, Box<str>, ExportedTy)>,
    pub param_elem_writes: Vec<ParamElemWrite>,
    pub this_field_deltas: Vec<(Box<str>, ExportedTy)>,
    pub is_async: bool,
    pub has_opaque_return: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ThrowState {
    Never,
    May(Vec<ErrShape>),
    Always(Vec<ErrShape>),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CallThrowInfo {
    Never,
    May(Vec<Box<str>>),
    Always(Vec<Box<str>>),
}

impl CallThrowInfo {
    pub fn from_state(state: &ThrowState) -> Self {
        match state {
            ThrowState::Never => Self::Never,
            ThrowState::May(errs) => Self::May(dedup_err_names(errs)),
            ThrowState::Always(errs) => Self::Always(dedup_err_names(errs)),
        }
    }
}

fn dedup_err_names(errs: &[ErrShape]) -> Vec<Box<str>> {
    let mut names: Vec<Box<str>> = errs.iter().map(|e| e.display_name().into()).collect();
    names.sort();
    names.dedup();
    names
}
