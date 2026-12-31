use lyze_hir::{HirSourceMap, HirUnit};
use lyze_types::{
    BigIntDomain, Bound, BoundVal, CallThrowInfo, NanState, NumDomain, StrDomain, Ty, TypeId,
    TypeStore, UnitInferenceResult, ZeroSign,
};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct WitnessManifest {
    pub unit_id: u32,
    pub types: Vec<TypeDescriptor>,
    pub expr_types: Vec<u32>,
    pub binding_types: Vec<u32>,
    pub call_throws_never: Vec<u32>,
    pub unreachable_count: usize,
    pub wrapped_expr_count: usize,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind")]
pub enum TypeDescriptor {
    Never,
    Unknown,
    Any,
    Dynamic,
    Error,
    Number,
    String,
    Boolean,
    BigInt,
    Symbol,
    Null,
    Undefined,
    Void,
    NumberLit {
        bits_hex: String,
        is_neg_zero: bool,
        is_nan: bool,
    },
    StringLit {
        value: String,
    },
    BoolLit {
        value: bool,
    },
    RefinedNumber {
        intervals: Vec<NumIntervalDesc>,
        is_int: bool,
        nan_allowed: bool,
        pos_zero: bool,
        neg_zero: bool,
    },
    RefinedBigInt {
        intervals: Vec<BigIntIntervalDesc>,
    },
    RefinedString {
        len: Option<RefinedNumLenDesc>,
        prefix: String,
        suffix: String,
        contains: Vec<String>,
        excludes_lit: Vec<String>,
        excludes_sub: Vec<String>,
    },
    Union {
        members: Vec<u32>,
    },
    Array {
        elem: u32,
    },
    Tuple {
        elems: Vec<u32>,
    },
    Promise {
        inner: u32,
    },
    Map {
        key: u32,
        value: u32,
    },
    Set {
        elem: u32,
    },
    Callable,
    Object {
        null_proto: bool,
        frozen: bool,
        nominal_name: Option<String>,
        props: Vec<PropDesc>,
    },
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct NumIntervalDesc {
    pub lo: BoundDesc,
    pub lo_inc: bool,
    pub hi: BoundDesc,
    pub hi_inc: bool,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", content = "val")]
pub enum BoundDesc {
    NegInf,
    PosInf,
    FiniteHex(String),
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct RefinedNumLenDesc {
    pub intervals: Vec<NumIntervalDesc>,
    pub is_int: bool,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct BigIntIntervalDesc {
    pub lo: Option<String>,
    pub hi: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct PropDesc {
    pub name: String,
    pub ty: u32,
    pub optional: bool,
}

pub fn build_manifest(
    unit_id: u32,
    hir: &HirUnit,
    sm: &HirSourceMap,
    res: &UnitInferenceResult,
    wrapped_expr_count: usize,
) -> WitnessManifest {
    let store = &res.store;
    let mut types = Vec::with_capacity(store.len());
    for id in 0..store.len() {
        let ty = store.get(TypeId(id as u32));
        types.push(serialize_ty(store, ty));
    }

    let expr_types = res.expr_types.iter().map(|id| id.0).collect();
    let binding_types = res.binding_types.iter().map(|id| id.0).collect();

    let mut call_throws_never: Vec<u32> = res
        .call_throws
        .iter()
        .filter_map(|(expr_id, info)| {
            if matches!(info, CallThrowInfo::Never) {
                Some(expr_id.0)
            } else {
                None
            }
        })
        .collect();
    call_throws_never.sort_unstable();

    WitnessManifest {
        unit_id,
        types,
        expr_types,
        binding_types,
        call_throws_never,
        unreachable_count: sm
            .unreachable_spans
            .len()
            .max(hir.unreachable_count as usize),
        wrapped_expr_count,
    }
}

fn serialize_ty(store: &TypeStore, ty: &Ty) -> TypeDescriptor {
    match ty {
        Ty::Never => TypeDescriptor::Never,
        Ty::Unknown => TypeDescriptor::Unknown,
        Ty::Any => TypeDescriptor::Any,
        Ty::Dynamic(_) => TypeDescriptor::Dynamic,
        Ty::Error => TypeDescriptor::Error,
        Ty::Number => TypeDescriptor::Number,
        Ty::String => TypeDescriptor::String,
        Ty::Boolean => TypeDescriptor::Boolean,
        Ty::BigInt => TypeDescriptor::BigInt,
        Ty::Symbol | Ty::RefinedSymbol(_) => TypeDescriptor::Symbol,
        Ty::Null => TypeDescriptor::Null,
        Ty::Undefined => TypeDescriptor::Undefined,
        Ty::Void => TypeDescriptor::Void,
        Ty::NumberLiteral(bits) => {
            let f = f64::from_bits(*bits);
            TypeDescriptor::NumberLit {
                bits_hex: format!("{bits:016x}"),
                is_neg_zero: *bits == 0x8000_0000_0000_0000,
                is_nan: f.is_nan(),
            }
        }
        Ty::StringLiteral(s) => TypeDescriptor::StringLit {
            value: s.to_string(),
        },
        Ty::BoolLiteral(b) => TypeDescriptor::BoolLit { value: *b },
        Ty::RefinedNumber(dom) => serialize_num_domain(dom),
        Ty::RefinedBigInt(dom) => serialize_bigint_domain(dom),
        Ty::RefinedString(dom) => serialize_str_domain(dom),
        Ty::Union(members) => TypeDescriptor::Union {
            members: members.iter().map(|id| id.0).collect(),
        },
        Ty::Array(elem) => TypeDescriptor::Array { elem: elem.0 },
        Ty::Tuple(elems) => TypeDescriptor::Tuple {
            elems: elems.iter().map(|id| id.0).collect(),
        },
        Ty::Promise(inner) => TypeDescriptor::Promise { inner: inner.0 },
        Ty::Map(k, v) => TypeDescriptor::Map {
            key: k.0,
            value: v.0,
        },
        Ty::Set(elem) => TypeDescriptor::Set { elem: elem.0 },
        Ty::Callable(_) => TypeDescriptor::Callable,
        Ty::TypeParam(_) => TypeDescriptor::Unknown,
        Ty::Object(obj) => TypeDescriptor::Object {
            null_proto: obj.null_proto,
            frozen: obj.frozen,
            nominal_name: obj.nominal.map(|id| store.nominal_name(id).to_string()),
            props: obj
                .properties
                .iter()
                .map(|p| PropDesc {
                    name: p.name.to_string(),
                    ty: p.ty.0,
                    optional: p.optional,
                })
                .collect(),
        },
    }
}

fn serialize_bound(b: Bound) -> (BoundDesc, bool) {
    let desc = match b.val {
        BoundVal::NegInf => BoundDesc::NegInf,
        BoundVal::PosInf => BoundDesc::PosInf,
        BoundVal::Finite(bits) => BoundDesc::FiniteHex(format!("{bits:016x}")),
    };
    (desc, b.inclusive)
}

fn serialize_num_domain(dom: &NumDomain) -> TypeDescriptor {
    let intervals = dom
        .intervals
        .iter()
        .map(|iv| {
            let (lo, lo_inc) = serialize_bound(iv.lo);
            let (hi, hi_inc) = serialize_bound(iv.hi);
            NumIntervalDesc {
                lo,
                lo_inc,
                hi,
                hi_inc,
            }
        })
        .collect();
    let (pos_zero, neg_zero) = match dom.zero_sign {
        ZeroSign::Pos => (true, false),
        ZeroSign::Neg => (false, true),
        ZeroSign::Both => (true, true),
    };
    TypeDescriptor::RefinedNumber {
        intervals,
        is_int: dom.is_int,
        nan_allowed: dom.nan != NanState::Absent,
        pos_zero,
        neg_zero,
    }
}

fn serialize_bigint_domain(dom: &BigIntDomain) -> TypeDescriptor {
    let intervals = dom
        .intervals
        .iter()
        .map(|iv| BigIntIntervalDesc {
            lo: iv.lo.map(|v| v.to_string()),
            hi: iv.hi.map(|v| v.to_string()),
        })
        .collect();
    TypeDescriptor::RefinedBigInt { intervals }
}

fn serialize_str_domain(dom: &StrDomain) -> TypeDescriptor {
    let len = if dom.len.is_top() {
        None
    } else {
        let intervals = dom
            .len
            .intervals
            .iter()
            .map(|iv| {
                let (lo, lo_inc) = serialize_bound(iv.lo);
                let (hi, hi_inc) = serialize_bound(iv.hi);
                NumIntervalDesc {
                    lo,
                    lo_inc,
                    hi,
                    hi_inc,
                }
            })
            .collect();
        Some(RefinedNumLenDesc {
            intervals,
            is_int: dom.len.is_int,
        })
    };
    TypeDescriptor::RefinedString {
        len,
        prefix: dom.prefix.to_string(),
        suffix: dom.suffix.to_string(),
        contains: dom.contains.iter().map(|s| s.to_string()).collect(),
        excludes_lit: dom.excludes_lit.iter().map(|s| s.to_string()).collect(),
        excludes_sub: dom.excludes_sub.iter().map(|s| s.to_string()).collect(),
    }
}
