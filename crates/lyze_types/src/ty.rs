use std::collections::{BTreeMap, HashMap};

use crate::domain::{BigIntDomain, NanState, NumDomain, StrDomain, SymbolDomain};
use crate::summary::ExportedFnSummary;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TypeId(pub u32);

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct NominalId(pub u32);

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum DynamicReason {
    UnannotatedParam,
    UnsupportedDts,
    ExternalUrl,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ParamTy {
    pub name: Box<str>,
    pub ty: TypeId,
    pub optional: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FnSig {
    pub params: Vec<ParamTy>,
    pub rest_param: Option<TypeId>,
    pub ret: TypeId,
    pub throws: Vec<TypeId>,
    pub rejects: Vec<TypeId>,
    pub summary: Option<Box<ExportedFnSummary>>,
}

impl FnSig {
    pub fn simple(params: Vec<ParamTy>, rest_param: Option<TypeId>, ret: TypeId) -> Self {
        Self {
            params,
            rest_param,
            ret,
            throws: Vec::new(),
            rejects: Vec::new(),
            summary: None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PropTy {
    pub name: Box<str>,
    pub ty: TypeId,
    pub optional: bool,
    pub readonly: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ObjectTy {
    pub properties: Vec<PropTy>,
    pub index_signature: Option<TypeId>,
    pub nominal: Option<NominalId>,
    pub ctor_sig: Option<Box<FnSig>>,
    pub init_fields: Vec<(Box<str>, TypeId)>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    Number,
    String,
    Boolean,
    BigInt,
    Symbol,
    Null,
    Undefined,
    Void,
    Never,
    Unknown,
    Any,
    Error,
    Dynamic(DynamicReason),
    NumberLiteral(u64),
    StringLiteral(Box<str>),
    BoolLiteral(bool),
    RefinedNumber(NumDomain),
    RefinedString(StrDomain),
    RefinedBigInt(BigIntDomain),
    RefinedSymbol(SymbolDomain),
    Union(Vec<TypeId>),
    Object(ObjectTy),
    Function(FnSig),
    Overloaded(Vec<FnSig>),
    Array(TypeId),
    Tuple(Vec<TypeId>),
    Promise(TypeId),
    Map(TypeId, TypeId),
    Set(TypeId),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ExportedParamTy {
    pub name: Box<str>,
    pub ty: ExportedTy,
    pub optional: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ExportedFnSig {
    pub params: Vec<ExportedParamTy>,
    pub rest_param: Option<Box<ExportedTy>>,
    pub ret: Box<ExportedTy>,
    pub throws: Vec<ExportedTy>,
    pub rejects: Vec<ExportedTy>,
    pub summary: Option<Box<ExportedFnSummary>>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ExportedPropTy {
    pub name: Box<str>,
    pub ty: ExportedTy,
    pub optional: bool,
    pub readonly: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ExportedObjectTy {
    pub properties: Vec<ExportedPropTy>,
    pub index_signature: Option<Box<ExportedTy>>,
    pub nominal_name: Option<Box<str>>,
    pub ctor_sig: Option<Box<ExportedFnSig>>,
    pub init_fields: Vec<(Box<str>, ExportedTy)>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ExportedTy {
    Number,
    String,
    Boolean,
    BigInt,
    Symbol,
    Null,
    Undefined,
    Void,
    Never,
    Unknown,
    Any,
    Error,
    Dynamic(DynamicReason),
    NumberLiteral(u64),
    StringLiteral(Box<str>),
    BoolLiteral(bool),
    RefinedNumber(NumDomain),
    RefinedString(StrDomain),
    RefinedBigInt(BigIntDomain),
    RefinedSymbol(SymbolDomain),
    Union(Vec<ExportedTy>),
    Object(ExportedObjectTy),
    Function(ExportedFnSig),
    Overloaded(Vec<ExportedFnSig>),
    Array(Box<ExportedTy>),
    Tuple(Vec<ExportedTy>),
    Promise(Box<ExportedTy>),
    Map(Box<ExportedTy>, Box<ExportedTy>),
    Set(Box<ExportedTy>),
}

const EXPORT_MAX_DEPTH: usize = 12;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeStore {
    types: Vec<Ty>,
    intern_map: HashMap<Ty, TypeId>,
    nominal_names: Vec<Box<str>>,
    nominal_parents: Vec<Option<NominalId>>,
    nominal_by_name: HashMap<Box<str>, NominalId>,
    nominal_instance_tys: Vec<Option<TypeId>>,
}

impl Default for TypeStore {
    fn default() -> Self {
        Self::new()
    }
}

impl TypeStore {
    pub const NUMBER: TypeId = TypeId(0);
    pub const STRING: TypeId = TypeId(1);
    pub const BOOLEAN: TypeId = TypeId(2);
    pub const BIGINT: TypeId = TypeId(3);
    pub const SYMBOL: TypeId = TypeId(4);
    pub const NULL: TypeId = TypeId(5);
    pub const UNDEFINED: TypeId = TypeId(6);
    pub const VOID: TypeId = TypeId(7);
    pub const NEVER: TypeId = TypeId(8);
    pub const UNKNOWN: TypeId = TypeId(9);
    pub const ANY: TypeId = TypeId(10);
    pub const ERROR: TypeId = TypeId(11);
    pub const DYNAMIC_PARAM: TypeId = TypeId(12);
    pub const DYNAMIC_DTS: TypeId = TypeId(13);
    pub const DYNAMIC_EXTERNAL_URL: TypeId = TypeId(14);

    pub fn new() -> Self {
        let mut store = Self {
            types: Vec::with_capacity(64),
            intern_map: HashMap::with_capacity(64),
            nominal_names: Vec::new(),
            nominal_parents: Vec::new(),
            nominal_by_name: HashMap::new(),
            nominal_instance_tys: Vec::new(),
        };
        let pre = [
            Ty::Number,
            Ty::String,
            Ty::Boolean,
            Ty::BigInt,
            Ty::Symbol,
            Ty::Null,
            Ty::Undefined,
            Ty::Void,
            Ty::Never,
            Ty::Unknown,
            Ty::Any,
            Ty::Error,
            Ty::Dynamic(DynamicReason::UnannotatedParam),
            Ty::Dynamic(DynamicReason::UnsupportedDts),
            Ty::Dynamic(DynamicReason::ExternalUrl),
        ];
        for (i, ty) in pre.into_iter().enumerate() {
            let id = store.intern(ty);
            debug_assert_eq!(id.0 as usize, i);
        }
        store
    }

    pub fn intern(&mut self, ty: Ty) -> TypeId {
        if let Some(&id) = self.intern_map.get(&ty) {
            return id;
        }
        let id = TypeId(self.types.len() as u32);
        self.intern_map.insert(ty.clone(), id);
        self.types.push(ty);
        id
    }

    #[inline]
    pub fn get(&self, id: TypeId) -> &Ty {
        &self.types[id.0 as usize]
    }

    pub fn new_nominal(
        &mut self,
        name: impl Into<Box<str>>,
        parent: Option<NominalId>,
    ) -> NominalId {
        let name: Box<str> = name.into();
        let id = NominalId(self.nominal_names.len() as u32);
        self.nominal_by_name.insert(name.clone(), id);
        self.nominal_names.push(name);
        self.nominal_parents.push(parent);
        self.nominal_instance_tys.push(None);
        id
    }

    pub fn nominal_by_name(&self, name: &str) -> Option<NominalId> {
        self.nominal_by_name.get(name).copied()
    }

    pub fn nominal_name(&self, id: NominalId) -> &str {
        &self.nominal_names[id.0 as usize]
    }

    pub fn nominal_parent(&self, id: NominalId) -> Option<NominalId> {
        self.nominal_parents[id.0 as usize]
    }

    pub fn set_nominal_instance_ty(&mut self, id: NominalId, ty: TypeId) {
        self.nominal_instance_tys[id.0 as usize] = Some(ty);
    }

    pub fn nominal_instance_ty(&self, id: NominalId) -> Option<TypeId> {
        self.nominal_instance_tys[id.0 as usize]
    }

    pub fn is_nominal_subtype(&self, sub: NominalId, sup: NominalId) -> bool {
        let mut cur = Some(sub);
        let mut steps = 0usize;
        while let Some(id) = cur {
            if id == sup {
                return true;
            }
            cur = self.nominal_parents[id.0 as usize];
            steps += 1;
            if steps > self.nominal_parents.len() {
                break;
            }
        }
        false
    }

    pub fn object(&mut self, properties: Vec<PropTy>) -> TypeId {
        self.object_full(properties, None, None)
    }

    pub fn object_full(
        &mut self,
        properties: Vec<PropTy>,
        index_signature: Option<TypeId>,
        nominal: Option<NominalId>,
    ) -> TypeId {
        self.object_with_ctor(properties, index_signature, nominal, None)
    }

    pub fn object_with_ctor(
        &mut self,
        properties: Vec<PropTy>,
        index_signature: Option<TypeId>,
        nominal: Option<NominalId>,
        ctor_sig: Option<Box<FnSig>>,
    ) -> TypeId {
        self.object_with_ctor_and_init(properties, index_signature, nominal, ctor_sig, Vec::new())
    }

    pub fn object_with_ctor_and_init(
        &mut self,
        mut properties: Vec<PropTy>,
        index_signature: Option<TypeId>,
        nominal: Option<NominalId>,
        ctor_sig: Option<Box<FnSig>>,
        init_fields: Vec<(Box<str>, TypeId)>,
    ) -> TypeId {
        properties.sort_by(|a, b| a.name.cmp(&b.name));
        properties.dedup_by(|a, b| a.name == b.name);
        self.intern(Ty::Object(ObjectTy {
            properties,
            index_signature,
            nominal,
            ctor_sig,
            init_fields,
        }))
    }

    pub fn set_object_init_fields(
        &mut self,
        obj_id: TypeId,
        init_fields: Vec<(Box<str>, TypeId)>,
    ) -> TypeId {
        if let Ty::Object(mut obj) = self.get(obj_id).clone() {
            obj.init_fields = init_fields;
            self.intern(Ty::Object(obj))
        } else {
            obj_id
        }
    }

    pub fn array(&mut self, elem: TypeId) -> TypeId {
        self.intern(Ty::Array(elem))
    }

    pub fn promise(&mut self, inner: TypeId) -> TypeId {
        self.intern(Ty::Promise(inner))
    }

    pub fn string_lit(&mut self, s: impl Into<Box<str>>) -> TypeId {
        self.intern(Ty::StringLiteral(s.into()))
    }

    pub fn number_lit(&mut self, bits: u64) -> TypeId {
        let f = f64::from_bits(bits);
        let norm = if f == 0.0 { 0.0f64.to_bits() } else { bits };
        self.intern(Ty::NumberLiteral(norm))
    }

    pub fn bool_lit(&mut self, b: bool) -> TypeId {
        self.intern(Ty::BoolLiteral(b))
    }

    pub fn refined_number(&mut self, mut d: NumDomain) -> TypeId {
        d.normalize();
        if d.is_bottom() {
            return Self::NEVER;
        }
        if let Some(bits) = d.singleton_f64() {
            return self.number_lit(bits);
        }
        if d.is_top() {
            return Self::NUMBER;
        }
        self.intern(Ty::RefinedNumber(d))
    }

    pub fn refined_string(&mut self, mut d: StrDomain) -> TypeId {
        d.normalize();
        if d.is_bottom() {
            return Self::NEVER;
        }
        if let Some(s) = d.singleton_str() {
            let owned: Box<str> = s.into();
            return self.string_lit(owned);
        }
        if d.is_top() {
            return Self::STRING;
        }
        self.intern(Ty::RefinedString(d))
    }

    pub fn refined_bigint(&mut self, mut d: BigIntDomain) -> TypeId {
        d.normalize();
        if d.is_bottom() {
            return Self::NEVER;
        }
        if d.is_top() {
            return Self::BIGINT;
        }
        self.intern(Ty::RefinedBigInt(d))
    }

    pub fn refined_symbol(&mut self, d: SymbolDomain) -> TypeId {
        if d.is_top() {
            return Self::SYMBOL;
        }
        self.intern(Ty::RefinedSymbol(d))
    }

    pub fn as_num_domain(&self, id: TypeId) -> Option<NumDomain> {
        match self.get(id) {
            Ty::Number => Some(NumDomain::top()),
            Ty::NumberLiteral(bits) => Some(NumDomain::singleton(f64::from_bits(*bits))),
            Ty::RefinedNumber(d) => Some(d.clone()),
            _ => None,
        }
    }

    pub fn as_str_domain(&self, id: TypeId) -> Option<StrDomain> {
        match self.get(id) {
            Ty::String => Some(StrDomain::top()),
            Ty::StringLiteral(s) => Some(StrDomain::from_literal(s)),
            Ty::RefinedString(d) => Some(d.clone()),
            _ => None,
        }
    }

    pub fn as_bigint_domain(&self, id: TypeId) -> Option<BigIntDomain> {
        match self.get(id) {
            Ty::BigInt => Some(BigIntDomain::top()),
            Ty::RefinedBigInt(d) => Some(d.clone()),
            _ => None,
        }
    }

    pub fn union(&mut self, items: impl IntoIterator<Item = TypeId>) -> TypeId {
        let mut flat = Vec::new();
        for item in items {
            self.push_union_member(item, &mut flat);
        }

        if flat.is_empty() {
            return Self::NEVER;
        }
        if flat.contains(&Self::ANY) {
            return Self::ANY;
        }
        if flat.contains(&Self::UNKNOWN) {
            return Self::UNKNOWN;
        }
        if flat.contains(&Self::ERROR) {
            return Self::ERROR;
        }

        let has_number = flat.contains(&Self::NUMBER);
        let has_string = flat.contains(&Self::STRING);
        let has_bigint = flat.contains(&Self::BIGINT);
        let has_symbol = flat.contains(&Self::SYMBOL);
        let has_boolean = flat.contains(&Self::BOOLEAN);
        let has_refined_num = flat
            .iter()
            .any(|&t| matches!(self.get(t), Ty::RefinedNumber(_)));
        let has_refined_str = flat
            .iter()
            .any(|&t| matches!(self.get(t), Ty::RefinedString(_)));
        let bigint_refined_count = flat
            .iter()
            .filter(|&&t| matches!(self.get(t), Ty::RefinedBigInt(_)))
            .count();
        let has_true = flat
            .iter()
            .any(|&t| matches!(self.get(t), Ty::BoolLiteral(true)));
        let has_false = flat
            .iter()
            .any(|&t| matches!(self.get(t), Ty::BoolLiteral(false)));
        let merge_bools = has_boolean || (has_true && has_false);

        let mut merged_num: Option<NumDomain> = None;
        let mut merged_str: Option<StrDomain> = None;
        let mut merged_bigint: Option<BigIntDomain> = None;

        let mut reduced = Vec::with_capacity(flat.len());
        for id in flat {
            match self.get(id).clone() {
                Ty::Never => continue,
                Ty::NumberLiteral(_) | Ty::RefinedNumber(_) if has_number => continue,
                Ty::NumberLiteral(bits) if has_refined_num => {
                    let nd = NumDomain::singleton(f64::from_bits(bits));
                    merged_num = Some(match merged_num {
                        Some(acc) => acc.union(&nd),
                        None => nd,
                    });
                    continue;
                }
                Ty::RefinedNumber(nd) if has_refined_num => {
                    merged_num = Some(match merged_num {
                        Some(acc) => acc.union(&nd),
                        None => nd,
                    });
                    continue;
                }
                Ty::StringLiteral(_) | Ty::RefinedString(_) if has_string => continue,
                Ty::StringLiteral(s) if has_refined_str => {
                    let sd = StrDomain::from_literal(&s);
                    merged_str = Some(match merged_str {
                        Some(acc) => acc.union(&sd),
                        None => sd,
                    });
                    continue;
                }
                Ty::RefinedString(sd) if has_refined_str => {
                    merged_str = Some(match merged_str {
                        Some(acc) => acc.union(&sd),
                        None => sd,
                    });
                    continue;
                }
                Ty::RefinedBigInt(_) if has_bigint => continue,
                Ty::RefinedBigInt(bd) if bigint_refined_count >= 2 => {
                    merged_bigint = Some(match merged_bigint {
                        Some(acc) => acc.union(&bd),
                        None => bd,
                    });
                    continue;
                }
                Ty::RefinedSymbol(_) if has_symbol => continue,
                Ty::BoolLiteral(_) if merge_bools => continue,
                _ => {
                    if !reduced.contains(&id) {
                        reduced.push(id);
                    }
                }
            }
        }
        if let Some(nd) = merged_num {
            let id = self.refined_number(nd);
            if id != Self::NEVER && !reduced.contains(&id) {
                reduced.push(id);
            }
        }
        if let Some(sd) = merged_str {
            let id = self.refined_string(sd);
            if id != Self::NEVER && !reduced.contains(&id) {
                reduced.push(id);
            }
        }
        if let Some(bd) = merged_bigint {
            let id = self.refined_bigint(bd);
            if id != Self::NEVER && !reduced.contains(&id) {
                reduced.push(id);
            }
        }
        if merge_bools && !has_boolean {
            reduced.push(Self::BOOLEAN);
        }

        reduced.sort();
        reduced.dedup();

        match reduced.len() {
            0 => Self::NEVER,
            1 => reduced[0],
            _ => self.intern(Ty::Union(reduced)),
        }
    }

    fn push_union_member(&self, id: TypeId, out: &mut Vec<TypeId>) {
        match self.get(id) {
            Ty::Never => {}
            Ty::Union(members) => {
                for &m in members {
                    self.push_union_member(m, out);
                }
            }
            _ => out.push(id),
        }
    }

    pub fn widen_literal(&self, id: TypeId) -> TypeId {
        match self.get(id) {
            Ty::NumberLiteral(_) | Ty::RefinedNumber(_) => Self::NUMBER,
            Ty::StringLiteral(_) | Ty::RefinedString(_) => Self::STRING,
            Ty::BoolLiteral(_) => Self::BOOLEAN,
            Ty::RefinedBigInt(_) => Self::BIGINT,
            Ty::RefinedSymbol(_) => Self::SYMBOL,
            _ => id,
        }
    }

    pub fn widen_union_literals(&mut self, id: TypeId) -> TypeId {
        match self.get(id).clone() {
            Ty::NumberLiteral(_)
            | Ty::StringLiteral(_)
            | Ty::BoolLiteral(_)
            | Ty::RefinedNumber(_)
            | Ty::RefinedString(_)
            | Ty::RefinedBigInt(_)
            | Ty::RefinedSymbol(_) => self.widen_literal(id),
            Ty::Union(members) => {
                let widened: Vec<TypeId> =
                    members.into_iter().map(|m| self.widen_literal(m)).collect();
                self.union(widened)
            }
            _ => id,
        }
    }

    pub fn coalesce_literals(&mut self, id: TypeId, max_per_sort: usize) -> TypeId {
        let Ty::Union(members) = self.get(id).clone() else {
            return id;
        };
        let mut str_count = 0usize;
        let mut num_count = 0usize;
        for &m in &members {
            match self.get(m) {
                Ty::StringLiteral(_) => str_count += 1,
                Ty::NumberLiteral(_) => num_count += 1,
                _ => {}
            }
        }
        let widen_str = str_count > max_per_sort;
        let widen_num = num_count > max_per_sort;
        if !widen_str && !widen_num {
            return id;
        }
        let next: Vec<TypeId> = members
            .into_iter()
            .map(|m| match self.get(m) {
                Ty::StringLiteral(_) if widen_str => Self::STRING,
                Ty::NumberLiteral(_) if widen_num => Self::NUMBER,
                _ => m,
            })
            .collect();
        self.union(next)
    }

    pub fn is_gradual(&self, id: TypeId) -> bool {
        matches!(self.get(id), Ty::Any | Ty::Dynamic(_) | Ty::Error)
    }

    pub fn is_dynamic(&self, id: TypeId) -> bool {
        matches!(self.get(id), Ty::Dynamic(_))
    }

    pub fn is_nullable(&self, id: TypeId) -> bool {
        match self.get(id) {
            Ty::Null | Ty::Undefined => true,
            Ty::Union(members) => members.iter().any(|&m| self.is_nullable(m)),
            _ => false,
        }
    }

    pub fn is_promise(&self, id: TypeId) -> bool {
        match self.get(id) {
            Ty::Promise(_) => true,
            Ty::Union(members) => members.iter().any(|&m| self.is_promise(m)),
            _ => false,
        }
    }

    pub fn awaited(&mut self, id: TypeId) -> TypeId {
        match self.get(id).clone() {
            Ty::Promise(inner) => self.awaited(inner),
            Ty::Union(members) => {
                let mapped: Vec<TypeId> = members.into_iter().map(|m| self.awaited(m)).collect();
                self.union(mapped)
            }
            _ => id,
        }
    }

    pub fn remove_nullish(&mut self, id: TypeId) -> TypeId {
        match self.get(id).clone() {
            Ty::Null | Ty::Undefined => Self::NEVER,
            Ty::Union(members) => {
                let kept: Vec<TypeId> = members
                    .into_iter()
                    .filter(|&m| !matches!(self.get(m), Ty::Null | Ty::Undefined))
                    .collect();
                self.union(kept)
            }
            _ => id,
        }
    }

    pub fn remove_null(&mut self, id: TypeId) -> TypeId {
        match self.get(id).clone() {
            Ty::Null => Self::NEVER,
            Ty::Union(members) => {
                let kept: Vec<TypeId> = members
                    .into_iter()
                    .filter(|&m| !matches!(self.get(m), Ty::Null))
                    .collect();
                self.union(kept)
            }
            _ => id,
        }
    }

    pub fn remove_undefined(&mut self, id: TypeId) -> TypeId {
        match self.get(id).clone() {
            Ty::Undefined => Self::NEVER,
            Ty::Union(members) => {
                let kept: Vec<TypeId> = members
                    .into_iter()
                    .filter(|&m| !matches!(self.get(m), Ty::Undefined))
                    .collect();
                self.union(kept)
            }
            _ => id,
        }
    }

    pub fn keep_truthy(&mut self, id: TypeId) -> TypeId {
        match self.get(id).clone() {
            Ty::Null | Ty::Undefined | Ty::Void | Ty::BoolLiteral(false) => Self::NEVER,
            Ty::StringLiteral(s) if s.is_empty() => Self::NEVER,
            Ty::NumberLiteral(bits)
                if f64::from_bits(bits) == 0.0 || f64::from_bits(bits).is_nan() =>
            {
                Self::NEVER
            }
            Ty::RefinedNumber(nd) => {
                let kept = nd.keep_truthy();
                self.refined_number(kept)
            }
            Ty::RefinedString(sd) => {
                let kept = sd.keep_truthy();
                self.refined_string(kept)
            }
            Ty::RefinedBigInt(bd) => {
                let kept = bd.exclude_singleton(0);
                self.refined_bigint(kept)
            }
            Ty::Boolean => self.bool_lit(true),
            Ty::Union(members) => {
                let kept: Vec<TypeId> = members.into_iter().map(|m| self.keep_truthy(m)).collect();
                self.union(kept)
            }
            _ => id,
        }
    }

    pub fn keep_falsy(&mut self, id: TypeId) -> TypeId {
        match self.get(id).clone() {
            Ty::Null | Ty::Undefined | Ty::Void | Ty::BoolLiteral(false) => id,
            Ty::BoolLiteral(true) => Self::NEVER,
            Ty::Boolean => self.bool_lit(false),
            Ty::StringLiteral(s) => {
                if s.is_empty() {
                    id
                } else {
                    Self::NEVER
                }
            }
            Ty::String => self.string_lit(""),
            Ty::RefinedString(sd) => {
                if sd.len.contains_finite(0.0) {
                    self.string_lit("")
                } else {
                    Self::NEVER
                }
            }
            Ty::NumberLiteral(bits) => {
                let n = f64::from_bits(bits);
                if n == 0.0 || n.is_nan() {
                    id
                } else {
                    Self::NEVER
                }
            }
            Ty::RefinedNumber(nd) => {
                let kept = nd.keep_falsy();
                if kept.is_bottom() {
                    Self::NEVER
                } else {
                    self.refined_number(kept)
                }
            }
            Ty::RefinedBigInt(bd) => {
                if bd.contains(0) {
                    self.refined_bigint(BigIntDomain::singleton(0))
                } else {
                    Self::NEVER
                }
            }
            Ty::Number => Self::NUMBER,
            Ty::Any | Ty::Dynamic(_) | Ty::Error | Ty::Unknown => id,
            Ty::Union(members) => {
                let kept: Vec<TypeId> = members.into_iter().map(|m| self.keep_falsy(m)).collect();
                self.union(kept)
            }
            _ => Self::NEVER,
        }
    }

    pub fn is_assignable(&self, src: TypeId, dst: TypeId) -> bool {
        self.is_assignable_inner(src, dst, 0)
    }

    fn is_assignable_inner(&self, src: TypeId, dst: TypeId, depth: usize) -> bool {
        if src == dst || depth > 16 {
            return true;
        }
        let s = self.get(src);
        let d = self.get(dst);

        if matches!(s, Ty::Never | Ty::Any | Ty::Dynamic(_) | Ty::Error) {
            return true;
        }
        if matches!(d, Ty::Unknown | Ty::Any | Ty::Dynamic(_) | Ty::Error) {
            return true;
        }
        if matches!(d, Ty::Never) {
            return false;
        }
        if matches!(s, Ty::Unknown) {
            return false;
        }

        if let Ty::Union(src_members) = s {
            return src_members
                .iter()
                .all(|&m| self.is_assignable_inner(m, dst, depth + 1));
        }
        if let Ty::Union(dst_members) = d {
            return dst_members
                .iter()
                .any(|&m| self.is_assignable_inner(src, m, depth + 1));
        }

        match (s, d) {
            (Ty::NumberLiteral(_), Ty::Number) => true,
            (Ty::RefinedNumber(_), Ty::Number) => true,
            (Ty::Number, Ty::RefinedNumber(d)) => NumDomain::top().is_subset(d),
            (Ty::NumberLiteral(bits), Ty::RefinedNumber(d)) => {
                NumDomain::singleton(f64::from_bits(*bits)).is_subset(d)
            }
            (Ty::RefinedNumber(d), Ty::NumberLiteral(bits)) => {
                d.nan == NanState::Absent && d.singleton_f64() == Some(*bits)
            }
            (Ty::RefinedNumber(a), Ty::RefinedNumber(b)) => a.is_subset(b),
            (Ty::StringLiteral(_), Ty::String) => true,
            (Ty::RefinedString(_), Ty::String) => true,
            (Ty::String, Ty::RefinedString(d)) => d.is_top(),
            (Ty::StringLiteral(s), Ty::RefinedString(d)) => StrDomain::from_literal(s).is_subset(d),
            (Ty::RefinedString(d), Ty::StringLiteral(s)) => d.singleton_str() == Some(s.as_ref()),
            (Ty::RefinedString(a), Ty::RefinedString(b)) => a.is_subset(b),
            (Ty::RefinedBigInt(_), Ty::BigInt) => true,
            (Ty::BigInt, Ty::RefinedBigInt(d)) => d.is_top(),
            (Ty::RefinedBigInt(a), Ty::RefinedBigInt(b)) => a.is_subset(b),
            (Ty::RefinedSymbol(_), Ty::Symbol) => true,
            (Ty::Symbol, Ty::RefinedSymbol(d)) => d.is_top(),
            (Ty::RefinedSymbol(a), Ty::RefinedSymbol(b)) => a.is_subset(b),
            (Ty::BoolLiteral(_), Ty::Boolean) => true,
            (Ty::Undefined, Ty::Void) => true,
            (Ty::Array(se), Ty::Array(de)) => self.is_assignable_inner(*se, *de, depth + 1),
            (Ty::Tuple(se), Ty::Tuple(de)) => {
                se.len() == de.len()
                    && se
                        .iter()
                        .zip(de.iter())
                        .all(|(&a, &b)| self.is_assignable_inner(a, b, depth + 1))
            }
            (Ty::Tuple(se), Ty::Array(de)) => se
                .iter()
                .all(|&a| self.is_assignable_inner(a, *de, depth + 1)),
            (Ty::Promise(si), Ty::Promise(di)) => self.is_assignable_inner(*si, *di, depth + 1),
            (Ty::Map(sk, sv), Ty::Map(dk, dv)) => {
                self.is_assignable_inner(*sk, *dk, depth + 1)
                    && self.is_assignable_inner(*sv, *dv, depth + 1)
            }
            (Ty::Set(se), Ty::Set(de)) => self.is_assignable_inner(*se, *de, depth + 1),
            (Ty::Function(sf), Ty::Function(df)) => self.is_fn_assignable(sf, df, depth + 1),
            (Ty::Overloaded(ss), Ty::Function(df)) => {
                ss.iter().any(|sf| self.is_fn_assignable(sf, df, depth + 1))
            }
            (Ty::Function(sf), Ty::Overloaded(ds)) => {
                ds.iter().all(|df| self.is_fn_assignable(sf, df, depth + 1))
            }
            (Ty::Overloaded(ss), Ty::Overloaded(ds)) => ds
                .iter()
                .all(|df| ss.iter().any(|sf| self.is_fn_assignable(sf, df, depth + 1))),
            (Ty::Object(so), Ty::Object(do_)) => {
                if let Some(dn) = do_.nominal
                    && let Some(sn) = so.nominal
                {
                    if self.is_nominal_subtype(sn, dn) {
                        return true;
                    }
                    if self.nominal_name(dn) == "ArrayBufferView"
                        && matches!(
                            self.nominal_name(sn),
                            "Int8Array"
                                | "Uint8Array"
                                | "Uint8ClampedArray"
                                | "Int16Array"
                                | "Uint16Array"
                                | "Int32Array"
                                | "Uint32Array"
                                | "Float16Array"
                                | "Float32Array"
                                | "Float64Array"
                                | "BigInt64Array"
                                | "BigUint64Array"
                                | "DataView"
                        )
                    {
                        return true;
                    }
                }
                if let Some(dn) = do_.nominal
                    && !so.nominal.is_some_and(|sn| self.is_nominal_subtype(sn, dn))
                {
                    if so.nominal.is_none()
                        && do_.properties.is_empty()
                        && do_.index_signature.is_none()
                        && self.is_object_assignable_to_stdlib_dict(so, self.nominal_name(dn))
                    {
                        return true;
                    }
                    return false;
                }
                for dprop in &do_.properties {
                    if let Some(sprop) = so.properties.iter().find(|p| p.name == dprop.name) {
                        if !self.is_assignable_inner(sprop.ty, dprop.ty, depth + 1) {
                            return false;
                        }
                    } else if let Some(idx_ty) = so.index_signature {
                        if !self.is_assignable_inner(idx_ty, dprop.ty, depth + 1) {
                            return false;
                        }
                    } else if !dprop.optional {
                        return false;
                    }
                }
                if let Some(d_idx) = do_.index_signature {
                    if let Some(s_idx) = so.index_signature {
                        if !self.is_assignable_inner(s_idx, d_idx, depth + 1) {
                            return false;
                        }
                    } else if !so
                        .properties
                        .iter()
                        .all(|p| self.is_assignable_inner(p.ty, d_idx, depth + 1))
                    {
                        return false;
                    }
                }
                true
            }
            _ => false,
        }
    }

    fn is_object_assignable_to_stdlib_dict(&self, so: &ObjectTy, iface_name: &str) -> bool {
        let reg = lyze_stdlib::StdlibRegistry::global();
        let Some(iface) = reg.lookup_interface(iface_name) else {
            return false;
        };
        if !iface.call_sigs.is_empty() || !iface.ctor_sigs.is_empty() {
            return false;
        }
        let members = reg.collect_interface_members(iface_name);
        if members.is_empty() {
            return false;
        }
        for m in members {
            if matches!(
                m.ty,
                lyze_stdlib::model::StdlibType::Fn(_)
                    | lyze_stdlib::model::StdlibType::Overloaded(_)
            ) {
                return false;
            }
            if !m.optional {
                let name = reg.str_at(m.name);
                if !so.properties.iter().any(|p| &*p.name == name) && so.index_signature.is_none() {
                    return false;
                }
            }
        }
        true
    }

    fn is_fn_assignable(&self, src: &FnSig, dst: &FnSig, depth: usize) -> bool {
        if !matches!(self.get(dst.ret), Ty::Void)
            && !self.is_assignable_inner(src.ret, dst.ret, depth)
        {
            return false;
        }
        let required_src = src.params.iter().take_while(|p| !p.optional).count();
        if required_src > dst.params.len() && dst.rest_param.is_none() {
            return false;
        }
        for (i, sp) in src.params.iter().enumerate() {
            if let Some(dp) = dst.params.get(i) {
                if !self.is_assignable_inner(dp.ty, sp.ty, depth) {
                    return false;
                }
            } else if let Some(dr) = dst.rest_param
                && !self.is_assignable_inner(dr, sp.ty, depth)
            {
                return false;
            }
        }
        true
    }

    pub fn is_disjoint(&self, a: TypeId, b: TypeId) -> bool {
        self.is_disjoint_inner(a, b, 0)
    }

    fn is_disjoint_inner(&self, a: TypeId, b: TypeId, depth: usize) -> bool {
        if depth > 16 {
            return false;
        }
        if a == b {
            return matches!(self.get(a), Ty::Never);
        }
        let ta = self.get(a);
        let tb = self.get(b);

        if matches!(ta, Ty::Never) || matches!(tb, Ty::Never) {
            return true;
        }
        if matches!(ta, Ty::Any | Ty::Dynamic(_) | Ty::Error | Ty::Unknown)
            || matches!(tb, Ty::Any | Ty::Dynamic(_) | Ty::Error | Ty::Unknown)
        {
            return false;
        }
        if let Ty::Union(ma) = ta {
            return ma.iter().all(|&x| self.is_disjoint_inner(x, b, depth + 1));
        }
        if let Ty::Union(mb) = tb {
            return mb.iter().all(|&y| self.is_disjoint_inner(a, y, depth + 1));
        }

        match (ta, tb) {
            (Ty::NumberLiteral(x), Ty::NumberLiteral(y)) => x != y,
            (Ty::RefinedNumber(x), Ty::RefinedNumber(y)) => x.is_disjoint(y),
            (Ty::RefinedNumber(x), Ty::NumberLiteral(y))
            | (Ty::NumberLiteral(y), Ty::RefinedNumber(x)) => {
                x.is_disjoint(&NumDomain::singleton(f64::from_bits(*y)))
            }
            (Ty::RefinedNumber(_), Ty::Number) | (Ty::Number, Ty::RefinedNumber(_)) => false,
            (Ty::StringLiteral(x), Ty::StringLiteral(y)) => x != y,
            (Ty::RefinedString(x), Ty::RefinedString(y)) => x.is_disjoint(y),
            (Ty::RefinedString(x), Ty::StringLiteral(y))
            | (Ty::StringLiteral(y), Ty::RefinedString(x)) => {
                x.is_disjoint(&StrDomain::from_literal(y))
            }
            (Ty::RefinedString(_), Ty::String) | (Ty::String, Ty::RefinedString(_)) => false,
            (Ty::RefinedBigInt(x), Ty::RefinedBigInt(y)) => x.is_disjoint(y),
            (Ty::RefinedBigInt(_), Ty::BigInt) | (Ty::BigInt, Ty::RefinedBigInt(_)) => false,
            (Ty::RefinedSymbol(x), Ty::RefinedSymbol(y)) => x.is_disjoint(y),
            (Ty::RefinedSymbol(_), Ty::Symbol) | (Ty::Symbol, Ty::RefinedSymbol(_)) => false,
            (Ty::BoolLiteral(x), Ty::BoolLiteral(y)) => x != y,
            (Ty::Number, Ty::NumberLiteral(_))
            | (Ty::NumberLiteral(_), Ty::Number)
            | (Ty::String, Ty::StringLiteral(_))
            | (Ty::StringLiteral(_), Ty::String)
            | (Ty::Boolean, Ty::BoolLiteral(_))
            | (Ty::BoolLiteral(_), Ty::Boolean)
            | (Ty::Undefined, Ty::Void)
            | (Ty::Void, Ty::Undefined) => false,
            (Ty::Object(oa), Ty::Object(ob)) => {
                if let (Some(na), Some(nb)) = (oa.nominal, ob.nominal)
                    && !self.is_nominal_subtype(na, nb)
                    && !self.is_nominal_subtype(nb, na)
                {
                    return true;
                }
                for pa in &oa.properties {
                    if let Some(pb) = ob.properties.iter().find(|p| p.name == pa.name)
                        && !pa.optional
                        && !pb.optional
                        && self.is_disjoint_inner(pa.ty, pb.ty, depth + 1)
                    {
                        return true;
                    }
                }
                false
            }
            (Ty::Array(_), Ty::Tuple(_)) | (Ty::Tuple(_), Ty::Array(_)) => false,
            (Ty::Function(_), Ty::Overloaded(_)) | (Ty::Overloaded(_), Ty::Function(_)) => false,
            (Ty::Object(_), Ty::Function(_))
            | (Ty::Function(_), Ty::Object(_))
            | (Ty::Object(_), Ty::Overloaded(_))
            | (Ty::Overloaded(_), Ty::Object(_)) => false,
            _ => std::mem::discriminant(ta) != std::mem::discriminant(tb),
        }
    }

    pub fn display(&self, id: TypeId) -> String {
        self.display_inner(id, 0)
    }

    fn display_inner(&self, id: TypeId, depth: usize) -> String {
        if depth > 6 {
            return "...".to_string();
        }
        match self.get(id) {
            Ty::Number => "number".to_string(),
            Ty::String => "string".to_string(),
            Ty::Boolean => "boolean".to_string(),
            Ty::BigInt => "bigint".to_string(),
            Ty::Symbol => "symbol".to_string(),
            Ty::Null => "null".to_string(),
            Ty::Undefined => "undefined".to_string(),
            Ty::Void => "void".to_string(),
            Ty::Never => "never".to_string(),
            Ty::Unknown => "unknown".to_string(),
            Ty::Any => "any".to_string(),
            Ty::Error => "error".to_string(),
            Ty::Dynamic(DynamicReason::UnannotatedParam) => "any /* unannotated */".to_string(),
            Ty::Dynamic(DynamicReason::UnsupportedDts) => "any /* unmodeled .d.ts */".to_string(),
            Ty::Dynamic(DynamicReason::ExternalUrl) => "any /* external URL */".to_string(),
            Ty::NumberLiteral(bits) => {
                let n = f64::from_bits(*bits);
                if n.fract() == 0.0 && n.is_finite() {
                    format!("{n:.0}")
                } else {
                    format!("{n}")
                }
            }
            Ty::StringLiteral(s) => format!("\"{s}\""),
            Ty::BoolLiteral(b) => {
                if *b {
                    "true".to_string()
                } else {
                    "false".to_string()
                }
            }
            Ty::RefinedNumber(nd) => nd.display(false),
            Ty::RefinedString(sd) => sd.display(),
            Ty::RefinedBigInt(bd) => bd.display(),
            Ty::RefinedSymbol(sd) => sd.display(),
            Ty::Union(members) => {
                let mut ordered: Vec<TypeId> = members.clone();
                ordered.sort_by_key(|&m| match self.get(m) {
                    Ty::Null => 1u8,
                    Ty::Undefined => 2u8,
                    _ => 0u8,
                });
                let parts: Vec<String> = ordered
                    .iter()
                    .map(|&m| self.display_inner(m, depth + 1))
                    .collect();
                parts.join(" | ")
            }
            Ty::Object(obj) => {
                if let Some(nom) = obj.nominal {
                    let nom_name = self.nominal_name(nom);
                    if nom_name.ends_with("Constructor")
                        && let Some(ctor) = &obj.ctor_sig
                    {
                        return self.display_fn_sig(ctor, depth + 1);
                    }
                    return nom_name.to_string();
                }
                if obj.properties.is_empty() && obj.index_signature.is_none() {
                    return "{}".to_string();
                }
                let mut fields = Vec::new();
                for p in &obj.properties {
                    let opt = if p.optional { "?" } else { "" };
                    let ro = if p.readonly { "readonly " } else { "" };
                    fields.push(format!(
                        "{ro}{}{opt}: {}",
                        p.name,
                        self.display_inner(p.ty, depth + 1)
                    ));
                }
                if let Some(idx) = obj.index_signature {
                    fields.push(format!(
                        "[key: string]: {}",
                        self.display_inner(idx, depth + 1)
                    ));
                }
                format!("{{ {} }}", fields.join("; "))
            }
            Ty::Function(sig) => self.display_fn_sig(sig, depth + 1),
            Ty::Overloaded(sigs) => {
                if let Some(first) = sigs.first() {
                    if sigs.len() == 1 {
                        self.display_fn_sig(first, depth + 1)
                    } else {
                        format!(
                            "{} (+{} overloads)",
                            self.display_fn_sig(first, depth + 1),
                            sigs.len() - 1
                        )
                    }
                } else {
                    "() => void".to_string()
                }
            }
            Ty::Array(elem) => {
                let inner = self.display_inner(*elem, depth + 1);
                if matches!(self.get(*elem), Ty::Union(_) | Ty::Function(_)) {
                    format!("({inner})[]")
                } else {
                    format!("{inner}[]")
                }
            }
            Ty::Tuple(items) => {
                let parts: Vec<String> = items
                    .iter()
                    .map(|&i| self.display_inner(i, depth + 1))
                    .collect();
                format!("[{}]", parts.join(", "))
            }
            Ty::Promise(inner) => format!("Promise<{}>", self.display_inner(*inner, depth + 1)),
            Ty::Map(k, v) => format!(
                "Map<{}, {}>",
                self.display_inner(*k, depth + 1),
                self.display_inner(*v, depth + 1)
            ),
            Ty::Set(v) => format!("Set<{}>", self.display_inner(*v, depth + 1)),
        }
    }

    fn display_fn_sig(&self, sig: &FnSig, depth: usize) -> String {
        let mut params =
            Vec::with_capacity(sig.params.len() + usize::from(sig.rest_param.is_some()));
        for p in &sig.params {
            let opt = if p.optional { "?" } else { "" };
            params.push(format!(
                "{}{opt}: {}",
                p.name,
                self.display_inner(p.ty, depth)
            ));
        }
        if let Some(rest) = sig.rest_param {
            params.push(format!("...args: {}[]", self.display_inner(rest, depth)));
        }
        format!(
            "({}) => {}",
            params.join(", "),
            self.display_inner(sig.ret, depth)
        )
    }

    pub fn merge_object_prop(&mut self, obj_id: TypeId, name: &str, prop_ty: TypeId) -> TypeId {
        let widened = self.widen_union_literals(prop_ty);
        if let Ty::Object(mut obj) = self.get(obj_id).clone() {
            if let Some(existing) = obj.properties.iter_mut().find(|p| &*p.name == name) {
                let old_ty = existing.ty;
                existing.ty = self.union([old_ty, widened]);
                existing.optional = false;
            } else {
                obj.properties.push(PropTy {
                    name: name.into(),
                    ty: widened,
                    optional: false,
                    readonly: false,
                });
                obj.properties.sort_by(|a, b| a.name.cmp(&b.name));
            }
            self.intern(Ty::Object(obj))
        } else {
            obj_id
        }
    }

    pub fn build_object_from_map(
        &mut self,
        map: BTreeMap<Box<str>, (TypeId, bool)>,
        nominal: Option<NominalId>,
    ) -> TypeId {
        let properties = map
            .into_iter()
            .map(|(name, (ty, optional))| PropTy {
                name,
                ty,
                optional,
                readonly: false,
            })
            .collect();
        self.object_full(properties, None, nominal)
    }
}

pub fn export_ty(store: &TypeStore, id: TypeId) -> ExportedTy {
    export_ty_inner(store, id, 0)
}

fn export_ty_inner(store: &TypeStore, id: TypeId, depth: usize) -> ExportedTy {
    if depth >= EXPORT_MAX_DEPTH {
        return ExportedTy::Unknown;
    }
    match store.get(id) {
        Ty::Number => ExportedTy::Number,
        Ty::String => ExportedTy::String,
        Ty::Boolean => ExportedTy::Boolean,
        Ty::BigInt => ExportedTy::BigInt,
        Ty::Symbol => ExportedTy::Symbol,
        Ty::Null => ExportedTy::Null,
        Ty::Undefined => ExportedTy::Undefined,
        Ty::Void => ExportedTy::Void,
        Ty::Never => ExportedTy::Never,
        Ty::Unknown => ExportedTy::Unknown,
        Ty::Any => ExportedTy::Any,
        Ty::Error => ExportedTy::Error,
        Ty::Dynamic(r) => ExportedTy::Dynamic(*r),
        Ty::NumberLiteral(bits) => ExportedTy::NumberLiteral(*bits),
        Ty::StringLiteral(s) => ExportedTy::StringLiteral(s.clone()),
        Ty::BoolLiteral(b) => ExportedTy::BoolLiteral(*b),
        Ty::RefinedNumber(nd) => ExportedTy::RefinedNumber(nd.clone()),
        Ty::RefinedString(sd) => ExportedTy::RefinedString(sd.clone()),
        Ty::RefinedBigInt(bd) => ExportedTy::RefinedBigInt(bd.clone()),
        Ty::RefinedSymbol(sd) => ExportedTy::RefinedSymbol(sd.clone()),
        Ty::Union(members) => ExportedTy::Union(
            members
                .iter()
                .map(|&m| export_ty_inner(store, m, depth + 1))
                .collect(),
        ),
        Ty::Object(obj) => ExportedTy::Object(ExportedObjectTy {
            properties: obj
                .properties
                .iter()
                .map(|p| ExportedPropTy {
                    name: p.name.clone(),
                    ty: export_ty_inner(store, p.ty, depth + 1),
                    optional: p.optional,
                    readonly: p.readonly,
                })
                .collect(),
            index_signature: obj
                .index_signature
                .map(|idx| Box::new(export_ty_inner(store, idx, depth + 1))),
            nominal_name: obj.nominal.map(|nom| Box::from(store.nominal_name(nom))),
            ctor_sig: obj
                .ctor_sig
                .as_deref()
                .map(|s| Box::new(export_fn_sig(store, s, depth + 1))),
            init_fields: obj
                .init_fields
                .iter()
                .map(|(k, v)| (k.clone(), export_ty_inner(store, *v, depth + 1)))
                .collect(),
        }),
        Ty::Function(sig) => ExportedTy::Function(export_fn_sig(store, sig, depth + 1)),
        Ty::Overloaded(sigs) => ExportedTy::Overloaded(
            sigs.iter()
                .map(|s| export_fn_sig(store, s, depth + 1))
                .collect(),
        ),
        Ty::Array(e) => ExportedTy::Array(Box::new(export_ty_inner(store, *e, depth + 1))),
        Ty::Tuple(items) => ExportedTy::Tuple(
            items
                .iter()
                .map(|&i| export_ty_inner(store, i, depth + 1))
                .collect(),
        ),
        Ty::Promise(inner) => {
            ExportedTy::Promise(Box::new(export_ty_inner(store, *inner, depth + 1)))
        }
        Ty::Map(k, v) => ExportedTy::Map(
            Box::new(export_ty_inner(store, *k, depth + 1)),
            Box::new(export_ty_inner(store, *v, depth + 1)),
        ),
        Ty::Set(v) => ExportedTy::Set(Box::new(export_ty_inner(store, *v, depth + 1))),
    }
}

fn export_fn_sig(store: &TypeStore, sig: &FnSig, depth: usize) -> ExportedFnSig {
    ExportedFnSig {
        params: sig
            .params
            .iter()
            .map(|p| ExportedParamTy {
                name: p.name.clone(),
                ty: export_ty_inner(store, p.ty, depth),
                optional: p.optional,
            })
            .collect(),
        rest_param: sig
            .rest_param
            .map(|r| Box::new(export_ty_inner(store, r, depth))),
        ret: Box::new(export_ty_inner(store, sig.ret, depth)),
        throws: sig
            .throws
            .iter()
            .map(|&t| export_ty_inner(store, t, depth))
            .collect(),
        rejects: sig
            .rejects
            .iter()
            .map(|&t| export_ty_inner(store, t, depth))
            .collect(),
        summary: sig.summary.clone(),
    }
}

pub fn import_ty(store: &mut TypeStore, ty: &ExportedTy) -> TypeId {
    match ty {
        ExportedTy::Number => TypeStore::NUMBER,
        ExportedTy::String => TypeStore::STRING,
        ExportedTy::Boolean => TypeStore::BOOLEAN,
        ExportedTy::BigInt => TypeStore::BIGINT,
        ExportedTy::Symbol => TypeStore::SYMBOL,
        ExportedTy::Null => TypeStore::NULL,
        ExportedTy::Undefined => TypeStore::UNDEFINED,
        ExportedTy::Void => TypeStore::VOID,
        ExportedTy::Never => TypeStore::NEVER,
        ExportedTy::Unknown => TypeStore::UNKNOWN,
        ExportedTy::Any => TypeStore::ANY,
        ExportedTy::Error => TypeStore::ERROR,
        ExportedTy::Dynamic(DynamicReason::UnannotatedParam) => TypeStore::DYNAMIC_PARAM,
        ExportedTy::Dynamic(DynamicReason::UnsupportedDts) => TypeStore::DYNAMIC_DTS,
        ExportedTy::Dynamic(DynamicReason::ExternalUrl) => TypeStore::DYNAMIC_EXTERNAL_URL,
        ExportedTy::NumberLiteral(bits) => store.number_lit(*bits),
        ExportedTy::StringLiteral(s) => store.string_lit(s.clone()),
        ExportedTy::BoolLiteral(b) => store.bool_lit(*b),
        ExportedTy::RefinedNumber(nd) => store.refined_number(nd.clone()),
        ExportedTy::RefinedString(sd) => store.refined_string(sd.clone()),
        ExportedTy::RefinedBigInt(bd) => store.refined_bigint(bd.clone()),
        ExportedTy::RefinedSymbol(sd) => store.refined_symbol(sd.clone()),
        ExportedTy::Union(members) => {
            let ids: Vec<TypeId> = members.iter().map(|m| import_ty(store, m)).collect();
            store.union(ids)
        }
        ExportedTy::Object(obj) => {
            let properties = obj
                .properties
                .iter()
                .map(|p| PropTy {
                    name: p.name.clone(),
                    ty: import_ty(store, &p.ty),
                    optional: p.optional,
                    readonly: p.readonly,
                })
                .collect();
            let index_signature = obj.index_signature.as_deref().map(|i| import_ty(store, i));
            let nominal = obj.nominal_name.as_deref().map(|name| {
                store
                    .nominal_by_name(name)
                    .unwrap_or_else(|| store.new_nominal(name, None))
            });
            let ctor_sig = obj
                .ctor_sig
                .as_deref()
                .map(|s| Box::new(import_fn_sig(store, s)));
            let init_fields = obj
                .init_fields
                .iter()
                .map(|(k, v)| (k.clone(), import_ty(store, v)))
                .collect();
            store.object_with_ctor_and_init(
                properties,
                index_signature,
                nominal,
                ctor_sig,
                init_fields,
            )
        }
        ExportedTy::Function(sig) => {
            let imported = import_fn_sig(store, sig);
            store.intern(Ty::Function(imported))
        }
        ExportedTy::Overloaded(sigs) => {
            let imported: Vec<FnSig> = sigs.iter().map(|s| import_fn_sig(store, s)).collect();
            store.intern(Ty::Overloaded(imported))
        }
        ExportedTy::Array(e) => {
            let elem = import_ty(store, e);
            store.array(elem)
        }
        ExportedTy::Tuple(items) => {
            let ids: Vec<TypeId> = items.iter().map(|i| import_ty(store, i)).collect();
            store.intern(Ty::Tuple(ids))
        }
        ExportedTy::Promise(inner) => {
            let i = import_ty(store, inner);
            store.promise(i)
        }
        ExportedTy::Map(k, v) => {
            let ki = import_ty(store, k);
            let vi = import_ty(store, v);
            store.intern(Ty::Map(ki, vi))
        }
        ExportedTy::Set(v) => {
            let vi = import_ty(store, v);
            store.intern(Ty::Set(vi))
        }
    }
}

fn import_fn_sig(store: &mut TypeStore, sig: &ExportedFnSig) -> FnSig {
    FnSig {
        params: sig
            .params
            .iter()
            .map(|p| ParamTy {
                name: p.name.clone(),
                ty: import_ty(store, &p.ty),
                optional: p.optional,
            })
            .collect(),
        rest_param: sig.rest_param.as_deref().map(|r| import_ty(store, r)),
        ret: import_ty(store, &sig.ret),
        throws: sig.throws.iter().map(|t| import_ty(store, t)).collect(),
        rejects: sig.rejects.iter().map(|t| import_ty(store, t)).collect(),
        summary: sig.summary.clone(),
    }
}
