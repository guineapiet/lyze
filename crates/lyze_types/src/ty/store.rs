use std::collections::BTreeMap;
use std::sync::Arc;

use rustc_hash::{FxHashMap, FxHashSet};

use lyze_hir::CanonF64;

use crate::domain::{BigIntDomain, NumDomain, StrDomain, SymbolDomain};

use super::export::{ExportedNamespace, ExportedNominalDef};
use super::{
    ArityMode, CallableTy, DynamicReason, FnCallKind, FnSig, NominalId, NominalKey, ObjectTy,
    PropTy, PropVisibility, Ty, TypeId,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct LazyNamespace {
    pub(super) exports: ExportedNamespace,
    pub(super) cached: FxHashMap<Box<str>, TypeId>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeStore {
    types: Vec<Ty>,
    pub(super) has_type_param: Vec<bool>,
    intern_map: FxHashMap<Ty, TypeId>,
    pub(super) nominal_keys: Vec<NominalKey>,
    pub(super) nominal_parents: Vec<Option<NominalId>>,
    pub(super) nominal_by_key: FxHashMap<NominalKey, NominalId>,
    pub(super) nominal_instance_tys: Vec<Option<TypeId>>,
    pub(super) pending_nominals: FxHashMap<NominalId, Arc<ExportedNominalDef>>,
    pub(super) nominal_param_truthy_non_null_fields: FxHashMap<NominalId, Vec<(u8, Box<str>)>>,
    pub(super) nominal_ctor_param_fields: FxHashMap<NominalId, Vec<(Box<str>, usize)>>,
    pub(super) nullable_lifecycle_fields: FxHashSet<(NominalId, Box<str>)>,
    pub(super) strict_closed_nominals: FxHashSet<NominalId>,
    pub(super) strict_mode: bool,
    pub(super) lazy_namespaces: FxHashMap<NominalId, LazyNamespace>,
    pub(super) next_namespace_id: u32,
    pub(super) type_aliases: FxHashMap<TypeId, Box<str>>,
    pub(super) type_param_bounds: FxHashMap<u8, TypeId>,
    pub(super) nominal_super_type_args: FxHashMap<NominalId, Vec<Option<TypeId>>>,
    pub(super) nominal_contracts: FxHashMap<NominalId, super::nominal::NominalContractMeta>,
    pub(super) structural_member_cache: FxHashMap<(TypeId, Box<str>), TypeId>,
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
    pub const DYNAMIC_OPEN_PROP: TypeId = TypeId(15);
    pub const DYNAMIC_UNRESOLVED: TypeId = TypeId(16);

    pub fn new() -> Self {
        let mut store = Self {
            types: Vec::with_capacity(64),
            has_type_param: Vec::with_capacity(64),
            intern_map: FxHashMap::with_capacity_and_hasher(64, Default::default()),
            nominal_keys: Vec::new(),
            nominal_parents: Vec::new(),
            nominal_by_key: FxHashMap::default(),
            nominal_instance_tys: Vec::new(),
            pending_nominals: FxHashMap::default(),
            nominal_param_truthy_non_null_fields: FxHashMap::default(),
            nominal_ctor_param_fields: FxHashMap::default(),
            nullable_lifecycle_fields: FxHashSet::default(),
            strict_closed_nominals: FxHashSet::default(),
            strict_mode: false,
            lazy_namespaces: FxHashMap::default(),
            next_namespace_id: 0,
            type_aliases: FxHashMap::default(),
            type_param_bounds: FxHashMap::default(),
            nominal_super_type_args: FxHashMap::default(),
            nominal_contracts: FxHashMap::default(),
            structural_member_cache: FxHashMap::default(),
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
            Ty::Dynamic(DynamicReason::OpenProperty),
            Ty::Dynamic(DynamicReason::Unresolved),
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
        let has_tp = self.ty_has_type_param(&ty);
        let id = TypeId(self.types.len() as u32);
        self.intern_map.insert(ty.clone(), id);
        self.types.push(ty);
        self.has_type_param.push(has_tp);
        id
    }

    fn ty_has_type_param(&self, ty: &Ty) -> bool {
        match ty {
            Ty::TypeParam(_) => true,
            Ty::Array(e) | Ty::Promise(e) | Ty::Set(e) => self.contains_type_param(*e),
            Ty::Map(k, v) => self.contains_type_param(*k) || self.contains_type_param(*v),
            Ty::Tuple(items) | Ty::Union(items) => {
                items.iter().any(|&i| self.contains_type_param(i))
            }
            Ty::Callable(c) => {
                c.call_sigs.iter().any(|s| self.sig_has_type_param(s))
                    || c.ctor_sigs.iter().any(|s| self.sig_has_type_param(s))
                    || c.static_props
                        .iter()
                        .any(|p| self.contains_type_param(p.ty))
                    || c.prototype_ty.is_some_and(|t| self.contains_type_param(t))
            }
            Ty::Object(obj) => {
                obj.properties
                    .iter()
                    .any(|p| self.contains_type_param(p.ty))
                    || obj
                        .string_index
                        .is_some_and(|i| self.contains_type_param(i))
                    || obj
                        .number_index
                        .is_some_and(|i| self.contains_type_param(i))
            }
            _ => false,
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.types.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.types.is_empty()
    }

    #[inline]
    pub fn get(&self, id: TypeId) -> &Ty {
        &self.types[id.0 as usize]
    }

    pub fn set_type_alias(&mut self, id: TypeId, name: Box<str>) {
        if matches!(self.get(id), Ty::Union(_) | Ty::Object(_)) {
            self.type_aliases.entry(id).or_insert(name);
        }
    }

    pub fn type_alias(&self, id: TypeId) -> Option<&str> {
        self.type_aliases.get(&id).map(|s| s.as_ref())
    }

    pub fn object(&mut self, properties: Vec<PropTy>) -> TypeId {
        self.object_full(properties, None, None)
    }

    pub fn object_full(
        &mut self,
        properties: Vec<PropTy>,
        string_index: Option<TypeId>,
        nominal: Option<NominalId>,
    ) -> TypeId {
        self.object_with_init(properties, string_index, None, nominal, Vec::new(), false)
    }

    pub fn object_split_index(
        &mut self,
        properties: Vec<PropTy>,
        string_index: Option<TypeId>,
        number_index: Option<TypeId>,
        nominal: Option<NominalId>,
    ) -> TypeId {
        self.object_with_init(
            properties,
            string_index,
            number_index,
            nominal,
            Vec::new(),
            false,
        )
    }

    pub fn object_with_init(
        &mut self,
        mut properties: Vec<PropTy>,
        string_index: Option<TypeId>,
        number_index: Option<TypeId>,
        nominal: Option<NominalId>,
        init_fields: Vec<(Box<str>, TypeId)>,
        open: bool,
    ) -> TypeId {
        properties.sort_by(|a, b| a.name.cmp(&b.name));
        properties.dedup_by(|a, b| a.name == b.name);
        self.intern(Ty::Object(ObjectTy {
            properties,
            string_index,
            number_index,
            nominal,
            init_fields,
            open,
            frozen: false,
            null_proto: false,
        }))
    }

    pub fn open_object(
        &mut self,
        properties: Vec<PropTy>,
        string_index: Option<TypeId>,
        nominal: Option<NominalId>,
    ) -> TypeId {
        self.object_with_init(properties, string_index, None, nominal, Vec::new(), true)
    }

    pub fn callable(&mut self, mut c: CallableTy) -> TypeId {
        c.static_props.sort_by(|a, b| a.name.cmp(&b.name));
        c.static_props.dedup_by(|a, b| a.name == b.name);
        self.intern(Ty::Callable(c))
    }

    pub fn function(&mut self, sig: FnSig) -> TypeId {
        let open = matches!(sig.arity, ArityMode::PlainJs);
        let ctor_sigs = match sig.call_kind {
            FnCallKind::Function => vec![sig.clone()],
            FnCallKind::NonConstructible => Vec::new(),
            FnCallKind::ClassCtor { .. } => vec![sig.clone()],
        };
        let is_abstract_ctor = matches!(sig.call_kind, FnCallKind::ClassCtor { is_abstract: true });
        let call_sigs = match sig.call_kind {
            FnCallKind::ClassCtor { .. } => Vec::new(),
            FnCallKind::Function | FnCallKind::NonConstructible => vec![sig],
        };
        self.intern(Ty::Callable(CallableTy {
            call_sigs,
            ctor_sigs,
            is_abstract_ctor,
            static_props: Vec::new(),
            prototype_ty: None,
            nominal: None,
            open,
        }))
    }

    pub fn overloaded(&mut self, mut sigs: Vec<FnSig>) -> TypeId {
        if sigs.len() == 1
            && let Some(single) = sigs.pop()
        {
            return self.function(single);
        }
        let open = sigs.iter().any(|s| matches!(s.arity, ArityMode::PlainJs));
        let ctor_sigs: Vec<FnSig> = sigs
            .iter()
            .filter(|s| !matches!(s.call_kind, FnCallKind::NonConstructible))
            .cloned()
            .collect();
        self.intern(Ty::Callable(CallableTy {
            call_sigs: sigs,
            ctor_sigs,
            is_abstract_ctor: false,
            static_props: Vec::new(),
            prototype_ty: None,
            nominal: None,
            open,
        }))
    }

    pub fn set_object_open(&mut self, obj_id: TypeId, open: bool) -> TypeId {
        match self.get(obj_id).clone() {
            Ty::Object(mut obj) => {
                if obj.open == open {
                    return obj_id;
                }
                obj.open = open;
                self.intern(Ty::Object(obj))
            }
            Ty::Callable(mut c) => {
                if c.open == open {
                    return obj_id;
                }
                c.open = open;
                self.intern(Ty::Callable(c))
            }
            _ => obj_id,
        }
    }

    pub fn set_object_null_proto(&mut self, obj_id: TypeId, null_proto: bool) -> TypeId {
        match self.get(obj_id).clone() {
            Ty::Object(mut obj) => {
                if obj.null_proto == null_proto {
                    return obj_id;
                }
                obj.null_proto = null_proto;
                self.intern(Ty::Object(obj))
            }
            _ => obj_id,
        }
    }

    pub fn set_object_frozen(&mut self, obj_id: TypeId, frozen: bool) -> TypeId {
        match self.get(obj_id).clone() {
            Ty::Object(mut obj) => {
                if obj.frozen == frozen && (!frozen || !obj.open) {
                    return obj_id;
                }
                obj.frozen = frozen;
                if frozen {
                    obj.open = false;
                    for p in &mut obj.properties {
                        p.readonly = true;
                    }
                }
                self.intern(Ty::Object(obj))
            }
            _ => obj_id,
        }
    }

    pub fn set_object_index_sig(&mut self, obj_id: TypeId, idx_ty: TypeId) -> TypeId {
        if let Ty::Object(mut obj) = self.get(obj_id).clone() {
            obj.string_index = Some(match obj.string_index {
                Some(prev) => self.union([prev, idx_ty]),
                None => idx_ty,
            });
            obj.open = true;
            self.intern(Ty::Object(obj))
        } else {
            obj_id
        }
    }

    pub fn set_object_number_index(&mut self, obj_id: TypeId, idx_ty: TypeId) -> TypeId {
        if let Ty::Object(mut obj) = self.get(obj_id).clone() {
            obj.number_index = Some(match obj.number_index {
                Some(prev) => self.union([prev, idx_ty]),
                None => idx_ty,
            });
            obj.open = true;
            self.intern(Ty::Object(obj))
        } else {
            obj_id
        }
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

    pub fn readonly_array(&mut self, elem: TypeId) -> TypeId {
        let nom = self
            .stdlib_nominal_by_name("ReadonlyArray")
            .unwrap_or_else(|| self.new_stdlib_nominal("ReadonlyArray", None));
        self.intern(Ty::Object(ObjectTy {
            properties: vec![PropTy {
                name: "length".into(),
                ty: Self::NUMBER,
                optional: false,
                readonly: true,
                visibility: PropVisibility::Public,
            }],
            string_index: None,
            number_index: Some(elem),
            nominal: Some(nom),
            open: false,
            null_proto: false,
            frozen: true,
            init_fields: Vec::new(),
        }))
    }

    pub fn readonly_array_elem(&self, id: TypeId) -> Option<TypeId> {
        match self.get(id) {
            Ty::Object(o)
                if o.nominal
                    .is_some_and(|n| self.nominal_name(n) == "ReadonlyArray") =>
            {
                o.number_index
            }
            _ => None,
        }
    }

    pub fn promise(&mut self, inner: TypeId) -> TypeId {
        self.intern(Ty::Promise(inner))
    }

    pub fn string_lit(&mut self, s: impl Into<Box<str>>) -> TypeId {
        self.intern(Ty::StringLiteral(s.into()))
    }

    pub fn number_lit(&mut self, bits: u64) -> TypeId {
        let norm = CanonF64::from_wire_bits(bits).bits();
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
        if let Some(bits) = d.exact_singleton_f64() {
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
            Ty::Union(members) if !members.is_empty() => {
                let mut acc: Option<NumDomain> = None;
                for &m in members {
                    let md = self.as_num_domain(m)?;
                    acc = Some(match acc {
                        Some(cur) => cur.union(&md),
                        None => md,
                    });
                }
                acc
            }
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
        if flat.contains(&Self::ERROR) {
            return Self::ERROR;
        }
        if flat.contains(&Self::ANY) {
            return Self::ANY;
        }
        if let Some(&dyn_id) = flat
            .iter()
            .filter(|&&t| matches!(self.get(t), Ty::Dynamic(_)))
            .min()
        {
            return dyn_id;
        }
        if flat.contains(&Self::UNKNOWN) {
            return Self::UNKNOWN;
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
        let has_non_never_array = flat
            .iter()
            .any(|&t| matches!(self.get(t), Ty::Array(e) if *e != Self::NEVER));

        let mut merged_num: Option<NumDomain> = None;
        let mut merged_str: Option<StrDomain> = None;
        let mut merged_bigint: Option<BigIntDomain> = None;

        let mut reduced = Vec::with_capacity(flat.len());
        for id in flat {
            match self.get(id).clone() {
                Ty::Never => continue,
                Ty::Array(e) if e == Self::NEVER && has_non_never_array => continue,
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

    pub fn merge_object_prop(&mut self, obj_id: TypeId, name: &str, prop_ty: TypeId) -> TypeId {
        let widened = self.widen_union_literals(prop_ty);
        match self.get(obj_id).clone() {
            Ty::Object(mut obj) => {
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
                        visibility: PropVisibility::Public,
                    });
                    obj.properties.sort_by(|a, b| a.name.cmp(&b.name));
                }
                self.intern(Ty::Object(obj))
            }
            Ty::Callable(mut c) => {
                if let Some(existing) = c.static_props.iter_mut().find(|p| &*p.name == name) {
                    let old_ty = existing.ty;
                    existing.ty = self.union([old_ty, widened]);
                    existing.optional = false;
                } else {
                    c.static_props.push(PropTy {
                        name: name.into(),
                        ty: widened,
                        optional: false,
                        readonly: false,
                        visibility: PropVisibility::Public,
                    });
                    c.static_props.sort_by(|a, b| a.name.cmp(&b.name));
                }
                self.intern(Ty::Callable(c))
            }
            _ => obj_id,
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
                visibility: PropVisibility::Public,
            })
            .collect();
        self.object_full(properties, None, nominal)
    }

    pub fn find_interned(&self, ty: &Ty) -> Option<TypeId> {
        self.intern_map.get(ty).copied()
    }

    pub fn cached_structural_member(&self, ty: TypeId, prop: &str) -> Option<TypeId> {
        self.structural_member_cache
            .get(&(ty, prop.into()))
            .copied()
    }

    pub fn record_structural_member(&mut self, ty: TypeId, prop: &str, member_ty: TypeId) {
        self.structural_member_cache
            .insert((ty, prop.into()), member_ty);
    }

    pub fn build_open_object_from_map(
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
                visibility: PropVisibility::Public,
            })
            .collect();
        self.open_object(properties, None, nominal)
    }
}
