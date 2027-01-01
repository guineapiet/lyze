use lyze_stdlib::StdlibRegistry;
use lyze_stdlib::model::{StdlibFnSig, StdlibType};

use crate::domain::NumDomain;
use crate::stdlib_bridge::ensure_stdlib_nominal;
use crate::ty::{CallableTy, FnSig, ParamTy, PropTy, Ty, TypeId, TypeStore};

pub(super) const MAX_TYPE_DEPTH: u8 = 6;

pub(super) fn convert_props_with_proto(
    store: &mut TypeStore,
    props: &[lyze_stdlib::model::StdlibProp],
    depth: u8,
    tp_args: &[TypeId],
    initial_proto: Option<TypeId>,
) -> (Vec<PropTy>, Option<TypeId>) {
    let reg = StdlibRegistry::global();
    let mut proto_inst = initial_proto;
    let converted = props
        .iter()
        .map(|p| {
            let prop_name = reg.str_at(p.name);
            if prop_name == "prototype"
                && proto_inst.is_none()
                && let StdlibType::Named(pid) = p.ty
            {
                let pname = reg.str_at(pid);
                if reg.lookup_interface(pname).is_some() {
                    proto_inst = Some(ensure_stdlib_nominal(store, pname));
                }
            }
            let base_ty = convert_stdlib_type_subst(store, &p.ty, depth, tp_args, None);
            PropTy {
                name: prop_name.into(),
                ty: with_optional(store, base_ty, p.optional),
                optional: p.optional,
                readonly: p.readonly,
                visibility: crate::ty::PropVisibility::Public,
            }
        })
        .collect();
    (converted, proto_inst)
}

pub(super) fn with_optional(store: &mut TypeStore, ty: TypeId, optional: bool) -> TypeId {
    if optional {
        store.union([ty, TypeStore::UNDEFINED])
    } else {
        ty
    }
}

pub(super) fn convert_fn_sig(store: &mut TypeStore, sig: &StdlibFnSig, depth: u8) -> FnSig {
    convert_fn_sig_subst(store, sig, depth, &[], None)
}

pub(super) fn convert_fn_sig_subst(
    store: &mut TypeStore,
    sig: &StdlibFnSig,
    depth: u8,
    tp_args: &[TypeId],
    self_ty: Option<TypeId>,
) -> FnSig {
    convert_fn_sig_inner(store, sig, depth, tp_args, self_ty, false)
}

fn convert_fn_sig_inner(
    store: &mut TypeStore,
    sig: &StdlibFnSig,
    depth: u8,
    tp_args: &[TypeId],
    self_ty: Option<TypeId>,
    is_nested_fn: bool,
) -> FnSig {
    let reg = StdlibRegistry::global();
    let mut params = Vec::with_capacity(sig.params.len());
    let mut rest_param = None;
    for p in &sig.params {
        let ty = if !is_nested_fn && matches!(p.ty, StdlibType::Any) {
            TypeStore::UNKNOWN
        } else if !is_nested_fn
            && p.is_rest
            && matches!(p.ty, StdlibType::Array(ref inner) if matches!(inner.as_ref(), StdlibType::Any))
        {
            store.array(TypeStore::UNKNOWN)
        } else {
            convert_stdlib_type_subst(store, &p.ty, depth + 1, tp_args, self_ty)
        };
        if p.is_rest {
            let elem = match store.get(ty).clone() {
                Ty::Array(e) => e,
                _ => ty,
            };
            rest_param = Some(elem);
        } else {
            params.push(ParamTy {
                name: reg.str_at(p.name).into(),
                ty,
                optional: p.optional,
            });
        }
    }
    let ret = convert_stdlib_type_subst(store, &sig.ret, depth + 1, tp_args, self_ty);
    let mut out = FnSig::simple(params, rest_param, ret);
    out.type_predicate = sig
        .type_predicate
        .as_ref()
        .map(|(idx, pred_ty, is_asserts)| {
            let mapped = pred_ty
                .as_deref()
                .map(|t| convert_stdlib_type_subst(store, t, depth + 1, tp_args, self_ty));
            (*idx, mapped, *is_asserts)
        });
    if !is_nested_fn {
        let tp_base = tp_args.len().min(32) as u8;
        let mut max_tp: Option<u8> = None;
        for p in &sig.params {
            scan_max_tp(&p.ty, tp_base, 0, &mut max_tp);
        }
        scan_max_tp(&sig.ret, tp_base, 0, &mut max_tp);
        if let Some((_, Some(pred_ty), _)) = &sig.type_predicate {
            scan_max_tp(pred_ty, tp_base, 0, &mut max_tp);
        }
        if let Some(m) = max_tp {
            out.tp_base = tp_base;
            out.tp_count = m.saturating_sub(tp_base).saturating_add(1);
        }
    }
    let resolve_errs = |store: &TypeStore, ids: &[u32]| -> Vec<TypeId> {
        let mut res = Vec::with_capacity(ids.len());
        for &id in ids {
            let name = reg.str_at(id);
            if let Some(nom) = store.stdlib_nominal_by_name(name)
                && let Some(inst) = store.nominal_instance_ty(nom)
            {
                res.push(inst);
            }
        }
        res
    };
    if !sig.throws.is_empty() {
        out.throws = resolve_errs(store, &sig.throws);
    }
    if !sig.ambient_throws.is_empty() {
        out.ambient_throws = resolve_errs(store, &sig.ambient_throws);
    }
    if !sig.rejects.is_empty() {
        out.rejects = resolve_errs(store, &sig.rejects);
    }
    out
}

fn scan_max_tp(ty: &StdlibType, tp_base: u8, depth: u8, out: &mut Option<u8>) {
    if depth > MAX_TYPE_DEPTH {
        return;
    }
    match ty {
        StdlibType::TypeParam(idx) => {
            if *idx >= tp_base && *idx < 32 {
                *out = Some(out.map_or(*idx, |prev| prev.max(*idx)));
            }
        }
        StdlibType::Array(inner)
        | StdlibType::Promise(inner)
        | StdlibType::IndexRecord(inner)
        | StdlibType::KeyOf(inner) => scan_max_tp(inner, tp_base, depth + 1, out),
        StdlibType::Map(k, v) => {
            scan_max_tp(k, tp_base, depth + 1, out);
            scan_max_tp(v, tp_base, depth + 1, out);
        }
        StdlibType::Set(v) => scan_max_tp(v, tp_base, depth + 1, out),
        StdlibType::Tuple(items) | StdlibType::Union(items) => {
            for t in items {
                scan_max_tp(t, tp_base, depth + 1, out);
            }
        }
        StdlibType::NamedArgs(_, args) => {
            for a in args {
                scan_max_tp(a, tp_base, depth + 1, out);
            }
        }
        StdlibType::Object(props) => {
            for p in props {
                scan_max_tp(&p.ty, tp_base, depth + 1, out);
            }
        }
        StdlibType::CtorObject {
            props,
            call_sigs,
            ctor_sigs,
        } => {
            for p in props {
                scan_max_tp(&p.ty, tp_base, depth + 1, out);
            }
            for s in call_sigs.iter().chain(ctor_sigs.iter()) {
                for p in &s.params {
                    scan_max_tp(&p.ty, tp_base, depth + 1, out);
                }
                scan_max_tp(&s.ret, tp_base, depth + 1, out);
            }
        }
        StdlibType::Fn(s) => {
            for p in &s.params {
                scan_max_tp(&p.ty, tp_base, depth + 1, out);
            }
            scan_max_tp(&s.ret, tp_base, depth + 1, out);
        }
        StdlibType::Overloaded(sigs) => {
            for s in sigs {
                for p in &s.params {
                    scan_max_tp(&p.ty, tp_base, depth + 1, out);
                }
                scan_max_tp(&s.ret, tp_base, depth + 1, out);
            }
        }
        _ => {}
    }
}

pub(crate) fn convert_stdlib_type(store: &mut TypeStore, ty: &StdlibType, depth: u8) -> TypeId {
    convert_stdlib_type_subst(store, ty, depth, &[], None)
}

pub(super) fn pad_iface_tp_args(
    store: &mut TypeStore,
    iface: &lyze_stdlib::model::StdlibInterface,
    args: &[TypeId],
    depth: u8,
    self_ty: Option<TypeId>,
) -> Vec<TypeId> {
    let target = iface.type_param_count as usize;
    if args.len() >= target {
        return args.to_vec();
    }
    let mut full = Vec::with_capacity(target);
    full.extend_from_slice(args);
    for i in args.len()..target {
        let def_ty = match iface.type_param_defaults.get(i) {
            Some(dt) if !matches!(dt, StdlibType::Any) => {
                convert_stdlib_type_subst(store, dt, depth + 1, &[], self_ty)
            }
            _ => TypeStore::DYNAMIC_UNRESOLVED,
        };
        full.push(def_ty);
    }
    full
}

pub(super) fn convert_stdlib_type_with_self(
    store: &mut TypeStore,
    ty: &StdlibType,
    depth: u8,
    self_ty: Option<TypeId>,
) -> TypeId {
    convert_stdlib_type_subst(store, ty, depth, &[], self_ty)
}

pub(super) fn convert_stdlib_type_subst(
    store: &mut TypeStore,
    ty: &StdlibType,
    depth: u8,
    tp_args: &[TypeId],
    self_ty: Option<TypeId>,
) -> TypeId {
    if depth > MAX_TYPE_DEPTH {
        return TypeStore::DYNAMIC_UNRESOLVED;
    }
    let reg = StdlibRegistry::global();
    match ty {
        StdlibType::String => TypeStore::STRING,
        StdlibType::Number => TypeStore::NUMBER,
        StdlibType::Boolean => TypeStore::BOOLEAN,
        StdlibType::BigInt => TypeStore::BIGINT,
        StdlibType::Symbol => TypeStore::SYMBOL,
        StdlibType::Any => TypeStore::DYNAMIC_UNRESOLVED,
        StdlibType::Unknown => TypeStore::UNKNOWN,
        StdlibType::Void => TypeStore::VOID,
        StdlibType::Never => TypeStore::NEVER,
        StdlibType::Null => TypeStore::NULL,
        StdlibType::Undefined => TypeStore::UNDEFINED,
        StdlibType::This => self_ty.unwrap_or(TypeStore::UNKNOWN),
        StdlibType::StringLit(id) => store.string_lit(reg.str_at(*id)),
        StdlibType::NumberLit(bits) => store.number_lit(*bits),
        StdlibType::BoolLit(b) => store.bool_lit(*b),
        StdlibType::Array(inner) => {
            let elem = convert_stdlib_type_subst(store, inner, depth + 1, tp_args, self_ty);
            store.array(elem)
        }
        StdlibType::Tuple(items) => {
            let converted: Vec<TypeId> = items
                .iter()
                .map(|t| convert_stdlib_type_subst(store, t, depth + 1, tp_args, self_ty))
                .collect();
            store.intern(Ty::Tuple(converted))
        }
        StdlibType::Promise(inner) => {
            let elem = convert_stdlib_type_subst(store, inner, depth + 1, tp_args, self_ty);
            store.promise(elem)
        }
        StdlibType::Map(k, v) => {
            let kt = convert_stdlib_type_subst(store, k, depth + 1, tp_args, self_ty);
            let vt = convert_stdlib_type_subst(store, v, depth + 1, tp_args, self_ty);
            store.intern(Ty::Map(kt, vt))
        }
        StdlibType::Set(v) => {
            let vt = convert_stdlib_type_subst(store, v, depth + 1, tp_args, self_ty);
            store.intern(Ty::Set(vt))
        }
        StdlibType::Union(items) => {
            let converted: Vec<TypeId> = items
                .iter()
                .map(|t| convert_stdlib_type_subst(store, t, depth + 1, tp_args, self_ty))
                .collect();
            store.union(converted)
        }
        StdlibType::Fn(sig) => {
            let converted = convert_fn_sig_inner(store, sig, depth + 1, tp_args, self_ty, true);
            store.function(converted)
        }
        StdlibType::Overloaded(sigs) => {
            let converted: Vec<FnSig> = sigs
                .iter()
                .map(|s| convert_fn_sig_subst(store, s, depth + 1, tp_args, self_ty))
                .collect();
            match converted.len() {
                0 => TypeStore::DYNAMIC_UNRESOLVED,
                1 => {
                    let sig = converted.into_iter().next().unwrap_or_else(|| {
                        FnSig::simple(Vec::new(), None, TypeStore::DYNAMIC_UNRESOLVED)
                    });
                    store.function(sig)
                }
                _ => store.overloaded(converted),
            }
        }
        StdlibType::Object(props) => {
            let (converted, proto_inst) =
                convert_props_with_proto(store, props, depth + 1, tp_args, None);
            if let Some(inst) = proto_inst {
                let ctor_sig = FnSig::simple(Vec::new(), Some(TypeStore::UNKNOWN), inst);
                store.callable(CallableTy {
                    call_sigs: Vec::new(),
                    ctor_sigs: vec![ctor_sig],
                    is_abstract_ctor: false,
                    static_props: converted,
                    prototype_ty: Some(inst),
                    nominal: None,
                    open: false,
                })
            } else {
                store.object(converted)
            }
        }
        StdlibType::CtorObject {
            props,
            call_sigs,
            ctor_sigs,
        } => {
            let (converted, mut proto_inst) =
                convert_props_with_proto(store, props, depth + 1, tp_args, None);
            let converted_calls: Vec<FnSig> = call_sigs
                .iter()
                .map(|cs| convert_fn_sig_subst(store, cs, depth + 1, tp_args, self_ty))
                .collect();
            let converted_ctors: Vec<FnSig> = ctor_sigs
                .iter()
                .map(|cs| convert_fn_sig_subst(store, cs, depth + 1, tp_args, self_ty))
                .collect();
            if proto_inst.is_none()
                && let Some(first) = converted_ctors.first()
            {
                proto_inst = Some(first.ret);
            }
            store.callable(CallableTy {
                call_sigs: converted_calls,
                ctor_sigs: converted_ctors,
                is_abstract_ctor: false,
                static_props: converted,
                prototype_ty: proto_inst,
                nominal: None,
                open: false,
            })
        }
        StdlibType::IndexRecord(val) => {
            let vt = convert_stdlib_type_subst(store, val, depth + 1, tp_args, self_ty);
            store.object_full(Vec::new(), Some(vt), None)
        }
        StdlibType::KeyOf(inner) => {
            if let StdlibType::Named(id) = inner.as_ref() {
                let name = reg.str_at(*id);
                let members = reg.collect_interface_members(name);
                if !members.is_empty() && members.len() <= 64 {
                    let keys: Vec<TypeId> = members
                        .into_iter()
                        .map(|m| store.string_lit(reg.str_at(m.name)))
                        .collect();
                    return store.union(keys);
                }
            }
            store.union([TypeStore::STRING, TypeStore::NUMBER, TypeStore::SYMBOL])
        }
        StdlibType::Named(id) => convert_named(store, reg.str_at(*id), &[], depth, self_ty),
        StdlibType::NamedArgs(id, args) => {
            let converted_args: Vec<TypeId> = args
                .iter()
                .map(|a| convert_stdlib_type_subst(store, a, depth + 1, tp_args, self_ty))
                .collect();
            convert_named(store, reg.str_at(*id), &converted_args, depth, self_ty)
        }
        StdlibType::TypeParam(idx) => {
            if let Some(&mapped) = tp_args.get(*idx as usize) {
                mapped
            } else if *idx < 32 {
                store.intern(Ty::TypeParam(*idx))
            } else {
                TypeStore::DYNAMIC_UNRESOLVED
            }
        }
    }
}

fn is_typed_array_like(name: &str) -> bool {
    matches!(
        name,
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
            | "ArrayBuffer"
            | "ArrayBufferView"
            | "SharedArrayBuffer"
            | "DataView"
    )
}

fn convert_named(
    store: &mut TypeStore,
    name: &str,
    args: &[TypeId],
    depth: u8,
    self_ty: Option<TypeId>,
) -> TypeId {
    if matches!(
        name,
        "Iterable"
            | "AsyncIterable"
            | "IterableIterator"
            | "AsyncIterableIterator"
            | "IteratorObject"
            | "AsyncIteratorObject"
            | "Generator"
            | "AsyncGenerator"
            | "Iterator"
            | "ArrayLike"
    ) {
        let elem = args.first().copied().unwrap_or(TypeStore::UNKNOWN);
        return match name {
            "Iterable" => store.make_iterable(elem),
            "AsyncIterable" => store.make_async_iterable(elem),
            "Iterator" => store.make_iterator(elem),
            "IterableIterator" | "IteratorObject" | "Generator" => {
                store.make_iterable_iterator(elem)
            }
            "AsyncIterableIterator" | "AsyncIteratorObject" | "AsyncGenerator" => {
                store.make_async_iterable_iterator(elem)
            }
            "ArrayLike" => {
                let len_ty = store.refined_number(NumDomain::non_negative_int());
                store.object_with_init(
                    vec![PropTy {
                        name: "length".into(),
                        ty: len_ty,
                        optional: false,
                        readonly: true,
                        visibility: crate::ty::PropVisibility::Public,
                    }],
                    None,
                    Some(elem),
                    None,
                    Vec::new(),
                    false,
                )
            }
            _ => TypeStore::UNKNOWN,
        };
    }
    if is_typed_array_like(name) {
        return ensure_stdlib_nominal(store, name);
    }
    let reg = StdlibRegistry::global();
    if !args.is_empty()
        && let Some(iface) = reg.lookup_interface(name)
        && iface.type_param_count > 0
        && depth < MAX_TYPE_DEPTH
    {
        if name == "NodeListOf" {
            let elem = args[0];
            let for_each_cb = store.function(FnSig::simple(
                vec![
                    ParamTy {
                        name: "value".into(),
                        ty: elem,
                        optional: false,
                    },
                    ParamTy {
                        name: "key".into(),
                        ty: TypeStore::NUMBER,
                        optional: false,
                    },
                    ParamTy {
                        name: "parent".into(),
                        ty: TypeStore::UNKNOWN,
                        optional: false,
                    },
                ],
                None,
                TypeStore::VOID,
            ));
            let elem_or_null = store.union([elem, TypeStore::NULL]);
            let item_fn = store.function(FnSig::simple(
                vec![ParamTy {
                    name: "index".into(),
                    ty: TypeStore::NUMBER,
                    optional: false,
                }],
                None,
                elem_or_null,
            ));
            let for_each_fn = store.function(FnSig::simple(
                vec![
                    ParamTy {
                        name: "callbackfn".into(),
                        ty: for_each_cb,
                        optional: false,
                    },
                    ParamTy {
                        name: "thisArg".into(),
                        ty: TypeStore::UNKNOWN,
                        optional: true,
                    },
                ],
                None,
                TypeStore::VOID,
            ));
            let props = vec![
                PropTy {
                    name: "length".into(),
                    ty: store.refined_number(NumDomain::non_negative_int()),
                    optional: false,
                    readonly: true,
                    visibility: crate::ty::PropVisibility::Public,
                },
                PropTy {
                    name: "item".into(),
                    ty: item_fn,
                    optional: false,
                    readonly: false,
                    visibility: crate::ty::PropVisibility::Public,
                },
                PropTy {
                    name: "forEach".into(),
                    ty: for_each_fn,
                    optional: false,
                    readonly: false,
                    visibility: crate::ty::PropVisibility::Public,
                },
            ];
            let _ = ensure_stdlib_nominal(store, name);
            let nom = store.stdlib_nominal_by_name(name);
            return store.object_with_init(props, None, Some(elem), nom, Vec::new(), false);
        }
        let full_args = pad_iface_tp_args(store, iface, args, depth, self_ty);
        let mut props = Vec::with_capacity(iface.members.len());
        for m in &iface.members {
            let m_name = reg.str_at(m.name);
            let base_ty = convert_stdlib_type_subst(store, &m.ty, depth + 1, &full_args, self_ty);
            props.push(PropTy {
                name: m_name.into(),
                ty: with_optional(store, base_ty, m.optional),
                optional: m.optional,
                readonly: m.readonly,
                visibility: crate::ty::PropVisibility::Public,
            });
        }
        let str_idx = iface
            .string_index_sig
            .as_ref()
            .map(|t| convert_stdlib_type_subst(store, t, depth + 1, &full_args, self_ty));
        let num_idx = iface
            .number_index_sig
            .as_ref()
            .map(|t| convert_stdlib_type_subst(store, t, depth + 1, &full_args, self_ty));
        let is_open = matches!(iface.string_index_sig, Some(StdlibType::Any));
        let is_nominal_iface = !iface.ctor_sigs.is_empty()
            || iface
                .members
                .iter()
                .any(|m| matches!(m.ty, StdlibType::Fn(_) | StdlibType::Overloaded(_)));
        let nom = if is_nominal_iface {
            let _ = ensure_stdlib_nominal(store, name);
            store.stdlib_nominal_by_name(name)
        } else {
            None
        };
        return store.object_with_init(props, str_idx, num_idx, nom, Vec::new(), is_open);
    }
    if let Some(nom) = store.stdlib_nominal_by_name(name)
        && let Some(inst) = store.nominal_instance_ty(nom)
    {
        return inst;
    }
    if reg.lookup_interface(name).is_some() {
        return ensure_stdlib_nominal(store, name);
    }
    if let Some(alias) = reg.lookup_alias(name) {
        if args.is_empty() && stdlib_type_mentions_name(&alias.ty, reg, name, 0) {
            let nom = store
                .stdlib_nominal_by_name(name)
                .unwrap_or_else(|| store.new_stdlib_nominal(name, None));
            let placeholder = store.object_full(Vec::new(), None, Some(nom));
            store.set_nominal_instance_ty(nom, placeholder);
            let converted = convert_stdlib_type_subst(store, &alias.ty, depth + 1, args, self_ty);
            store.set_nominal_instance_ty(nom, converted);
            return converted;
        }
        return convert_stdlib_type_subst(store, &alias.ty, depth + 1, args, self_ty);
    }
    TypeStore::DYNAMIC_UNRESOLVED
}

fn stdlib_type_mentions_name(
    ty: &StdlibType,
    reg: &StdlibRegistry,
    target: &str,
    depth: u8,
) -> bool {
    if depth > 6 {
        return false;
    }
    match ty {
        StdlibType::Named(id) => reg.str_at(*id) == target,
        StdlibType::NamedArgs(id, args) => {
            reg.str_at(*id) == target
                || args
                    .iter()
                    .any(|a| stdlib_type_mentions_name(a, reg, target, depth + 1))
        }
        StdlibType::Array(inner)
        | StdlibType::Promise(inner)
        | StdlibType::IndexRecord(inner)
        | StdlibType::KeyOf(inner)
        | StdlibType::Set(inner) => stdlib_type_mentions_name(inner, reg, target, depth + 1),
        StdlibType::Map(k, v) => {
            stdlib_type_mentions_name(k, reg, target, depth + 1)
                || stdlib_type_mentions_name(v, reg, target, depth + 1)
        }
        StdlibType::Tuple(items) | StdlibType::Union(items) => items
            .iter()
            .any(|t| stdlib_type_mentions_name(t, reg, target, depth + 1)),
        _ => false,
    }
}
