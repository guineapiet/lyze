use std::collections::HashSet;

use lyze_stdlib::StdlibRegistry;
use lyze_stdlib::model::{StdlibFnSig, StdlibType};

use crate::builtins::EnvKind;
use crate::domain::NumDomain;
use crate::ty::{CallableTy, FnSig, NominalId, ParamTy, PropTy, Ty, TypeId, TypeStore};

const MAX_NOMINAL_DEPTH: u8 = 16;
const MAX_TYPE_DEPTH: u8 = 6;

pub(crate) fn ensure_stdlib_nominal(store: &mut TypeStore, iface_name: &str) -> TypeId {
    let mut visited = HashSet::new();
    ensure_stdlib_nominal_inner(store, iface_name, 0, &mut visited)
}

fn ensure_stdlib_nominal_inner(
    store: &mut TypeStore,
    iface_name: &str,
    depth: u8,
    visited: &mut HashSet<Box<str>>,
) -> TypeId {
    if let Some(nom) = store.stdlib_nominal_by_name(iface_name) {
        if let Some(inst) = store.nominal_instance_ty(nom) {
            return inst;
        }
        let inst = if iface_name == "Function" {
            make_function_instance(store, nom)
        } else {
            store.object_full(Vec::new(), None, Some(nom))
        };
        store.set_nominal_instance_ty(nom, inst);
        return inst;
    }

    if depth >= MAX_NOMINAL_DEPTH || !visited.insert(iface_name.into()) {
        return TypeStore::DYNAMIC_UNRESOLVED;
    }

    let reg = StdlibRegistry::global();
    let parent_nom: Option<NominalId> = reg.lookup_interface(iface_name).and_then(|iface| {
        let &parent_id = iface.extends.first()?;
        let parent_name = reg.str_at(parent_id);
        let _ = ensure_stdlib_nominal_inner(store, parent_name, depth + 1, visited);
        store.stdlib_nominal_by_name(parent_name)
    });

    if let Some(nom) = store.stdlib_nominal_by_name(iface_name)
        && let Some(inst) = store.nominal_instance_ty(nom)
    {
        return inst;
    }

    if iface_name == "Function" {
        let nom = store.new_stdlib_nominal("Function", parent_nom);
        let inst = make_function_instance(store, nom);
        store.set_nominal_instance_ty(nom, inst);
        return inst;
    }

    let iface = reg.lookup_interface(iface_name);
    let first_ctor = iface.and_then(|i| i.ctor_sigs.first().cloned());
    let is_callable_only = iface
        .is_some_and(|i| i.ctor_sigs.is_empty() && i.members.is_empty() && !i.call_sigs.is_empty());
    if is_callable_only && let Some(i) = iface {
        let sigs: Vec<FnSig> = i
            .call_sigs
            .iter()
            .map(|s| convert_fn_sig(store, s, depth + 1))
            .collect();
        let fn_ty = match sigs.len() {
            1 => {
                let sig = sigs.into_iter().next().unwrap_or_else(|| {
                    FnSig::simple(Vec::new(), None, TypeStore::DYNAMIC_UNRESOLVED)
                });
                store.function(sig)
            }
            _ => store.overloaded(sigs),
        };
        return fn_ty;
    }
    let nom = store.new_stdlib_nominal(iface_name, parent_nom);
    let number_index = match iface_name {
        "Int8Array" | "Uint8Array" | "Uint8ClampedArray" | "Int16Array" | "Uint16Array"
        | "Int32Array" | "Uint32Array" | "Float16Array" | "Float32Array" | "Float64Array" => {
            Some(TypeStore::NUMBER)
        }
        "BigInt64Array" | "BigUint64Array" => Some(TypeStore::BIGINT),
        _ => None,
    };
    let placeholder =
        store.object_with_init(Vec::new(), None, number_index, Some(nom), Vec::new(), false);
    store.set_nominal_instance_ty(nom, placeholder);
    if let Some(ctor) = first_ctor {
        let converted = convert_fn_sig(store, &ctor, 0);
        let inst = store.callable(CallableTy {
            call_sigs: Vec::new(),
            ctor_sigs: vec![converted],
            is_abstract_ctor: false,
            static_props: Vec::new(),
            prototype_ty: Some(placeholder),
            nominal: Some(nom),
            open: false,
        });
        store.set_nominal_instance_ty(nom, inst);
        inst
    } else {
        placeholder
    }
}

fn make_function_instance(store: &mut TypeStore, nom: NominalId) -> TypeId {
    let any_sig = FnSig::simple(Vec::new(), Some(TypeStore::ANY), TypeStore::ANY);
    store.callable(CallableTy {
        call_sigs: vec![any_sig.clone()],
        ctor_sigs: vec![any_sig],
        is_abstract_ctor: false,
        static_props: Vec::new(),
        prototype_ty: None,
        nominal: Some(nom),
        open: false,
    })
}

fn convert_fn_sig(store: &mut TypeStore, sig: &StdlibFnSig, depth: u8) -> FnSig {
    let reg = StdlibRegistry::global();
    let mut params = Vec::with_capacity(sig.params.len());
    let mut rest_param = None;
    for p in &sig.params {
        let ty = convert_stdlib_type(store, &p.ty, depth + 1);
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
    let ret = convert_stdlib_type(store, &sig.ret, depth + 1);
    FnSig::simple(params, rest_param, ret)
}

pub(crate) fn convert_stdlib_type(store: &mut TypeStore, ty: &StdlibType, depth: u8) -> TypeId {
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
        StdlibType::Any => TypeStore::ANY,
        StdlibType::Unknown => TypeStore::UNKNOWN,
        StdlibType::Void => TypeStore::VOID,
        StdlibType::Never => TypeStore::NEVER,
        StdlibType::Null => TypeStore::NULL,
        StdlibType::Undefined => TypeStore::UNDEFINED,
        StdlibType::This => TypeStore::ANY,
        StdlibType::StringLit(id) => store.string_lit(reg.str_at(*id)),
        StdlibType::NumberLit(bits) => store.number_lit(*bits),
        StdlibType::BoolLit(b) => store.bool_lit(*b),
        StdlibType::Array(inner) => {
            let elem = convert_stdlib_type(store, inner, depth + 1);
            store.array(elem)
        }
        StdlibType::Tuple(items) => {
            let converted: Vec<TypeId> = items
                .iter()
                .map(|t| convert_stdlib_type(store, t, depth + 1))
                .collect();
            store.intern(Ty::Tuple(converted))
        }
        StdlibType::Promise(inner) => {
            let elem = convert_stdlib_type(store, inner, depth + 1);
            store.promise(elem)
        }
        StdlibType::Map(k, v) => {
            let kt = convert_stdlib_type(store, k, depth + 1);
            let vt = convert_stdlib_type(store, v, depth + 1);
            store.intern(Ty::Map(kt, vt))
        }
        StdlibType::Set(v) => {
            let vt = convert_stdlib_type(store, v, depth + 1);
            store.intern(Ty::Set(vt))
        }
        StdlibType::Union(items) => {
            let converted: Vec<TypeId> = items
                .iter()
                .map(|t| convert_stdlib_type(store, t, depth + 1))
                .collect();
            store.union(converted)
        }
        StdlibType::Fn(sig) => {
            let converted = convert_fn_sig(store, sig, depth + 1);
            store.function(converted)
        }
        StdlibType::Overloaded(sigs) => {
            let converted: Vec<FnSig> = sigs
                .iter()
                .map(|s| convert_fn_sig(store, s, depth + 1))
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
            let mut proto_inst = None;
            let converted: Vec<PropTy> = props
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
                    PropTy {
                        name: prop_name.into(),
                        ty: convert_stdlib_type(store, &p.ty, depth + 1),
                        optional: p.optional,
                        readonly: p.readonly,
                        visibility: crate::ty::PropVisibility::Public,
                    }
                })
                .collect();
            if let Some(inst) = proto_inst {
                let ctor_sig = FnSig::simple(Vec::new(), Some(TypeStore::ANY), inst);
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
        StdlibType::CtorObject { props, ctor_sigs } => {
            let mut proto_inst = None;
            let converted: Vec<PropTy> = props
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
                    PropTy {
                        name: prop_name.into(),
                        ty: convert_stdlib_type(store, &p.ty, depth + 1),
                        optional: p.optional,
                        readonly: p.readonly,
                        visibility: crate::ty::PropVisibility::Public,
                    }
                })
                .collect();
            let converted_ctors: Vec<FnSig> = ctor_sigs
                .iter()
                .map(|cs| convert_fn_sig(store, cs, depth + 1))
                .collect();
            if proto_inst.is_none()
                && let Some(first) = converted_ctors.first()
            {
                proto_inst = Some(first.ret);
            }
            store.callable(CallableTy {
                call_sigs: Vec::new(),
                ctor_sigs: converted_ctors,
                is_abstract_ctor: false,
                static_props: converted,
                prototype_ty: proto_inst,
                nominal: None,
                open: false,
            })
        }
        StdlibType::IndexRecord(val) => {
            let vt = convert_stdlib_type(store, val, depth + 1);
            store.object_full(Vec::new(), Some(vt), None)
        }
        StdlibType::Named(id) => {
            let name = reg.str_at(*id);
            if matches!(
                name,
                "Iterable"
                    | "AsyncIterable"
                    | "IterableIterator"
                    | "AsyncIterableIterator"
                    | "ArrayLike"
            ) {
                return TypeStore::ANY;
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
                return convert_stdlib_type(store, &alias.ty, depth + 1);
            }
            TypeStore::DYNAMIC_UNRESOLVED
        }
        StdlibType::TypeParam(idx) => store.intern(Ty::TypeParam(*idx)),
    }
}

pub(crate) fn resolve_stdlib_type_name(store: &mut TypeStore, name: &str) -> Option<TypeId> {
    if let Some(nom) = store.stdlib_nominal_by_name(name)
        && let Some(inst) = store.nominal_instance_ty(nom)
    {
        return Some(inst);
    }
    let reg = StdlibRegistry::global();
    if reg.lookup_interface(name).is_some() {
        return Some(ensure_stdlib_nominal(store, name));
    }
    if let Some(alias) = reg.lookup_alias(name) {
        return Some(convert_stdlib_type(store, &alias.ty, 0));
    }
    None
}

pub(crate) fn materialize_stdlib_global(
    store: &mut TypeStore,
    name: &str,
    env: EnvKind,
) -> Option<(TypeId, Option<TypeId>)> {
    let include_dom = !matches!(env, EnvKind::NodeCjs);
    let reg = StdlibRegistry::global();
    let g = reg.lookup_global(name, include_dom)?;
    let mut ctor_instance = g
        .ctor_instance
        .map(|id| ensure_stdlib_nominal(store, reg.str_at(id)));

    let ty = match &g.ty {
        StdlibType::Named(iface_id) => {
            let iface_name = reg.str_at(*iface_id);
            if let Some(iface) = reg.lookup_interface(iface_name) {
                let _ = ensure_stdlib_nominal(store, iface_name);
                let nom = store.stdlib_nominal_by_name(iface_name);
                let ctor_sigs: Vec<FnSig> = iface
                    .ctor_sigs
                    .iter()
                    .map(|cs| {
                        let mut ctor_sig = convert_fn_sig(store, cs, 0);
                        if matches!(store.get(ctor_sig.ret), Ty::Unknown)
                            && let Some(inst) = ctor_instance
                        {
                            ctor_sig.ret = inst;
                        }
                        ctor_sig
                    })
                    .collect();
                let call_sigs: Vec<FnSig> = iface
                    .call_sigs
                    .iter()
                    .map(|s| convert_fn_sig(store, s, 0))
                    .collect();
                if !ctor_sigs.is_empty() || !call_sigs.is_empty() {
                    store.callable(CallableTy {
                        call_sigs,
                        ctor_sigs,
                        is_abstract_ctor: false,
                        static_props: Vec::new(),
                        prototype_ty: ctor_instance,
                        nominal: nom,
                        open: false,
                    })
                } else {
                    ensure_stdlib_nominal(store, iface_name)
                }
            } else {
                convert_stdlib_type(store, &g.ty, 0)
            }
        }
        StdlibType::CtorObject { props, ctor_sigs } => {
            let mut proto_inst = ctor_instance;
            let converted: Vec<PropTy> = props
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
                    PropTy {
                        name: prop_name.into(),
                        ty: convert_stdlib_type(store, &p.ty, 1),
                        optional: p.optional,
                        readonly: p.readonly,
                        visibility: crate::ty::PropVisibility::Public,
                    }
                })
                .collect();
            let converted_ctors: Vec<FnSig> = ctor_sigs
                .iter()
                .map(|cs| convert_fn_sig(store, cs, 0))
                .collect();
            if proto_inst.is_none()
                && let Some(first) = converted_ctors.first()
            {
                proto_inst = Some(first.ret);
            }
            if let Some(inst) = proto_inst {
                ctor_instance = Some(inst);
            }
            let ctor_name = format!("{name}Constructor");
            let nom = store
                .stdlib_nominal_by_name(&ctor_name)
                .unwrap_or_else(|| store.new_stdlib_nominal(ctor_name, None));
            let ty = store.callable(CallableTy {
                call_sigs: Vec::new(),
                ctor_sigs: converted_ctors,
                is_abstract_ctor: false,
                static_props: converted,
                prototype_ty: proto_inst,
                nominal: Some(nom),
                open: false,
            });
            store.set_nominal_instance_ty(nom, ty);
            ty
        }
        StdlibType::Object(props) => {
            let mut proto_inst = ctor_instance;
            let converted: Vec<PropTy> = props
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
                    PropTy {
                        name: prop_name.into(),
                        ty: convert_stdlib_type(store, &p.ty, 1),
                        optional: p.optional,
                        readonly: p.readonly,
                        visibility: crate::ty::PropVisibility::Public,
                    }
                })
                .collect();
            if let Some(inst) = proto_inst {
                ctor_instance = Some(inst);
                let ctor_name = format!("{name}Constructor");
                let nom = store
                    .stdlib_nominal_by_name(&ctor_name)
                    .unwrap_or_else(|| store.new_stdlib_nominal(ctor_name, None));
                let ctor_sig = FnSig::simple(Vec::new(), Some(TypeStore::ANY), inst);
                let ty = store.callable(CallableTy {
                    call_sigs: Vec::new(),
                    ctor_sigs: vec![ctor_sig],
                    is_abstract_ctor: false,
                    static_props: converted,
                    prototype_ty: Some(inst),
                    nominal: Some(nom),
                    open: false,
                });
                store.set_nominal_instance_ty(nom, ty);
                ty
            } else {
                store.object(converted)
            }
        }
        other => convert_stdlib_type(store, other, 0),
    };

    let ty = crate::builtins::exceptions::apply_global_effects(store, name, ty);
    Some((ty, ctor_instance))
}

pub(crate) fn materialize_stdlib_member(
    store: &mut TypeStore,
    iface_name: &str,
    prop: &str,
) -> Option<TypeId> {
    let reg = StdlibRegistry::global();
    if let Some(member) = reg.lookup_member(iface_name, prop) {
        if let StdlibType::Overloaded(sigs) = &member.ty
            && let Some(first) = sigs.first()
            && first.params.is_empty()
            && member
                .def
                .and_then(|d| reg.def_text(d))
                .is_some_and(|t| t.trim_start().starts_with("get "))
        {
            return Some(convert_stdlib_type(store, &first.ret, 0));
        }
        let ty = if matches!(prop, "length" | "size") && matches!(member.ty, StdlibType::Number) {
            store.refined_number(NumDomain::non_negative_int())
        } else {
            convert_stdlib_type(store, &member.ty, 0)
        };
        return Some(crate::builtins::exceptions::apply_member_effects(
            store, iface_name, prop, ty,
        ));
    }
    if let Some(base) = iface_name.strip_suffix("Constructor")
        && let Some((m_ty, _, _)) = reg.lookup_global_static_member(base, prop, true)
    {
        let ty = if matches!(prop, "length" | "size") && matches!(m_ty, StdlibType::Number) {
            store.refined_number(NumDomain::non_negative_int())
        } else {
            convert_stdlib_type(store, m_ty, 0)
        };
        return Some(crate::builtins::exceptions::apply_member_effects(
            store, base, prop, ty,
        ));
    }
    None
}

pub(crate) fn tag_name_element_type(store: &mut TypeStore, tag: &str) -> Option<TypeId> {
    let reg = StdlibRegistry::global();
    let member = reg.lookup_member("HTMLElementTagNameMap", tag)?;
    match member.ty {
        StdlibType::Named(id) => Some(ensure_stdlib_nominal(store, reg.str_at(id))),
        _ => None,
    }
}

pub(crate) fn collect_stdlib_properties(
    store: &mut TypeStore,
    iface_name: &str,
) -> Vec<(Box<str>, TypeId)> {
    let reg = StdlibRegistry::global();
    let mut out: Vec<(Box<str>, TypeId)> = reg
        .collect_interface_members(iface_name)
        .into_iter()
        .map(|m| {
            let name = reg.str_at(m.name);
            let ty = if matches!(name, "length" | "size") && matches!(m.ty, StdlibType::Number) {
                store.refined_number(NumDomain::non_negative_int())
            } else {
                convert_stdlib_type(store, &m.ty, 0)
            };
            (name.into(), ty)
        })
        .collect();
    if let Some(base) = iface_name.strip_suffix("Constructor") {
        for (name_id, m_ty, _) in reg.collect_global_static_members(base, true) {
            let name = reg.str_at(name_id);
            let ty = if matches!(name, "length" | "size") && matches!(m_ty, StdlibType::Number) {
                store.refined_number(NumDomain::non_negative_int())
            } else {
                convert_stdlib_type(store, m_ty, 0)
            };
            out.push((name.into(), ty));
        }
    }
    out
}
