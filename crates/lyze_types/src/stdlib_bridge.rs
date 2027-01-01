use std::collections::HashSet;

use lyze_stdlib::StdlibRegistry;
use lyze_stdlib::model::StdlibType;

use crate::builtins::EnvKind;
use crate::domain::NumDomain;
pub(crate) use crate::stdlib_bridge_convert::convert_stdlib_type;
use crate::stdlib_bridge_convert::{
    convert_fn_sig, convert_props_with_proto, convert_stdlib_type_subst,
    convert_stdlib_type_with_self, pad_iface_tp_args, with_optional,
};
use crate::ty::{CallableTy, FnSig, NominalId, Ty, TypeId, TypeStore};

const MAX_NOMINAL_DEPTH: u8 = 16;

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
    let number_index = crate::ty::typed_array_elem_ty_for_name(store, iface_name).or_else(|| {
        iface
            .and_then(|i| i.number_index_sig.as_ref())
            .map(|idx_ty| convert_stdlib_type(store, idx_ty, depth + 1))
    });
    let string_index = iface
        .and_then(|i| i.string_index_sig.as_ref())
        .map(|idx_ty| convert_stdlib_type(store, idx_ty, depth + 1));
    let is_open = iface_name == "Window"
        || iface.is_some_and(|i| matches!(i.string_index_sig, Some(StdlibType::Any)));
    let placeholder = store.object_with_init(
        Vec::new(),
        string_index,
        number_index,
        Some(nom),
        Vec::new(),
        is_open,
    );
    store.set_nominal_instance_ty(nom, placeholder);
    if let Some(ctor) = first_ctor {
        let converted = convert_fn_sig(store, &ctor, 0);
        store.callable(CallableTy {
            call_sigs: Vec::new(),
            ctor_sigs: vec![converted],
            is_abstract_ctor: false,
            static_props: Vec::new(),
            prototype_ty: Some(placeholder),
            nominal: Some(nom),
            open: false,
        })
    } else {
        placeholder
    }
}

fn make_function_instance(store: &mut TypeStore, nom: NominalId) -> TypeId {
    let any_sig = FnSig::simple(
        Vec::new(),
        Some(TypeStore::DYNAMIC_UNRESOLVED),
        TypeStore::DYNAMIC_UNRESOLVED,
    );
    store.callable(CallableTy {
        call_sigs: vec![any_sig.clone()],
        ctor_sigs: vec![any_sig],
        is_abstract_ctor: false,
        static_props: Vec::new(),
        prototype_ty: None,
        nominal: Some(nom),
        open: !store.is_strict_mode(),
    })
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
    let include_dom = env.include_dom();
    let include_node = env.include_node();
    let include_node_cjs = env.include_node_cjs();
    let reg = StdlibRegistry::global();
    let g = reg.lookup_global_for_packs(name, include_dom, include_node, include_node_cjs)?;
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
        StdlibType::CtorObject {
            props,
            call_sigs,
            ctor_sigs,
        } => {
            let (converted, mut proto_inst) =
                convert_props_with_proto(store, props, 1, &[], ctor_instance);
            let converted_calls: Vec<FnSig> = call_sigs
                .iter()
                .map(|cs| convert_fn_sig(store, cs, 0))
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
                call_sigs: converted_calls,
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
            let (converted, proto_inst) =
                convert_props_with_proto(store, props, 1, &[], ctor_instance);
            if let Some(inst) = proto_inst {
                ctor_instance = Some(inst);
                let ctor_name = format!("{name}Constructor");
                let nom = store
                    .stdlib_nominal_by_name(&ctor_name)
                    .unwrap_or_else(|| store.new_stdlib_nominal(ctor_name, None));
                let ctor_sig = FnSig::simple(Vec::new(), Some(TypeStore::UNKNOWN), inst);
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
    let self_ty = store
        .stdlib_nominal_by_name(iface_name)
        .and_then(|n| store.nominal_instance_ty(n));
    let tp_args = reg
        .lookup_interface(iface_name)
        .filter(|i| i.type_param_count > 0)
        .map(|i| pad_iface_tp_args(store, i, &[], 0, self_ty))
        .unwrap_or_default();
    if let Some(member) = reg.lookup_member(iface_name, prop) {
        if let StdlibType::Overloaded(sigs) = &member.ty
            && let Some(first) = sigs.first()
            && first.params.is_empty()
            && member
                .def
                .and_then(|d| reg.def_text(d))
                .is_some_and(|t| t.trim_start().starts_with("get "))
        {
            let ty = convert_stdlib_type_subst(store, &first.ret, 0, &tp_args, self_ty);
            return Some(with_optional(store, ty, member.optional));
        }
        let ty = if matches!(prop, "length" | "size") && matches!(member.ty, StdlibType::Number) {
            store.refined_number(NumDomain::non_negative_int())
        } else {
            convert_stdlib_type_subst(store, &member.ty, 0, &tp_args, self_ty)
        };
        let ty = with_optional(store, ty, member.optional);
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
            convert_stdlib_type_with_self(store, m_ty, 0, self_ty)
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

pub(crate) fn svg_tag_name_element_type(store: &mut TypeStore, tag: &str) -> Option<TypeId> {
    let reg = StdlibRegistry::global();
    let member = reg.lookup_member("SVGElementTagNameMap", tag)?;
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
    let self_ty = store
        .stdlib_nominal_by_name(iface_name)
        .and_then(|n| store.nominal_instance_ty(n));
    let tp_args = reg
        .lookup_interface(iface_name)
        .filter(|i| i.type_param_count > 0)
        .map(|i| pad_iface_tp_args(store, i, &[], 0, self_ty))
        .unwrap_or_default();
    let mut out: Vec<(Box<str>, TypeId)> = reg
        .collect_interface_members(iface_name)
        .into_iter()
        .map(|m| {
            let name = reg.str_at(m.name);
            let ty = if matches!(name, "length" | "size") && matches!(m.ty, StdlibType::Number) {
                store.refined_number(NumDomain::non_negative_int())
            } else {
                convert_stdlib_type_subst(store, &m.ty, 0, &tp_args, self_ty)
            };
            (name.into(), with_optional(store, ty, m.optional))
        })
        .collect();
    if let Some(base) = iface_name.strip_suffix("Constructor") {
        for (name_id, m_ty, _) in reg.collect_global_static_members(base, true) {
            let name = reg.str_at(name_id);
            let ty = if matches!(name, "length" | "size") && matches!(m_ty, StdlibType::Number) {
                store.refined_number(NumDomain::non_negative_int())
            } else {
                convert_stdlib_type_with_self(store, m_ty, 0, self_ty)
            };
            out.push((name.into(), ty));
        }
    }
    out
}
