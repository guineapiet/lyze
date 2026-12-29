use lyze_hir::TextSpan;
use lyze_stdlib::StdlibRegistry;
use lyze_stdlib::model::{DefLoc, StdlibGlobal, StdlibType};
use lyze_types::{EnvKind, Ty, TypeId, TypeStore};

use crate::Location;

pub(crate) fn include_dom_for_env(env: EnvKind) -> bool {
    !matches!(env, EnvKind::NodeCjs)
}

fn global_interface_name<'a>(reg: &'a StdlibRegistry, g: &StdlibGlobal) -> Option<&'a str> {
    match g.ty {
        StdlibType::Named(id) => Some(reg.str_at(id)),
        _ => g.ctor_instance.map(|id| reg.str_at(id)),
    }
}

fn materialize_location(reg: &StdlibRegistry, def: DefLoc) -> Option<Location> {
    let (path, start, end) = reg.materialize_def(def)?;
    Some(Location {
        path,
        span: TextSpan::new(start, end),
    })
}

pub(crate) fn global_doc(name: &str, include_dom: bool) -> Option<&'static str> {
    let reg = StdlibRegistry::global();
    let g = reg.lookup_global(name, include_dom)?;
    if let Some(doc_id) = g.doc {
        return Some(reg.str_at(doc_id));
    }
    if let Some(ctor_inst) = g.ctor_instance
        && let Some(doc_id) = reg
            .lookup_interface(reg.str_at(ctor_inst))
            .and_then(|i| i.doc)
    {
        return Some(reg.str_at(doc_id));
    }
    if let StdlibType::Named(id) = g.ty
        && let Some(doc_id) = reg.lookup_interface(reg.str_at(id)).and_then(|i| i.doc)
    {
        return Some(reg.str_at(doc_id));
    }
    None
}

pub(crate) fn global_def(name: &str, include_dom: bool) -> Option<Location> {
    let reg = StdlibRegistry::global();
    let g = reg.lookup_global(name, include_dom)?;
    if let Some(def) = g.def {
        return materialize_location(reg, def);
    }
    if let Some(ctor_inst) = g.ctor_instance
        && let Some(def) = reg
            .lookup_interface(reg.str_at(ctor_inst))
            .and_then(|i| i.def)
    {
        return materialize_location(reg, def);
    }
    if let StdlibType::Named(id) = g.ty
        && let Some(def) = reg.lookup_interface(reg.str_at(id)).and_then(|i| i.def)
    {
        return materialize_location(reg, def);
    }
    None
}

pub(crate) fn interface_name_for_ty(store: &TypeStore, ty: TypeId) -> Option<&str> {
    match store.get(ty) {
        Ty::Object(obj) => obj.nominal.map(|nom| store.nominal_name(nom)),
        Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_) => Some("String"),
        Ty::Number | Ty::NumberLiteral(_) | Ty::RefinedNumber(_) => Some("Number"),
        Ty::Boolean | Ty::BoolLiteral(_) => Some("Boolean"),
        Ty::Array(_) => Some("Array"),
        Ty::Map(_, _) => Some("Map"),
        Ty::Set(_) => Some("Set"),
        Ty::Promise(_) => Some("Promise"),
        Ty::BigInt | Ty::RefinedBigInt(_) => Some("BigInt"),
        Ty::Symbol | Ty::RefinedSymbol(_) => Some("Symbol"),
        Ty::Union(members) => {
            let mut found = None;
            for &m in members {
                if matches!(store.get(m), Ty::Null | Ty::Undefined) {
                    continue;
                }
                if found.is_some() {
                    return None;
                }
                found = Some(m);
            }
            found.and_then(|m| interface_name_for_ty(store, m))
        }
        _ => None,
    }
}

fn find_member(
    store: &TypeStore,
    receiver_ty: TypeId,
    prop: &str,
    receiver_global_name: Option<&str>,
    include_dom: bool,
) -> Option<(Option<u32>, Option<DefLoc>)> {
    let reg = StdlibRegistry::global();
    if let Some(iface_name) = interface_name_for_ty(store, receiver_ty) {
        if let Some(member) = reg.lookup_member(iface_name, prop) {
            return Some((member.doc, member.def));
        }
        if let Some(base) = iface_name.strip_suffix("Constructor")
            && let Some((_, doc, def)) = reg.lookup_global_static_member(base, prop, include_dom)
        {
            return Some((doc, def));
        }
    }
    if let Some(global_name) = receiver_global_name {
        if let Some((_, doc, def)) = reg.lookup_global_static_member(global_name, prop, include_dom)
        {
            return Some((doc, def));
        }
        if let Some(g) = reg.lookup_global(global_name, include_dom)
            && let Some(iface_name) = global_interface_name(reg, g)
            && let Some(member) = reg.lookup_member(iface_name, prop)
        {
            return Some((member.doc, member.def));
        }
    }
    None
}

pub(crate) fn member_doc(
    store: &TypeStore,
    receiver_ty: TypeId,
    prop: &str,
    receiver_global_name: Option<&str>,
    include_dom: bool,
) -> Option<&'static str> {
    let reg = StdlibRegistry::global();
    let (doc, _) = find_member(store, receiver_ty, prop, receiver_global_name, include_dom)?;
    doc.map(|id| reg.str_at(id))
}

pub(crate) fn member_def(
    store: &TypeStore,
    receiver_ty: TypeId,
    prop: &str,
    receiver_global_name: Option<&str>,
    include_dom: bool,
) -> Option<Location> {
    let reg = StdlibRegistry::global();
    let (_, def) = find_member(store, receiver_ty, prop, receiver_global_name, include_dom)?;
    def.and_then(|def| materialize_location(reg, def))
}
