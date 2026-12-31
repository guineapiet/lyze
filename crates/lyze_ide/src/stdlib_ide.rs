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
    if let Some(doc_id) = reg.lookup_interface(name).and_then(|i| i.doc) {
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
    if let Some(def) = reg.lookup_interface(name).and_then(|i| i.def) {
        return materialize_location(reg, def);
    }
    None
}

pub(crate) fn interface_name_for_ty(store: &TypeStore, ty: TypeId) -> Option<&str> {
    match store.get(ty) {
        Ty::Object(obj) => obj.nominal.map(|nom| store.nominal_name(nom)),
        Ty::Callable(c) => c.nominal.map(|nom| store.nominal_name(nom)),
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

fn fallback_member_doc(
    iface_name: Option<&str>,
    global_name: Option<&str>,
    prop: &str,
) -> Option<&'static str> {
    match (iface_name, global_name, prop) {
        (
            Some("Error")
            | Some("TypeError")
            | Some("RangeError")
            | Some("SyntaxError")
            | Some("ReferenceError")
            | Some("URIError")
            | Some("AggregateError"),
            _,
            "name",
        ) => Some(
            "Represents the name for the type of error.\n\n[MDN Reference](https://developer.mozilla.org/docs/Web/JavaScript/Reference/Global_Objects/Error/name)",
        ),
        (Some("ArrayConstructor"), _, "isArray") | (_, Some("Array"), "isArray") => Some(
            "The **`Array.isArray()`** static method determines whether the passed value is an `Array`.\n\n[MDN Reference](https://developer.mozilla.org/docs/Web/JavaScript/Reference/Global_Objects/Array/isArray)",
        ),
        (Some("Intl"), _, "NumberFormat") | (_, Some("Intl"), "NumberFormat") => Some(
            "The **`Intl.NumberFormat`** object enables language-sensitive number formatting.\n\n[MDN Reference](https://developer.mozilla.org/docs/Web/JavaScript/Reference/Global_Objects/Intl/NumberFormat)",
        ),
        (Some("Intl"), _, "DateTimeFormat") | (_, Some("Intl"), "DateTimeFormat") => Some(
            "The **`Intl.DateTimeFormat`** object enables language-sensitive date and time formatting.\n\n[MDN Reference](https://developer.mozilla.org/docs/Web/JavaScript/Reference/Global_Objects/Intl/DateTimeFormat)",
        ),
        (Some("NumberFormat"), _, "format") => Some(
            "The **`format()`** method of `Intl.NumberFormat` instances formats a number according to the locale and formatting options.\n\n[MDN Reference](https://developer.mozilla.org/docs/Web/JavaScript/Reference/Global_Objects/Intl/NumberFormat/format)",
        ),
        (Some("DateTimeFormat"), _, "format") => Some(
            "The **`format()`** method of `Intl.DateTimeFormat` instances formats a date according to the locale and formatting options.\n\n[MDN Reference](https://developer.mozilla.org/docs/Web/JavaScript/Reference/Global_Objects/Intl/DateTimeFormat/format)",
        ),
        (Some("PromiseWithResolvers"), _, "promise") => Some(
            "A `Promise` object associated with the `resolve` and `reject` functions returned by `Promise.withResolvers()`.\n\n[MDN Reference](https://developer.mozilla.org/docs/Web/JavaScript/Reference/Global_Objects/Promise/withResolvers)",
        ),
        (Some("PromiseWithResolvers"), _, "resolve") => Some(
            "A function that resolves the `promise` returned by `Promise.withResolvers()` with a given value.\n\n[MDN Reference](https://developer.mozilla.org/docs/Web/JavaScript/Reference/Global_Objects/Promise/withResolvers)",
        ),
        (Some("DataView"), _, "byteLength") => Some(
            "The **`byteLength`** accessor property of `DataView` instances represents the length (in bytes) of this view.\n\n[MDN Reference](https://developer.mozilla.org/docs/Web/JavaScript/Reference/Global_Objects/DataView/byteLength)",
        ),
        (_, _, "byteLength") => Some(
            "The **`byteLength`** accessor property represents the length (in bytes) of the buffer or typed array view.\n\n[MDN Reference](https://developer.mozilla.org/docs/Web/JavaScript/Reference/Global_Objects/TypedArray/byteLength)",
        ),
        _ => None,
    }
}

pub(crate) fn member_doc(
    store: &TypeStore,
    receiver_ty: TypeId,
    prop: &str,
    receiver_global_name: Option<&str>,
    include_dom: bool,
) -> Option<&'static str> {
    let reg = StdlibRegistry::global();
    let iface_name = interface_name_for_ty(store, receiver_ty);
    if let Some((Some(doc_id), _)) =
        find_member(store, receiver_ty, prop, receiver_global_name, include_dom)
    {
        return Some(reg.str_at(doc_id));
    }
    if let Some(doc) = fallback_member_doc(iface_name, receiver_global_name, prop) {
        return Some(doc);
    }
    if matches!(prop, "toString" | "valueOf" | "hasOwnProperty")
        && let Some(obj_m) = reg.lookup_member("Object", prop)
        && let Some(doc_id) = obj_m.doc
    {
        return Some(reg.str_at(doc_id));
    }
    None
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
