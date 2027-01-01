use crate::domain::{Bound, NanState, NumDomain};

use super::{FnSig, ObjectTy, PropTy, PropVisibility, Ty, TypeId, TypeStore};

pub(crate) fn int_range(lo: i64, hi: i64) -> NumDomain {
    NumDomain::range(
        Bound::finite(lo as f64, true),
        Bound::finite(hi as f64, true),
        true,
        NanState::Absent,
    )
}

pub(crate) const ITERATOR_SYM_PROP: &str = "[Symbol.iterator]";
pub(crate) const ASYNC_ITERATOR_SYM_PROP: &str = "[Symbol.asyncIterator]";

pub(crate) fn is_numeric_typed_array_name(name: &str) -> bool {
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
    )
}

pub(crate) fn typed_array_elem_ty_for_name_ro(name: &str) -> Option<TypeId> {
    if is_numeric_typed_array_name(name) {
        Some(TypeStore::NUMBER)
    } else if matches!(name, "BigInt64Array" | "BigUint64Array") {
        Some(TypeStore::BIGINT)
    } else {
        None
    }
}

pub(crate) fn typed_array_elem_ty_for_name(store: &mut TypeStore, name: &str) -> Option<TypeId> {
    match name {
        "Uint8Array" | "Uint8ClampedArray" => Some(store.refined_number(int_range(0, 255))),
        "Uint16Array" => Some(store.refined_number(int_range(0, 65_535))),
        "Uint32Array" => Some(store.refined_number(int_range(0, 4_294_967_295))),
        "Int8Array" => Some(store.refined_number(int_range(-128, 127))),
        "Int16Array" => Some(store.refined_number(int_range(-32_768, 32_767))),
        "Int32Array" => Some(store.refined_number(int_range(-2_147_483_648, 2_147_483_647))),
        "Float16Array" | "Float32Array" | "Float64Array" => Some(TypeStore::NUMBER),
        "BigInt64Array" => Some(TypeStore::BIGINT),
        "BigUint64Array" => {
            Some(store.refined_bigint(crate::domain::BigIntDomain::range(Some(0), None)))
        }
        _ => None,
    }
}

fn plain_prop(name: &str, ty: TypeId) -> PropTy {
    PropTy {
        name: name.into(),
        ty,
        optional: false,
        readonly: false,
        visibility: PropVisibility::Public,
    }
}

impl TypeStore {
    pub fn make_iterator_result(&mut self, elem: TypeId) -> TypeId {
        let value_ty = if matches!(elem, TypeStore::ANY | TypeStore::UNKNOWN) {
            elem
        } else {
            self.union([elem, TypeStore::UNDEFINED])
        };
        self.object(vec![
            plain_prop("value", value_ty),
            plain_prop("done", TypeStore::BOOLEAN),
        ])
    }

    pub fn make_iterator(&mut self, elem: TypeId) -> TypeId {
        let res = self.make_iterator_result(elem);
        let next_fn = self.function(FnSig::simple(vec![], None, res));
        self.object(vec![plain_prop("next", next_fn)])
    }

    pub fn make_iterable(&mut self, elem: TypeId) -> TypeId {
        let iter = self.make_iterator(elem);
        let sym_fn = self.function(FnSig::simple(vec![], None, iter));
        self.object(vec![plain_prop(ITERATOR_SYM_PROP, sym_fn)])
    }

    pub fn make_iterable_iterator(&mut self, elem: TypeId) -> TypeId {
        let res = self.make_iterator_result(elem);
        let next_fn = self.function(FnSig::simple(vec![], None, res));
        let iter = self.object(vec![plain_prop("next", next_fn)]);
        let sym_fn = self.function(FnSig::simple(vec![], None, iter));
        self.object(vec![
            plain_prop("next", next_fn),
            plain_prop(ITERATOR_SYM_PROP, sym_fn),
        ])
    }

    pub fn make_async_iterable(&mut self, elem: TypeId) -> TypeId {
        let res = self.make_iterator_result(elem);
        let p_res = self.promise(res);
        let next_fn = self.function(FnSig::simple(vec![], None, p_res));
        let iter = self.object(vec![plain_prop("next", next_fn)]);
        let sym_fn = self.function(FnSig::simple(vec![], None, iter));
        self.object(vec![plain_prop(ASYNC_ITERATOR_SYM_PROP, sym_fn)])
    }

    pub fn make_async_iterable_iterator(&mut self, elem: TypeId) -> TypeId {
        let res = self.make_iterator_result(elem);
        let p_res = self.promise(res);
        let next_fn = self.function(FnSig::simple(vec![], None, p_res));
        let iter = self.object(vec![plain_prop("next", next_fn)]);
        let sym_fn = self.function(FnSig::simple(vec![], None, iter));
        self.object(vec![
            plain_prop("next", next_fn),
            plain_prop(ASYNC_ITERATOR_SYM_PROP, sym_fn),
        ])
    }

    pub(crate) fn extract_iterable_target_elem(&self, obj: &ObjectTy) -> Option<(TypeId, bool)> {
        if obj.nominal.is_some() || obj.string_index.is_some() || obj.number_index.is_some() {
            return None;
        }
        if obj.properties.is_empty() || obj.properties.len() > 2 {
            return None;
        }
        let mut elem: Option<TypeId> = None;
        let mut is_async = false;
        for prop in &obj.properties {
            match prop.name.as_ref() {
                ITERATOR_SYM_PROP => {
                    let e = self.extract_sym_iterator_elem(prop.ty, false)?;
                    elem = Some(elem.unwrap_or(e));
                }
                ASYNC_ITERATOR_SYM_PROP => {
                    let e = self.extract_sym_iterator_elem(prop.ty, true)?;
                    elem = Some(elem.unwrap_or(e));
                    is_async = true;
                }
                "next" => {
                    let (e, a) = self.extract_next_method_elem(prop.ty)?;
                    elem = Some(elem.unwrap_or(e));
                    if a {
                        is_async = true;
                    }
                }
                _ => return None,
            }
        }
        elem.map(|e| (e, is_async))
    }

    fn extract_sym_iterator_elem(&self, fn_ty: TypeId, expect_async: bool) -> Option<TypeId> {
        let Ty::Callable(c) = self.get(fn_ty) else {
            return None;
        };
        let sig = c.call_sigs.first()?;
        let Ty::Object(iter_obj) = self.get(sig.ret) else {
            return None;
        };
        let next_prop = iter_obj
            .properties
            .iter()
            .find(|p| p.name.as_ref() == "next")?;
        let (elem, is_async) = self.extract_next_method_elem(next_prop.ty)?;
        if is_async == expect_async {
            Some(elem)
        } else {
            None
        }
    }

    fn extract_next_method_elem(&self, fn_ty: TypeId) -> Option<(TypeId, bool)> {
        let Ty::Callable(c) = self.get(fn_ty) else {
            return None;
        };
        let sig = c.call_sigs.first()?;
        let (ret, is_async) = match self.get(sig.ret) {
            Ty::Promise(inner) => (*inner, true),
            _ => (sig.ret, false),
        };
        let Ty::Object(res_obj) = self.get(ret) else {
            return None;
        };
        let val_prop = res_obj
            .properties
            .iter()
            .find(|p| p.name.as_ref() == "value")?;
        Some((val_prop.ty, is_async))
    }

    pub fn iterable_elem_ty(&mut self, ty: TypeId) -> Option<TypeId> {
        self.iterable_elem_ty_inner(ty, false)
    }

    pub fn async_iterable_elem_ty(&mut self, ty: TypeId) -> Option<TypeId> {
        self.iterable_elem_ty_inner(ty, true)
    }

    fn iterable_elem_ty_inner(&mut self, ty: TypeId, is_await: bool) -> Option<TypeId> {
        match self.get(ty).clone() {
            Ty::Null | Ty::Undefined | Ty::Void | Ty::Never => None,
            Ty::Any | Ty::Dynamic(_) | Ty::Error => Some(ty),
            Ty::Array(e) => {
                let unwrapped = if is_await { self.awaited(e) } else { e };
                Some(unwrapped)
            }
            Ty::Object(o)
                if o.nominal
                    .is_some_and(|n| self.nominal_name(n) == "ReadonlyArray")
                    && let Some(e) = o.number_index =>
            {
                let unwrapped = if is_await { self.awaited(e) } else { e };
                Some(unwrapped)
            }
            Ty::Tuple(items) => {
                let u = if items.is_empty() {
                    TypeStore::NEVER
                } else {
                    self.union(items)
                };
                let unwrapped = if is_await { self.awaited(u) } else { u };
                Some(unwrapped)
            }
            Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_) => Some(TypeStore::STRING),
            Ty::Set(v) => {
                let unwrapped = if is_await { self.awaited(v) } else { v };
                Some(unwrapped)
            }
            Ty::Map(k, v) => {
                let pair = self.intern(Ty::Tuple(vec![k, v]));
                Some(pair)
            }
            Ty::Union(members) => {
                let mut elems = Vec::new();
                for m in members {
                    if let Some(e) = self.iterable_elem_ty_inner(m, is_await) {
                        elems.push(e);
                    }
                }
                if elems.is_empty() {
                    None
                } else {
                    Some(self.union(elems))
                }
            }
            Ty::Object(obj) => {
                if let Some(nom) = obj.nominal
                    && self.is_stdlib_nominal(nom)
                {
                    let name = self.nominal_name(nom).to_owned();
                    if let Some(elem) = typed_array_elem_ty_for_name(self, &name) {
                        return Some(elem);
                    }
                    if matches!(
                        name.as_str(),
                        "NodeListOf" | "NodeList" | "HTMLCollectionOf" | "HTMLCollection"
                    ) && let Some(elem) = obj.number_index
                    {
                        return Some(elem);
                    }
                    if is_await && name == "ReadableStream" {
                        return Some(TypeStore::DYNAMIC_UNRESOLVED);
                    }
                }
                let next_prop_ty = obj
                    .properties
                    .iter()
                    .find(|p| p.name.as_ref() == "next")
                    .map(|p| p.ty)
                    .or_else(|| {
                        obj.nominal
                            .and_then(|_| crate::builtins::lookup_member_on_type(self, ty, "next"))
                    });
                if let Some(next_ty) = next_prop_ty
                    && let Ty::Callable(c) = self.get(next_ty).clone()
                    && let Some(sig) = c.call_sigs.first()
                {
                    let unwrapped = if is_await {
                        self.awaited(sig.ret)
                    } else {
                        sig.ret
                    };
                    if let Ty::Object(res_obj) = self.get(unwrapped).clone()
                        && let Some(val_prop) = res_obj
                            .properties
                            .iter()
                            .find(|p| p.name.as_ref() == "value")
                    {
                        let val_ty = self.remove_undefined(val_prop.ty);
                        let has_done = res_obj.properties.iter().any(|p| p.name.as_ref() == "done");
                        if has_done && !matches!(val_ty, TypeStore::NEVER) {
                            return Some(val_ty);
                        }
                        return Some(val_prop.ty);
                    }
                }
                let sym_name = if is_await {
                    ASYNC_ITERATOR_SYM_PROP
                } else {
                    ITERATOR_SYM_PROP
                };
                let sym_prop_ty = obj
                    .properties
                    .iter()
                    .find(|p| p.name.as_ref() == sym_name)
                    .map(|p| p.ty)
                    .or_else(|| {
                        obj.nominal.and_then(|_| {
                            crate::builtins::lookup_member_on_type(self, ty, sym_name)
                        })
                    })
                    .or_else(|| {
                        if is_await {
                            obj.properties
                                .iter()
                                .find(|p| p.name.as_ref() == ITERATOR_SYM_PROP)
                                .map(|p| p.ty)
                                .or_else(|| {
                                    obj.nominal.and_then(|_| {
                                        crate::builtins::lookup_member_on_type(
                                            self,
                                            ty,
                                            ITERATOR_SYM_PROP,
                                        )
                                    })
                                })
                        } else {
                            None
                        }
                    })?;
                let Ty::Callable(c) = self.get(sym_prop_ty).clone() else {
                    return None;
                };
                let sig = c.call_sigs.first()?;
                let iter_ret = sig.ret;
                let iter_next_ty = crate::builtins::lookup_member_on_type(self, iter_ret, "next")?;
                let Ty::Callable(nc) = self.get(iter_next_ty).clone() else {
                    return None;
                };
                let nsig = nc.call_sigs.first()?;
                let unwrapped = if is_await {
                    self.awaited(nsig.ret)
                } else {
                    nsig.ret
                };
                let Ty::Object(res_obj) = self.get(unwrapped).clone() else {
                    return None;
                };
                let val_prop = res_obj
                    .properties
                    .iter()
                    .find(|p| p.name.as_ref() == "value")?;
                let val_ty = self.remove_undefined(val_prop.ty);
                let elem = if !matches!(val_ty, TypeStore::NEVER) {
                    val_ty
                } else {
                    val_prop.ty
                };
                Some(if is_await { self.awaited(elem) } else { elem })
            }
            _ => None,
        }
    }
}
