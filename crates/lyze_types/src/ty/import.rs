use std::sync::Arc;

use super::export::{ExportedFnSig, ExportedNominalDef, ExportedTy};
use super::{
    CallableTy, DynamicReason, FnSig, NominalOrigin, ParamTy, PropTy, Ty, TypeId, TypeStore,
};

pub fn import_nominal_arena(store: &mut TypeStore, defs: &[Arc<ExportedNominalDef>]) {
    let mut ids = Vec::with_capacity(defs.len());
    for def in defs {
        let id = store.new_nominal_with_key(def.key.clone(), None);
        let is_open = def.open && !(store.strict_mode && def.strict_closed);
        let placeholder =
            store.object_with_init(Vec::new(), None, None, Some(id), Vec::new(), is_open);
        if def.strict_closed {
            store.mark_nominal_strict_closed(id);
        }
        store.set_nominal_instance_ty(id, placeholder);
        if !def.abstract_methods.is_empty() || !def.explicit_void_methods.is_empty() {
            store.set_nominal_contracts(
                id,
                super::nominal::NominalContractMeta {
                    abstract_methods: def.abstract_methods.clone(),
                    explicit_void_methods: def.explicit_void_methods.clone(),
                },
            );
        }
        store.pending_nominals.insert(id, Arc::clone(def));
        ids.push(id);
    }
    for (def, &id) in defs.iter().zip(ids.iter()) {
        if let Some(parent_key) = &def.parent {
            let parent_id = if matches!(parent_key.origin, NominalOrigin::Stdlib) {
                let _ = crate::stdlib_bridge::ensure_stdlib_nominal(store, &parent_key.name);
                store.stdlib_nominal_by_name(&parent_key.name)
            } else {
                Some(store.new_nominal_with_key(parent_key.clone(), None))
            };
            store.set_nominal_parent(id, parent_id);
        }
        if !def.super_type_args.is_empty() {
            let args: Vec<Option<TypeId>> = def
                .super_type_args
                .iter()
                .map(|a| {
                    let ty = import_ty(store, a);
                    if ty == TypeStore::UNKNOWN {
                        None
                    } else {
                        Some(ty)
                    }
                })
                .collect();
            store.set_nominal_super_type_args(id, args);
        }
    }
    for (def, &id) in defs.iter().zip(ids.iter()) {
        if def.alias_ty.is_some() {
            let _ = store.hydrate_nominal(id);
        }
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
        ExportedTy::Dynamic(DynamicReason::OpenProperty) => TypeStore::DYNAMIC_OPEN_PROP,
        ExportedTy::Dynamic(DynamicReason::Unresolved) => TypeStore::DYNAMIC_UNRESOLVED,
        ExportedTy::TypeParam(i) => store.intern(Ty::TypeParam(*i)),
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
        ExportedTy::Nominal(key) => {
            if let Some(nom) = store.nominal_by_key(key) {
                if let Some(inst) = store.nominal_instance_ty(nom) {
                    return inst;
                }
                let inst = store.object_full(Vec::new(), None, Some(nom));
                store.set_nominal_instance_ty(nom, inst);
                return inst;
            }
            if matches!(key.origin, NominalOrigin::Stdlib) {
                return crate::stdlib_bridge::ensure_stdlib_nominal(store, &key.name);
            }
            let nom = store.new_nominal_with_key(key.clone(), None);
            let inst = store.object_full(Vec::new(), None, Some(nom));
            store.set_nominal_instance_ty(nom, inst);
            inst
        }
        ExportedTy::Object(obj) => {
            let properties: Vec<PropTy> = obj
                .properties
                .iter()
                .map(|p| PropTy {
                    name: p.name.clone(),
                    ty: import_ty(store, &p.ty),
                    optional: p.optional,
                    readonly: p.readonly,
                    visibility: p.visibility,
                })
                .collect();
            let prop_count = properties.len();
            let string_index = obj.string_index.as_deref().map(|i| import_ty(store, i));
            let number_index = obj.number_index.as_deref().map(|i| import_ty(store, i));
            if let Some(key) = &obj.nominal
                && matches!(key.origin, NominalOrigin::Stdlib)
            {
                if key.name.as_ref() == "ReadonlyArray"
                    && let Some(elem) = number_index
                {
                    return store.readonly_array(elem);
                }
                let mut base = crate::stdlib_bridge::ensure_stdlib_nominal(store, &key.name);
                for p in properties {
                    base = store.merge_object_prop(base, &p.name, p.ty);
                }
                return base;
            }
            let nominal = obj
                .nominal
                .as_ref()
                .map(|key| store.new_nominal_with_key(key.clone(), None));
            let init_fields = obj
                .init_fields
                .iter()
                .map(|(k, v)| (k.clone(), import_ty(store, v)))
                .collect();
            let final_id = store.object_with_init(
                properties,
                string_index,
                number_index,
                nominal,
                init_fields,
                obj.open,
            );
            let final_id = if obj.frozen {
                store.set_object_frozen(final_id, true)
            } else {
                final_id
            };
            let final_id = if obj.null_proto {
                store.set_object_null_proto(final_id, true)
            } else {
                final_id
            };
            if let Some(nom) = nominal
                && !store.is_nominal_pending(nom)
            {
                let should_set = match store.nominal_instance_ty(nom) {
                    None => true,
                    Some(prev) => match store.get(prev) {
                        Ty::Object(prev_obj) => {
                            !store.contains_type_param(prev)
                                && prop_count > prev_obj.properties.len()
                        }
                        _ => true,
                    },
                };
                if should_set && prop_count > 0 {
                    store.set_nominal_instance_ty(nom, final_id);
                }
            }
            final_id
        }
        ExportedTy::Callable(c) => {
            let call_sigs: Vec<FnSig> = c
                .call_sigs
                .iter()
                .map(|s| import_fn_sig(store, s))
                .collect();
            let ctor_sigs: Vec<FnSig> = c
                .ctor_sigs
                .iter()
                .map(|s| import_fn_sig(store, s))
                .collect();
            let static_props: Vec<PropTy> = c
                .static_props
                .iter()
                .map(|p| PropTy {
                    name: p.name.clone(),
                    ty: import_ty(store, &p.ty),
                    optional: p.optional,
                    readonly: p.readonly,
                    visibility: p.visibility,
                })
                .collect();
            let prototype_ty = c.prototype_ty.as_deref().map(|t| import_ty(store, t));
            let nominal = c
                .nominal
                .as_ref()
                .map(|key| store.new_nominal_with_key(key.clone(), None));
            store.callable(CallableTy {
                call_sigs,
                ctor_sigs,
                is_abstract_ctor: c.is_abstract_ctor,
                static_props,
                prototype_ty,
                nominal,
                open: c.open,
            })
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
        ExportedTy::Namespace(exports) => {
            let nom = store.new_lazy_namespace(Arc::clone(exports));
            store.object_with_init(Vec::new(), None, None, Some(nom), Vec::new(), false)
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
        ambient_throws: sig
            .ambient_throws
            .iter()
            .map(|t| import_ty(store, t))
            .collect(),
        rejects: sig.rejects.iter().map(|t| import_ty(store, t)).collect(),
        summary: sig.summary.clone(),
        arity: sig.arity,
        call_kind: sig.call_kind,
        this_ty: sig.this_ty.as_deref().map(|t| import_ty(store, t)),
        returns_this: sig.returns_this,
        type_predicate: sig
            .type_predicate
            .as_ref()
            .map(|(idx, ty, asserts)| (*idx, ty.as_deref().map(|t| import_ty(store, t)), *asserts)),
        tp_base: sig.tp_base,
        tp_count: sig.tp_count,
    }
}
