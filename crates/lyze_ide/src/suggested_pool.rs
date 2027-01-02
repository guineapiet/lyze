use lyze_types::{EnvKind, Ty, TypeId, TypeStore, builtin_globals, lookup_member_on_type};

pub(crate) const MAX_SUGGESTED_CANDIDATES: usize = 3;

pub(crate) const UNIVERSAL_OBJECT_PROPS: &[&str] = &[
    "toString",
    "valueOf",
    "toLocaleString",
    "hasOwnProperty",
    "isPrototypeOf",
    "propertyIsEnumerable",
    "constructor",
    "__lyze_c",
];

pub(crate) const HOF_ELEMENT_METHODS: &[&str] = &[
    "map",
    "filter",
    "forEach",
    "some",
    "every",
    "find",
    "findLast",
    "flatMap",
    "toSorted",
    "sort",
    "reduce",
    "reduceRight",
];

#[derive(Clone, Debug)]
pub(crate) struct SuggestedCandidate {
    pub(crate) label: String,
    pub(crate) ty: TypeId,
}

pub(crate) fn is_open_structural_object(store: &TypeStore, ty: TypeId) -> bool {
    matches!(store.get(ty), Ty::Object(o) if o.nominal.is_none() && o.open)
}

pub(crate) fn is_candidate_eligible_ty(store: &TypeStore, ty: TypeId) -> bool {
    matches!(
        store.get(ty),
        Ty::Unknown | Ty::Dynamic(_) | Ty::TypeParam(_)
    ) || is_open_structural_object(store, ty)
}

pub(crate) fn has_distinguishing_members(store: &TypeStore, structural_ty: TypeId) -> bool {
    let Ty::Object(obj) = store.get(structural_ty) else {
        return false;
    };
    if obj.nominal.is_some() || !obj.open {
        return false;
    }
    obj.properties
        .iter()
        .any(|p| !UNIVERSAL_OBJECT_PROPS.contains(&p.name.as_ref()))
}

pub(crate) fn format_suggested_hover_note(candidates: &[SuggestedCandidate]) -> String {
    let items: Vec<String> = candidates
        .iter()
        .map(|c| format!("`{}`", c.label))
        .collect();
    format!("\n\n*Suggested built-in match: {}*", items.join(" | "))
}

pub(crate) fn is_placeholder_structural_sig(store: &TypeStore, sigs: &[lyze_types::FnSig]) -> bool {
    if sigs.len() != 1 {
        return false;
    }
    let sig = &sigs[0];
    let has_synthetic_param = sig
        .params
        .iter()
        .enumerate()
        .any(|(i, p)| p.name.as_ref() == format!("arg{i}"));
    let ret_is_weak = matches!(
        store.get(sig.ret),
        Ty::Unknown | Ty::Dynamic(_) | Ty::TypeParam(_)
    );
    has_synthetic_param || ret_is_weak
}

fn find_stdlib_instance_ty(store: &mut TypeStore, name: &str, env: EnvKind) -> Option<TypeId> {
    if let Some(nom) = store.stdlib_nominal_by_name(name)
        && let Some(inst) = store.nominal_instance_ty(nom)
    {
        return Some(inst);
    }
    let globals = builtin_globals(store, env);
    for (gname, gty) in globals {
        if gname.as_ref() == name {
            match store.get(gty).clone() {
                Ty::Callable(c) => {
                    if let Some(ret) = c.ctor_sigs.first().map(|s| s.ret) {
                        return Some(ret);
                    }
                    if let Some(nom) = c.nominal
                        && let Some(inst) = store.nominal_instance_ty(nom)
                    {
                        return Some(inst);
                    }
                    if let Some(proto) = c.prototype_ty {
                        return Some(proto);
                    }
                }
                Ty::Object(o) if o.nominal.is_some() => return Some(gty),
                _ => {}
            }
        }
    }
    if name == "HTMLElement"
        && let Some(nom) = store.stdlib_nominal_by_name("HTMLElement")
    {
        return store.nominal_instance_ty(nom);
    }
    None
}

fn build_candidate_pool(
    store: &mut TypeStore,
    elem_hint: TypeId,
    include_dom: bool,
) -> Vec<SuggestedCandidate> {
    let env = if include_dom {
        EnvKind::Browser
    } else {
        EnvKind::Universal
    };
    let mut pool = Vec::with_capacity(11);
    pool.push(SuggestedCandidate {
        label: "string".to_string(),
        ty: TypeStore::STRING,
    });
    let arr_ty = store.array(elem_hint);
    pool.push(SuggestedCandidate {
        label: "Array".to_string(),
        ty: arr_ty,
    });
    pool.push(SuggestedCandidate {
        label: "number".to_string(),
        ty: TypeStore::NUMBER,
    });
    let map_ty = store.intern(Ty::Map(TypeStore::UNKNOWN, TypeStore::UNKNOWN));
    pool.push(SuggestedCandidate {
        label: "Map".to_string(),
        ty: map_ty,
    });
    let set_ty = store.intern(Ty::Set(elem_hint));
    pool.push(SuggestedCandidate {
        label: "Set".to_string(),
        ty: set_ty,
    });
    if let Some(re_ty) = find_stdlib_instance_ty(store, "RegExp", env) {
        pool.push(SuggestedCandidate {
            label: "RegExp".to_string(),
            ty: re_ty,
        });
    }
    let prom_ty = store.promise(TypeStore::UNKNOWN);
    pool.push(SuggestedCandidate {
        label: "Promise".to_string(),
        ty: prom_ty,
    });
    let iter_ty = store.make_iterator(elem_hint);
    pool.push(SuggestedCandidate {
        label: "Iterator".to_string(),
        ty: iter_ty,
    });
    if let Some(date_ty) = find_stdlib_instance_ty(store, "Date", env) {
        pool.push(SuggestedCandidate {
            label: "Date".to_string(),
            ty: date_ty,
        });
    }
    if let Some(url_ty) = find_stdlib_instance_ty(store, "URL", env) {
        pool.push(SuggestedCandidate {
            label: "URL".to_string(),
            ty: url_ty,
        });
    }
    if include_dom && let Some(el_ty) = find_stdlib_instance_ty(store, "HTMLElement", env) {
        pool.push(SuggestedCandidate {
            label: "HTMLElement".to_string(),
            ty: el_ty,
        });
    }
    pool
}

fn infer_elem_hint_from_structural(store: &TypeStore, structural_ty: TypeId) -> TypeId {
    let Ty::Object(obj) = store.get(structural_ty) else {
        return TypeStore::UNKNOWN;
    };
    for prop in &obj.properties {
        if !HOF_ELEMENT_METHODS.contains(&prop.name.as_ref()) {
            continue;
        }
        let Ty::Callable(c) = store.get(prop.ty) else {
            continue;
        };
        let Some(sig) = c.call_sigs.first() else {
            continue;
        };
        let Some(cb_param) = sig.params.first() else {
            continue;
        };
        let Ty::Callable(cb_c) = store.get(cb_param.ty) else {
            continue;
        };
        let Some(cb_sig) = cb_c.call_sigs.first() else {
            continue;
        };
        if let Some(elem_p) = cb_sig.params.first()
            && !matches!(
                store.get(elem_p.ty),
                Ty::Unknown | Ty::Dynamic(_) | Ty::Never
            )
        {
            return elem_p.ty;
        }
    }
    TypeStore::UNKNOWN
}

pub(crate) fn candidate_satisfies_structural(
    store: &mut TypeStore,
    cand_ty: TypeId,
    structural_ty: TypeId,
) -> bool {
    let req_props = match store.get(structural_ty) {
        Ty::Object(obj) if obj.nominal.is_none() && obj.open => obj.properties.clone(),
        _ => return false,
    };
    if req_props.is_empty() {
        return false;
    }
    for req in &req_props {
        if UNIVERSAL_OBJECT_PROPS.contains(&req.name.as_ref()) {
            continue;
        }
        let Some(cand_prop_ty) = lookup_member_on_type(store, cand_ty, &req.name) else {
            return false;
        };
        let req_ty_cloned = store.get(req.ty).clone();
        let cand_ty_cloned = store.get(cand_prop_ty).clone();
        match (&req_ty_cloned, &cand_ty_cloned) {
            (Ty::Callable(req_c), Ty::Callable(cand_c)) => {
                if cand_c.call_sigs.is_empty() {
                    return false;
                }
                if let Some(req_sig) = req_c.call_sigs.first() {
                    let req_arity = req_sig.params.len();
                    let arity_ok = cand_c.call_sigs.iter().any(|cs| {
                        let min_req = cs.params.iter().filter(|p| !p.optional).count();
                        let max_ok = cs.rest_param.is_some() || req_arity <= cs.params.len();
                        req_arity >= min_req && max_ok
                    });
                    if !arity_ok {
                        return false;
                    }
                }
            }
            (Ty::Callable(_), _) => return false,
            (Ty::Unknown | Ty::Dynamic(_) | Ty::TypeParam(_), _) => {}
            (_, Ty::Callable(_)) => return false,
            _ => {}
        }
    }
    true
}

pub(crate) fn match_structural_candidates(
    store: &mut TypeStore,
    structural_ty: TypeId,
    include_dom: bool,
) -> Vec<SuggestedCandidate> {
    if !has_distinguishing_members(store, structural_ty) {
        return Vec::new();
    }
    let elem_hint = infer_elem_hint_from_structural(store, structural_ty);
    let pool = build_candidate_pool(store, elem_hint, include_dom);
    let matches: Vec<SuggestedCandidate> = pool
        .into_iter()
        .filter(|cand| candidate_satisfies_structural(store, cand.ty, structural_ty))
        .collect();
    if matches.is_empty() || matches.len() > MAX_SUGGESTED_CANDIDATES {
        Vec::new()
    } else {
        matches
    }
}
