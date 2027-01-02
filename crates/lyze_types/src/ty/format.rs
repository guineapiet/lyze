use super::{DynamicReason, FnSig, Ty, TypeId, TypeStore};

impl TypeStore {
    pub fn display(&self, id: TypeId) -> String {
        let mut active = Vec::new();
        self.display_inner(id, 0, &mut active, false)
    }

    pub fn display_jsdoc(&self, id: TypeId) -> String {
        let mut active = Vec::new();
        self.display_inner(id, 0, &mut active, true)
    }

    pub fn display_concise(&self, id: TypeId) -> String {
        if let Ty::Object(obj) = self.get(id)
            && obj.nominal.is_none()
            && self.type_alias(id).is_none()
            && obj.properties.len() > 6
        {
            let mut active = vec![id];
            let mut fields = Vec::with_capacity(7);
            for p in &obj.properties[..6] {
                let opt = if p.optional { "?" } else { "" };
                let ro = if p.readonly { "readonly " } else { "" };
                fields.push(format!(
                    "{ro}{}{opt}: {}",
                    p.name,
                    self.display_inner(p.ty, 1, &mut active, false)
                ));
            }
            fields.push(format!("... +{} more", obj.properties.len() - 6));
            return format!("{{ {} }}", fields.join("; "));
        }
        if let Ty::Union(members) = self.get(id)
            && self.type_alias(id).is_none()
            && members.len() > 5
            && members
                .iter()
                .any(|&m| matches!(self.get(m), Ty::Object(_)))
        {
            let mut active = vec![id];
            let mut parts = Vec::with_capacity(6);
            for &m in &members[..5] {
                parts.push(self.display_inner(m, 2, &mut active, false));
            }
            parts.push(format!("... (+{} more)", members.len() - 5));
            return parts.join(" | ");
        }
        self.display(id)
    }

    fn has_nested_structure(&self, id: TypeId) -> bool {
        match self.get(id) {
            Ty::Union(members) => members
                .iter()
                .any(|&m| matches!(self.get(m), Ty::Object(_) | Ty::Union(_) | Ty::Array(_))),
            Ty::Object(obj) => obj
                .properties
                .iter()
                .any(|p| matches!(self.get(p.ty), Ty::Object(_) | Ty::Union(_) | Ty::Array(_))),
            _ => false,
        }
    }

    fn display_inner(
        &self,
        id: TypeId,
        depth: usize,
        active: &mut Vec<TypeId>,
        jsdoc: bool,
    ) -> String {
        if depth > 6 || active.contains(&id) {
            return self
                .type_alias(id)
                .unwrap_or(if jsdoc { "any" } else { "..." })
                .to_string();
        }
        if depth >= 1
            && let Some(name) = self.type_alias(id)
        {
            let should_use_alias = match self.get(id) {
                Ty::Union(members) => members.len() > 3 || self.has_nested_structure(id),
                Ty::Object(_) => self.has_nested_structure(id),
                _ => false,
            };
            if should_use_alias {
                return name.to_string();
            }
        }
        active.push(id);
        let out = self.display_inner_body(id, depth, active, jsdoc);
        active.pop();
        out
    }

    fn display_inner_body(
        &self,
        id: TypeId,
        depth: usize,
        active: &mut Vec<TypeId>,
        jsdoc: bool,
    ) -> String {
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
            Ty::Error => {
                if jsdoc {
                    "any".to_string()
                } else {
                    "error".to_string()
                }
            }
            Ty::Dynamic(_) if jsdoc => "any".to_string(),
            Ty::Dynamic(DynamicReason::UnannotatedParam) => {
                "unknown /* cannot infer */".to_string()
            }
            Ty::Dynamic(DynamicReason::UnsupportedDts) => "any /* unmodeled .d.ts */".to_string(),
            Ty::Dynamic(DynamicReason::ExternalUrl) => "any /* external URL */".to_string(),
            Ty::Dynamic(DynamicReason::OpenProperty) => "any /* open property */".to_string(),
            Ty::Dynamic(DynamicReason::Unresolved) => "any /* unresolved */".to_string(),
            Ty::NumberLiteral(bits) => {
                let n = f64::from_bits(*bits);
                if n.fract() == 0.0 && n.is_finite() {
                    format!("{n:.0}")
                } else {
                    format!("{n}")
                }
            }
            Ty::StringLiteral(s) => {
                let mut escaped = String::with_capacity(s.len());
                for ch in s.chars() {
                    match ch {
                        '\n' => escaped.push_str("\\n"),
                        '\r' => escaped.push_str("\\r"),
                        '\t' => escaped.push_str("\\t"),
                        _ => escaped.push(ch),
                    }
                }
                format!("\"{escaped}\"")
            }
            Ty::BoolLiteral(b) => {
                if *b {
                    "true".to_string()
                } else {
                    "false".to_string()
                }
            }
            Ty::RefinedNumber(_) if jsdoc => "number".to_string(),
            Ty::RefinedString(_) if jsdoc => "string".to_string(),
            Ty::RefinedBigInt(_) if jsdoc => "bigint".to_string(),
            Ty::RefinedSymbol(_) if jsdoc => "symbol".to_string(),
            Ty::RefinedNumber(nd) => nd.display(false),
            Ty::RefinedString(sd) => sd.display(),
            Ty::RefinedBigInt(bd) => bd.display(),
            Ty::RefinedSymbol(sd) => sd.display(),
            Ty::Union(members) => {
                let has_non_never_array = members
                    .iter()
                    .any(|&m| matches!(self.get(m), Ty::Array(e) if *e != TypeStore::NEVER));
                let mut ordered: Vec<TypeId> = members
                    .iter()
                    .copied()
                    .filter(|&m| {
                        !(has_non_never_array
                            && matches!(self.get(m), Ty::Array(e) if *e == TypeStore::NEVER))
                    })
                    .collect();
                ordered.sort_by_key(|&m| match self.get(m) {
                    Ty::Null => 1u8,
                    Ty::Undefined => 2u8,
                    _ => 0u8,
                });
                let mut collapsed_aliases: Vec<&str> = Vec::new();
                let mut covered: Vec<TypeId> = Vec::new();
                let mut alias_candidates: Vec<(TypeId, &str, usize)> = self
                    .type_aliases
                    .iter()
                    .filter_map(|(&aid, aname)| {
                        if active.contains(&aid) {
                            return None;
                        }
                        if let Ty::Union(ams) = self.get(aid)
                            && ams.len() >= 3
                            && ams.len() < ordered.len()
                            && ams.iter().all(|am| ordered.contains(am))
                        {
                            Some((aid, aname.as_ref(), ams.len()))
                        } else {
                            None
                        }
                    })
                    .collect();
                alias_candidates.sort_by(|a, b| b.2.cmp(&a.2).then_with(|| a.1.cmp(b.1)));
                for (aid, aname, _) in alias_candidates {
                    if let Ty::Union(ams) = self.get(aid)
                        && ams.iter().all(|am| !covered.contains(am))
                    {
                        covered.extend(ams.iter().copied());
                        collapsed_aliases.push(aname);
                    }
                }
                let mut parts: Vec<String> = Vec::with_capacity(ordered.len());
                for aname in collapsed_aliases {
                    parts.push(aname.to_string());
                }
                let mut truncated = false;
                for &m in &ordered {
                    if covered.contains(&m) {
                        continue;
                    }
                    if depth >= 3 && parts.len() >= 4 {
                        truncated = true;
                        break;
                    }
                    let rendered = self.display_inner(m, depth + 1, active, jsdoc);
                    if !parts.contains(&rendered) {
                        parts.push(rendered);
                    }
                }
                if truncated && !jsdoc {
                    parts.push("...".to_string());
                }
                parts.join(" | ")
            }
            Ty::Object(obj) => {
                if let Some(nom) = obj.nominal {
                    let nom_name = self.nominal_name(nom);
                    if nom_name == "ReadonlyArray"
                        && let Some(elem) = obj.number_index
                    {
                        return format!(
                            "ReadonlyArray<{}>",
                            self.display_inner(elem, depth + 1, active, jsdoc)
                        );
                    }
                    return nom_name.to_string();
                }
                if obj.string_index.is_none()
                    && obj.number_index.is_none()
                    && (obj.properties.len() == 1 || obj.properties.len() == 2)
                    && let Some((elem, is_async)) = self.extract_iterable_target_elem(obj)
                {
                    let iter_key = if is_async {
                        "[Symbol.asyncIterator]"
                    } else {
                        "[Symbol.iterator]"
                    };
                    let has_only_iter =
                        obj.properties.len() == 1 && &*obj.properties[0].name == iter_key;
                    let has_iter_and_next = obj.properties.len() == 2
                        && obj.properties.iter().any(|p| &*p.name == iter_key)
                        && obj.properties.iter().any(|p| &*p.name == "next");
                    if has_only_iter || has_iter_and_next {
                        let label = match (has_iter_and_next, is_async) {
                            (true, false) => "IterableIterator",
                            (false, false) => "Iterable",
                            (true, true) => "AsyncIterableIterator",
                            (false, true) => "AsyncIterable",
                        };
                        let clean_elem = match self.get(elem) {
                            Ty::Union(ms)
                                if ms.len() == 2 && ms.contains(&TypeStore::UNDEFINED) =>
                            {
                                ms.iter()
                                    .copied()
                                    .find(|&m| m != TypeStore::UNDEFINED)
                                    .unwrap_or(elem)
                            }
                            _ => elem,
                        };
                        return format!(
                            "{label}<{}>",
                            self.display_inner(clean_elem, depth + 1, active, jsdoc)
                        );
                    }
                }
                if obj.properties.is_empty()
                    && obj.string_index.is_none()
                    && obj.number_index.is_none()
                {
                    return "{}".to_string();
                }
                if depth >= 3 && obj.properties.len() > 3 && !jsdoc {
                    return "{ ... }".to_string();
                }
                let prop_limit = if !jsdoc && depth >= 1 && obj.properties.len() > 12 {
                    12
                } else {
                    obj.properties.len()
                };
                let mut fields = Vec::new();
                for p in &obj.properties[..prop_limit] {
                    let opt = if p.optional { "?" } else { "" };
                    let ro = if p.readonly && !jsdoc {
                        "readonly "
                    } else {
                        ""
                    };
                    fields.push(format!(
                        "{ro}{}{opt}: {}",
                        p.name,
                        self.display_inner(p.ty, depth + 1, active, jsdoc)
                    ));
                }
                if prop_limit < obj.properties.len() {
                    fields.push(format!("+{} more", obj.properties.len() - prop_limit));
                }
                if let Some(idx) = obj.string_index {
                    fields.push(format!(
                        "[key: string]: {}",
                        self.display_inner(idx, depth + 1, active, jsdoc)
                    ));
                }
                if let Some(idx) = obj.number_index {
                    fields.push(format!(
                        "[key: number]: {}",
                        self.display_inner(idx, depth + 1, active, jsdoc)
                    ));
                }
                format!("{{ {} }}", fields.join("; "))
            }
            Ty::Callable(c) => {
                if !c.call_sigs.is_empty() {
                    let first = &c.call_sigs[0];
                    if c.call_sigs.len() == 1 || jsdoc {
                        self.display_fn_sig(first, depth + 1, active, jsdoc)
                    } else {
                        format!(
                            "{} (+{} overloads)",
                            self.display_fn_sig(first, depth + 1, active, jsdoc),
                            c.call_sigs.len() - 1
                        )
                    }
                } else if !c.ctor_sigs.is_empty() {
                    let first = &c.ctor_sigs[0];
                    if c.ctor_sigs.len() == 1 || jsdoc {
                        self.display_fn_sig(first, depth + 1, active, jsdoc)
                    } else {
                        format!(
                            "{} (+{} overloads)",
                            self.display_fn_sig(first, depth + 1, active, jsdoc),
                            c.ctor_sigs.len() - 1
                        )
                    }
                } else if let Some(nom) = c.nominal {
                    self.nominal_name(nom).to_string()
                } else {
                    "() => void".to_string()
                }
            }
            Ty::Array(elem) => {
                let inner = self.display_inner(*elem, depth + 1, active, jsdoc);
                if matches!(self.get(*elem), Ty::Union(_) | Ty::Callable(_)) {
                    format!("({inner})[]")
                } else {
                    format!("{inner}[]")
                }
            }
            Ty::Tuple(items) => {
                let parts: Vec<String> = items
                    .iter()
                    .map(|&i| self.display_inner(i, depth + 1, active, jsdoc))
                    .collect();
                format!("[{}]", parts.join(", "))
            }
            Ty::Promise(inner) => {
                format!(
                    "Promise<{}>",
                    self.display_inner(*inner, depth + 1, active, jsdoc)
                )
            }
            Ty::Map(k, v) => format!(
                "Map<{}, {}>",
                self.display_inner(*k, depth + 1, active, jsdoc),
                self.display_inner(*v, depth + 1, active, jsdoc)
            ),
            Ty::Set(v) => format!("Set<{}>", self.display_inner(*v, depth + 1, active, jsdoc)),
            Ty::TypeParam(idx) => format!("T{}", idx + 1),
        }
    }

    fn display_fn_sig(
        &self,
        sig: &FnSig,
        depth: usize,
        active: &mut Vec<TypeId>,
        jsdoc: bool,
    ) -> String {
        let mut params =
            Vec::with_capacity(sig.params.len() + usize::from(sig.rest_param.is_some()));
        for p in &sig.params {
            let opt = if p.optional { "?" } else { "" };
            params.push(format!(
                "{}{opt}: {}",
                p.name,
                self.display_inner(p.ty, depth, active, jsdoc)
            ));
        }
        if let Some(rest) = sig.rest_param {
            params.push(format!(
                "...args: {}[]",
                self.display_inner(rest, depth, active, jsdoc)
            ));
        }
        let mut out = format!(
            "({}) => {}",
            params.join(", "),
            self.display_inner(sig.ret, depth, active, jsdoc)
        );
        if !sig.throws.is_empty() || !sig.ambient_throws.is_empty() {
            let mut names = Vec::with_capacity(sig.throws.len() + sig.ambient_throws.len());
            for &t in sig.throws.iter().chain(sig.ambient_throws.iter()) {
                let d = self.display_inner(t, depth + 1, active, jsdoc);
                if !names.contains(&d) {
                    names.push(d);
                }
            }
            if !names.is_empty() {
                out.push_str(" throws ");
                out.push_str(&names.join(" | "));
            }
        }
        if !sig.rejects.is_empty() {
            let mut names = Vec::with_capacity(sig.rejects.len());
            for &t in &sig.rejects {
                let d = self.display_inner(t, depth + 1, active, jsdoc);
                if !names.contains(&d) {
                    names.push(d);
                }
            }
            if !names.is_empty() {
                out.push_str(" rejects ");
                out.push_str(&names.join(" | "));
            }
        }
        out
    }
}
