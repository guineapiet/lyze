use super::{DynamicReason, FnSig, Ty, TypeId, TypeStore};

impl TypeStore {
    pub fn display(&self, id: TypeId) -> String {
        self.display_inner(id, 0)
    }

    fn display_inner(&self, id: TypeId, depth: usize) -> String {
        if depth > 6 {
            return "...".to_string();
        }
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
            Ty::Error => "error".to_string(),
            Ty::Dynamic(DynamicReason::UnannotatedParam) => "any /* unannotated */".to_string(),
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
            Ty::StringLiteral(s) => format!("\"{s}\""),
            Ty::BoolLiteral(b) => {
                if *b {
                    "true".to_string()
                } else {
                    "false".to_string()
                }
            }
            Ty::RefinedNumber(nd) => nd.display(false),
            Ty::RefinedString(sd) => sd.display(),
            Ty::RefinedBigInt(bd) => bd.display(),
            Ty::RefinedSymbol(sd) => sd.display(),
            Ty::Union(members) => {
                let mut ordered: Vec<TypeId> = members.clone();
                ordered.sort_by_key(|&m| match self.get(m) {
                    Ty::Null => 1u8,
                    Ty::Undefined => 2u8,
                    _ => 0u8,
                });
                let parts: Vec<String> = ordered
                    .iter()
                    .map(|&m| self.display_inner(m, depth + 1))
                    .collect();
                parts.join(" | ")
            }
            Ty::Object(obj) => {
                if let Some(nom) = obj.nominal {
                    return self.nominal_name(nom).to_string();
                }
                if obj.properties.is_empty()
                    && obj.string_index.is_none()
                    && obj.number_index.is_none()
                {
                    return "{}".to_string();
                }
                let mut fields = Vec::new();
                for p in &obj.properties {
                    let opt = if p.optional { "?" } else { "" };
                    let ro = if p.readonly { "readonly " } else { "" };
                    fields.push(format!(
                        "{ro}{}{opt}: {}",
                        p.name,
                        self.display_inner(p.ty, depth + 1)
                    ));
                }
                if let Some(idx) = obj.string_index {
                    fields.push(format!(
                        "[key: string]: {}",
                        self.display_inner(idx, depth + 1)
                    ));
                }
                if let Some(idx) = obj.number_index {
                    fields.push(format!(
                        "[key: number]: {}",
                        self.display_inner(idx, depth + 1)
                    ));
                }
                format!("{{ {} }}", fields.join("; "))
            }
            Ty::Callable(c) => {
                if !c.call_sigs.is_empty() {
                    let first = &c.call_sigs[0];
                    if c.call_sigs.len() == 1 {
                        self.display_fn_sig(first, depth + 1)
                    } else {
                        format!(
                            "{} (+{} overloads)",
                            self.display_fn_sig(first, depth + 1),
                            c.call_sigs.len() - 1
                        )
                    }
                } else if !c.ctor_sigs.is_empty() {
                    let first = &c.ctor_sigs[0];
                    if c.ctor_sigs.len() == 1 {
                        self.display_fn_sig(first, depth + 1)
                    } else {
                        format!(
                            "{} (+{} overloads)",
                            self.display_fn_sig(first, depth + 1),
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
                let inner = self.display_inner(*elem, depth + 1);
                if matches!(self.get(*elem), Ty::Union(_) | Ty::Callable(_)) {
                    format!("({inner})[]")
                } else {
                    format!("{inner}[]")
                }
            }
            Ty::Tuple(items) => {
                let parts: Vec<String> = items
                    .iter()
                    .map(|&i| self.display_inner(i, depth + 1))
                    .collect();
                format!("[{}]", parts.join(", "))
            }
            Ty::Promise(inner) => format!("Promise<{}>", self.display_inner(*inner, depth + 1)),
            Ty::Map(k, v) => format!(
                "Map<{}, {}>",
                self.display_inner(*k, depth + 1),
                self.display_inner(*v, depth + 1)
            ),
            Ty::Set(v) => format!("Set<{}>", self.display_inner(*v, depth + 1)),
            Ty::TypeParam(idx) => format!("T{idx}"),
        }
    }

    fn display_fn_sig(&self, sig: &FnSig, depth: usize) -> String {
        let mut params =
            Vec::with_capacity(sig.params.len() + usize::from(sig.rest_param.is_some()));
        for p in &sig.params {
            let opt = if p.optional { "?" } else { "" };
            params.push(format!(
                "{}{opt}: {}",
                p.name,
                self.display_inner(p.ty, depth)
            ));
        }
        if let Some(rest) = sig.rest_param {
            params.push(format!("...args: {}[]", self.display_inner(rest, depth)));
        }
        format!(
            "({}) => {}",
            params.join(", "),
            self.display_inner(sig.ret, depth)
        )
    }
}
