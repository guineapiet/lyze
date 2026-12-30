use std::collections::HashMap;

use oxc_ast::ast::{
    BindingPattern, FormalParameters, Function, PropertyKey, TSMethodSignature, TSSignature,
    TSType, TSTypeName, TSTypeParameterDeclaration, TSTypeParameterInstantiation,
};

use crate::model::{
    DefLoc, StdlibFnSig, StdlibMember, StdlibParam, StdlibProp, StdlibSourceFile, StdlibType,
};

pub(crate) struct StringPool {
    pub(crate) interned: HashMap<String, u32>,
    pub(crate) strings: Vec<Box<str>>,
}

impl StringPool {
    pub(crate) fn new() -> Self {
        Self {
            interned: HashMap::new(),
            strings: Vec::new(),
        }
    }

    pub(crate) fn intern(&mut self, s: &str) -> u32 {
        if let Some(&id) = self.interned.get(s) {
            return id;
        }
        let id = self.strings.len() as u32;
        self.strings.push(s.into());
        self.interned.insert(s.to_owned(), id);
        id
    }

    pub(crate) fn get(&self, id: u32) -> &str {
        self.strings[id as usize].as_ref()
    }
}

#[derive(Clone)]
pub(crate) struct TypeParamEntry {
    pub(crate) name: String,
    pub(crate) fallback: Option<StdlibType>,
    pub(crate) substitute: bool,
}

pub(crate) fn extend_type_params(
    pool: &mut StringPool,
    outer: &[TypeParamEntry],
    decl: Option<&TSTypeParameterDeclaration<'_>>,
    substitute: bool,
) -> Vec<TypeParamEntry> {
    let mut out = outer.to_vec();
    if let Some(d) = decl {
        for p in &d.params {
            let fallback = p
                .default
                .as_ref()
                .or(p.constraint.as_ref())
                .map(|ty| lower_ts_type_with_ctx(pool, ty, None, outer));
            out.push(TypeParamEntry {
                name: p.name.name.as_str().to_owned(),
                fallback,
                substitute,
            });
        }
    }
    out
}

pub(crate) fn lower_function_sig(pool: &mut StringPool, func: &Function<'_>) -> StdlibFnSig {
    let tps = extend_type_params(pool, &[], func.type_parameters.as_deref(), false);
    let params = lower_formal_params(pool, &func.params, &tps);
    let ret = func
        .return_type
        .as_ref()
        .map(|r| lower_ts_type_with_ctx(pool, &r.type_annotation, None, &tps))
        .unwrap_or(StdlibType::Void);
    StdlibFnSig {
        params,
        ret: Box::new(ret),
    }
}

pub(crate) fn lower_method_sig(
    pool: &mut StringPool,
    method: &TSMethodSignature<'_>,
    outer_tps: &[TypeParamEntry],
) -> StdlibFnSig {
    let tps = extend_type_params(pool, outer_tps, method.type_parameters.as_deref(), false);
    let params = lower_formal_params(pool, &method.params, &tps);
    let ret = method
        .return_type
        .as_ref()
        .map(|r| lower_ts_type_with_ctx(pool, &r.type_annotation, None, &tps))
        .unwrap_or(StdlibType::Any);
    StdlibFnSig {
        params,
        ret: Box::new(ret),
    }
}

pub(crate) fn lower_formal_params(
    pool: &mut StringPool,
    params: &FormalParameters<'_>,
    tps: &[TypeParamEntry],
) -> Vec<StdlibParam> {
    let mut out = Vec::with_capacity(params.items.len() + usize::from(params.rest.is_some()));
    for item in &params.items {
        let name_str = match &item.pattern {
            BindingPattern::BindingIdentifier(id) => id.name.as_str(),
            _ => "arg",
        };
        let name = pool.intern(name_str);
        let ty = item
            .type_annotation
            .as_ref()
            .map(|a| lower_ts_type_with_ctx(pool, &a.type_annotation, None, tps))
            .unwrap_or(StdlibType::Any);
        out.push(StdlibParam {
            name,
            ty,
            optional: item.optional,
            is_rest: false,
        });
    }
    if let Some(rest) = &params.rest {
        let name_str = match &rest.rest.argument {
            BindingPattern::BindingIdentifier(id) => id.name.as_str(),
            _ => "args",
        };
        let name = pool.intern(name_str);
        let ty = rest
            .type_annotation
            .as_ref()
            .map(|a| lower_ts_type_with_ctx(pool, &a.type_annotation, None, tps))
            .unwrap_or(StdlibType::Array(Box::new(StdlibType::Any)));
        out.push(StdlibParam {
            name,
            ty,
            optional: false,
            is_rest: true,
        });
    }
    out
}

pub(crate) fn lower_ts_type(
    pool: &mut StringPool,
    ty: &TSType<'_>,
    tps: &[TypeParamEntry],
) -> StdlibType {
    lower_ts_type_with_ctx(pool, ty, None, tps)
}

pub(crate) fn lower_ts_type_with_ctx(
    pool: &mut StringPool,
    ty: &TSType<'_>,
    ctx: Option<(&str, u16)>,
    tps: &[TypeParamEntry],
) -> StdlibType {
    match ty {
        TSType::TSStringKeyword(_) => StdlibType::String,
        TSType::TSNumberKeyword(_) => StdlibType::Number,
        TSType::TSBooleanKeyword(_) => StdlibType::Boolean,
        TSType::TSBigIntKeyword(_) => StdlibType::BigInt,
        TSType::TSSymbolKeyword(_) => StdlibType::Symbol,
        TSType::TSAnyKeyword(_) => StdlibType::Any,
        TSType::TSUnknownKeyword(_) => StdlibType::Unknown,
        TSType::TSVoidKeyword(_) => StdlibType::Void,
        TSType::TSNeverKeyword(_) => StdlibType::Never,
        TSType::TSNullKeyword(_) => StdlibType::Null,
        TSType::TSUndefinedKeyword(_) => StdlibType::Undefined,
        TSType::TSThisType(_) => StdlibType::This,
        TSType::TSObjectKeyword(_) => StdlibType::Named(pool.intern("object")),
        TSType::TSLiteralType(lit) => match &lit.literal {
            oxc_ast::ast::TSLiteral::StringLiteral(s) => s
                .value
                .as_str()
                .map(|v| StdlibType::StringLit(pool.intern(v)))
                .unwrap_or(StdlibType::String),
            oxc_ast::ast::TSLiteral::NumericLiteral(n) => StdlibType::NumberLit(n.value.to_bits()),
            oxc_ast::ast::TSLiteral::BooleanLiteral(b) => StdlibType::BoolLit(b.value),
            _ => StdlibType::Any,
        },
        TSType::TSArrayType(arr) => StdlibType::Array(Box::new(lower_ts_type_with_ctx(
            pool,
            &arr.element_type,
            ctx,
            tps,
        ))),
        TSType::TSTupleType(tup) => {
            let elems = tup
                .element_types
                .iter()
                .filter_map(|e| e.as_ts_type())
                .map(|t| lower_ts_type_with_ctx(pool, t, ctx, tps))
                .collect();
            StdlibType::Tuple(elems)
        }
        TSType::TSUnionType(u) => {
            let elems = u
                .types
                .iter()
                .map(|t| lower_ts_type_with_ctx(pool, t, ctx, tps))
                .collect();
            StdlibType::Union(elems)
        }
        TSType::TSParenthesizedType(p) => {
            lower_ts_type_with_ctx(pool, &p.type_annotation, ctx, tps)
        }
        TSType::TSTypeOperatorType(op) => {
            lower_ts_type_with_ctx(pool, &op.type_annotation, ctx, tps)
        }
        TSType::TSTypeReference(r) => {
            lower_type_ref(pool, &r.type_name, r.type_arguments.as_deref(), tps)
        }
        TSType::TSFunctionType(f) => {
            let inner_tps = extend_type_params(pool, tps, f.type_parameters.as_deref(), false);
            let params = lower_formal_params(pool, &f.params, &inner_tps);
            let ret = lower_ts_type_with_ctx(pool, &f.return_type.type_annotation, ctx, &inner_tps);
            StdlibType::Fn(StdlibFnSig {
                params,
                ret: Box::new(ret),
            })
        }
        TSType::TSTypeLiteral(lit) => {
            let mut props = Vec::new();
            let mut ctor_sigs = Vec::new();
            let mut index_val = None;
            for member in &lit.members {
                match member {
                    TSSignature::TSPropertySignature(p) => {
                        if let Some(name_str) = property_key_name(&p.key) {
                            let name = pool.intern(&name_str);
                            let ty = p
                                .type_annotation
                                .as_ref()
                                .map(|a| lower_ts_type_with_ctx(pool, &a.type_annotation, ctx, tps))
                                .unwrap_or(StdlibType::Any);
                            let (doc, def) = match ctx {
                                Some((source, file_idx)) => (
                                    extract_leading_jsdoc(source, p.span.start)
                                        .map(|d| pool.intern(&d)),
                                    Some(DefLoc {
                                        file_idx,
                                        start: p.span.start,
                                        end: p.span.end,
                                    }),
                                ),
                                None => (None, None),
                            };
                            props.push(StdlibProp {
                                name,
                                ty,
                                optional: p.optional,
                                readonly: p.readonly,
                                doc,
                                def,
                            });
                        }
                    }
                    TSSignature::TSMethodSignature(m) => {
                        if let Some(name_str) = property_key_name(&m.key) {
                            let name = pool.intern(&name_str);
                            let sig = lower_method_sig(pool, m, tps);
                            let (doc, def) = match ctx {
                                Some((source, file_idx)) => (
                                    extract_leading_jsdoc(source, m.span.start)
                                        .map(|d| pool.intern(&d)),
                                    Some(DefLoc {
                                        file_idx,
                                        start: m.span.start,
                                        end: m.span.end,
                                    }),
                                ),
                                None => (None, None),
                            };
                            props.push(StdlibProp {
                                name,
                                ty: StdlibType::Fn(sig),
                                optional: m.optional,
                                readonly: false,
                                doc,
                                def,
                            });
                        }
                    }
                    TSSignature::TSConstructSignatureDeclaration(ctor) => {
                        let inner_tps =
                            extend_type_params(pool, tps, ctor.type_parameters.as_deref(), false);
                        let params = lower_formal_params(pool, &ctor.params, &inner_tps);
                        let ret = ctor
                            .return_type
                            .as_ref()
                            .map(|r| {
                                lower_ts_type_with_ctx(pool, &r.type_annotation, ctx, &inner_tps)
                            })
                            .unwrap_or(StdlibType::Any);
                        ctor_sigs.push(StdlibFnSig {
                            params,
                            ret: Box::new(ret),
                        });
                    }
                    TSSignature::TSIndexSignature(idx) => {
                        index_val = Some(lower_ts_type_with_ctx(
                            pool,
                            &idx.type_annotation.type_annotation,
                            ctx,
                            tps,
                        ));
                    }
                    _ => {}
                }
            }
            if !ctor_sigs.is_empty() {
                return StdlibType::CtorObject { props, ctor_sigs };
            }
            if props.is_empty()
                && let Some(val_ty) = index_val
            {
                return StdlibType::IndexRecord(Box::new(val_ty));
            }
            StdlibType::Object(props)
        }
        TSType::TSTypeQuery(q) => {
            if let oxc_ast::ast::TSTypeQueryExprName::IdentifierReference(id) = &q.expr_name {
                StdlibType::Named(pool.intern(id.name.as_str()))
            } else {
                StdlibType::Any
            }
        }
        _ => StdlibType::Any,
    }
}

fn lower_type_ref(
    pool: &mut StringPool,
    type_name: &TSTypeName<'_>,
    type_args: Option<&TSTypeParameterInstantiation<'_>>,
    tps: &[TypeParamEntry],
) -> StdlibType {
    let name = ts_type_name_str(type_name);
    if type_args.is_none()
        && let TSTypeName::IdentifierReference(_) = type_name
        && let Some(idx) = tps.iter().rposition(|p| p.name == name)
        && idx < 256
    {
        if tps[idx].substitute
            && let Some(fb) = &tps[idx].fallback
        {
            return fb.clone();
        }
        return StdlibType::TypeParam(idx as u8);
    }
    if let Some(args) = type_args {
        match name.as_str() {
            "Readonly" | "Partial" | "Required" => {
                if let Some(first) = args.params.first() {
                    let inner = lower_ts_type(pool, first, tps);
                    if matches!(inner, StdlibType::TypeParam(_)) {
                        return inner;
                    }
                }
            }
            "Array" | "ReadonlyArray" => {
                let elem = args
                    .params
                    .first()
                    .map(|t| lower_ts_type(pool, t, tps))
                    .unwrap_or(StdlibType::Any);
                return StdlibType::Array(Box::new(elem));
            }
            "Promise" | "PromiseLike" => {
                let inner = args
                    .params
                    .first()
                    .map(|t| lower_ts_type(pool, t, tps))
                    .unwrap_or(StdlibType::Void);
                return StdlibType::Promise(Box::new(inner));
            }
            "Map" | "ReadonlyMap" => {
                let k = args
                    .params
                    .first()
                    .map(|t| lower_ts_type(pool, t, tps))
                    .unwrap_or(StdlibType::Any);
                let v = args
                    .params
                    .get(1)
                    .map(|t| lower_ts_type(pool, t, tps))
                    .unwrap_or(StdlibType::Any);
                return StdlibType::Map(Box::new(k), Box::new(v));
            }
            "Set" | "ReadonlySet" => {
                let elem = args
                    .params
                    .first()
                    .map(|t| lower_ts_type(pool, t, tps))
                    .unwrap_or(StdlibType::Any);
                return StdlibType::Set(Box::new(elem));
            }
            "Record" => {
                let v = args
                    .params
                    .get(1)
                    .map(|t| lower_ts_type(pool, t, tps))
                    .unwrap_or(StdlibType::Any);
                return StdlibType::IndexRecord(Box::new(v));
            }
            _ => {}
        }
    }
    StdlibType::Named(pool.intern(&name))
}

pub(crate) fn merge_fn_type(existing: StdlibType, sig: StdlibFnSig) -> StdlibType {
    match existing {
        StdlibType::Fn(first) => StdlibType::Overloaded(vec![first, sig]),
        StdlibType::Overloaded(mut sigs) => {
            sigs.push(sig);
            StdlibType::Overloaded(sigs)
        }
        _ => StdlibType::Fn(sig),
    }
}

pub(crate) fn merge_member(members: &mut Vec<StdlibMember>, incoming: StdlibMember) {
    if let Some(existing) = members.iter_mut().find(|m| m.name == incoming.name) {
        if existing.doc.is_none() {
            existing.doc = incoming.doc;
        }
        match incoming.ty {
            StdlibType::Fn(sig) => {
                existing.ty =
                    merge_fn_type(std::mem::replace(&mut existing.ty, StdlibType::Any), sig);
            }
            other => {
                if matches!(existing.ty, StdlibType::Any) {
                    existing.ty = other;
                }
            }
        }
    } else {
        members.push(incoming);
    }
}

pub(crate) fn property_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().to_owned()),
        PropertyKey::StaticStringLiteral(s) | PropertyKey::StringLiteral(s) => {
            s.value.as_str().map(str::to_owned)
        }
        PropertyKey::StaticNumericLiteral(n) | PropertyKey::NumericLiteral(n) => {
            Some(n.raw.as_ref()?.to_string())
        }
        _ => None,
    }
}

pub(crate) fn ts_type_name_str(name: &TSTypeName<'_>) -> String {
    match name {
        TSTypeName::IdentifierReference(id) => id.name.as_str().to_owned(),
        TSTypeName::QualifiedName(q) => format!("{}.{}", ts_type_name_str(&q.left), q.right.name),
        TSTypeName::ThisExpression(_) => "this".to_owned(),
    }
}

pub(crate) fn extract_leading_jsdoc(source: &str, start: u32) -> Option<String> {
    let bytes = source.as_bytes();
    let mut end = (start as usize).min(bytes.len());
    while end > 0 && bytes[end - 1].is_ascii_whitespace() {
        end -= 1;
    }
    if end < 5 || &bytes[end - 2..end] != b"*/" {
        return None;
    }
    let slice = &source[..end - 2];
    let open = slice.rfind("/**")?;
    let between = &slice[open + 3..];
    if between.contains("*/") {
        return None;
    }
    let cleaned = clean_jsdoc(between);
    (!cleaned.is_empty()).then_some(cleaned)
}

fn clean_jsdoc(raw: &str) -> String {
    let normalized = raw.replace("\r\n", "\n");
    let mut lines: Vec<&str> = Vec::new();
    for line in normalized.split('\n') {
        let trimmed = line.trim_start();
        let stripped = if let Some(rest) = trimmed.strip_prefix('*') {
            rest.strip_prefix(' ').unwrap_or(rest)
        } else {
            trimmed
        };
        lines.push(stripped.trim_end());
    }
    while lines.first().is_some_and(|l| l.is_empty()) {
        lines.remove(0);
    }
    while lines.last().is_some_and(|l| l.is_empty()) {
        lines.pop();
    }
    lines.join("\n")
}

pub(crate) fn fnv1a_bundle_hash(files: &[StdlibSourceFile]) -> u64 {
    let mut hash = 0xcbf29ce484222325u64;
    for f in files {
        for &b in f.name.as_bytes() {
            hash ^= u64::from(b);
            hash = hash.wrapping_mul(0x100000001b3);
        }
        for &b in &(f.bytes.len() as u64).to_le_bytes() {
            hash ^= u64::from(b);
            hash = hash.wrapping_mul(0x100000001b3);
        }
        for &b in f.bytes.iter().step_by(64) {
            hash ^= u64::from(b);
            hash = hash.wrapping_mul(0x100000001b3);
        }
    }
    hash
}
