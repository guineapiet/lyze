use lyze_syntax::{JsDocInfo, TypeExpr, extract_leading_jsdoc};

use crate::hir::BindingId;

use super::Lowerer;

impl<'src> Lowerer<'src> {
    pub(super) fn attach_jsdoc(&mut self, binding: BindingId, target_start: u32) {
        if let Some(parsed) = extract_leading_jsdoc(self.source, self.comments, target_start) {
            let info = parsed.info;
            if info.summary.is_some()
                || info.type_ann.is_some()
                || !info.params.is_empty()
                || info.returns.is_some()
                || !info.throws.is_empty()
                || !info.templates.is_empty()
                || info.this_ty.is_some()
                || info.extends_ty.is_some()
                || info.deprecated.is_some()
                || info.readonly
                || info.is_private
                || info.is_abstract
                || info.is_override
                || info.enum_ty.is_some()
            {
                self.hir.binding_jsdoc.push((binding, info));
            }
        }
    }

    pub(super) fn attach_expr_jsdoc(&mut self, expr: crate::hir::ExprId, target_start: u32) {
        if let Some(parsed) = extract_leading_jsdoc(self.source, self.comments, target_start) {
            let info = parsed.info;
            if info.type_ann.is_some()
                || !info.params.is_empty()
                || info.returns.is_some()
                || !info.throws.is_empty()
                || !info.templates.is_empty()
                || info.this_ty.is_some()
                || info.readonly
                || info.is_private
                || info.enum_ty.is_some()
            {
                self.hir.expr_jsdoc.push((expr, info));
            }
        }
    }

    pub(super) fn mark_all_jsdoc_type_refs_read(&mut self) {
        let mut names = Vec::new();
        for (_, info) in &self.hir.binding_jsdoc {
            collect_jsdoc_type_names(info, &mut names);
        }
        for (_, info) in &self.hir.expr_jsdoc {
            collect_jsdoc_type_names(info, &mut names);
        }
        for td in &self.hir.typedefs {
            collect_type_expr_names(&td.ty, &mut names);
        }
        for stmt in &self.hir.stmts {
            if let crate::hir::Stmt::ClassDecl(class) = stmt {
                collect_class_jsdoc_type_names(class, &mut names);
            }
        }
        for expr in &self.hir.exprs {
            if let crate::hir::Expr::Class(class) = expr {
                collect_class_jsdoc_type_names(class, &mut names);
            }
        }
        for name in names {
            if let Some(id) = self.resolve_name(&name, self.root_scope) {
                self.hir.bindings[id.0 as usize].is_read = true;
            }
        }
    }
}

fn collect_class_jsdoc_type_names(class: &crate::hir::ClassData, out: &mut Vec<Box<str>>) {
    if let Some(info) = &class.constructor_jsdoc {
        collect_jsdoc_type_names(info, out);
    }
    for field in &class.fields {
        if let Some(info) = &field.jsdoc {
            collect_jsdoc_type_names(info, out);
        }
    }
    for method in &class.methods {
        if let Some(info) = &method.jsdoc {
            collect_jsdoc_type_names(info, out);
        }
    }
}

fn collect_jsdoc_type_names(info: &JsDocInfo, out: &mut Vec<Box<str>>) {
    if let Some(ty) = &info.type_ann {
        collect_type_expr_names(ty, out);
    }
    for param in &info.params {
        if let Some(ty) = &param.ty {
            collect_type_expr_names(ty, out);
        }
    }
    if let Some(ret) = &info.returns {
        collect_type_expr_names(ret, out);
    }
    for t in &info.throws {
        collect_type_expr_names(t, out);
    }
    if let Some(this_ty) = &info.this_ty {
        collect_type_expr_names(this_ty, out);
    }
}

fn collect_type_expr_names(expr: &TypeExpr, out: &mut Vec<Box<str>>) {
    match expr {
        TypeExpr::Named { name, args } => {
            let root = name.split('.').next().unwrap_or(name);
            if !root.is_empty() {
                out.push(root.into());
            }
            for arg in args {
                collect_type_expr_names(arg, out);
            }
        }
        TypeExpr::Array(inner)
        | TypeExpr::Promise(inner)
        | TypeExpr::Set(inner)
        | TypeExpr::Partial(inner)
        | TypeExpr::Required(inner)
        | TypeExpr::Readonly(inner)
        | TypeExpr::KeyOf(inner) => collect_type_expr_names(inner, out),
        TypeExpr::Map(a, b)
        | TypeExpr::Record(a, b)
        | TypeExpr::Pick(a, b)
        | TypeExpr::Omit(a, b)
        | TypeExpr::IndexedAccess(a, b) => {
            collect_type_expr_names(a, out);
            collect_type_expr_names(b, out);
        }
        TypeExpr::Tuple(items) | TypeExpr::Union(items) | TypeExpr::Intersection(items) => {
            for item in items {
                collect_type_expr_names(item, out);
            }
        }
        TypeExpr::Object {
            props,
            index_sig,
            ctor_sig,
        } => {
            for p in props {
                collect_type_expr_names(&p.ty, out);
            }
            if let Some(idx) = index_sig {
                collect_type_expr_names(idx, out);
            }
            if let Some(ctor) = ctor_sig {
                for p in &ctor.params {
                    collect_type_expr_names(&p.ty, out);
                }
                collect_type_expr_names(&ctor.ret, out);
            }
        }
        TypeExpr::Function(sig) => {
            for p in &sig.params {
                collect_type_expr_names(&p.ty, out);
            }
            collect_type_expr_names(&sig.ret, out);
        }
        TypeExpr::Overloaded(sigs) => {
            for sig in sigs {
                for p in &sig.params {
                    collect_type_expr_names(&p.ty, out);
                }
                collect_type_expr_names(&sig.ret, out);
            }
        }
        TypeExpr::TypePredicate {
            ty: Some(inner), ..
        } => {
            collect_type_expr_names(inner, out);
        }
        TypeExpr::Import { args, .. } => {
            for arg in args {
                collect_type_expr_names(arg, out);
            }
        }
        _ => {}
    }
}
