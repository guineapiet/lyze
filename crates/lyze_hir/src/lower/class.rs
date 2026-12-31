use lyze_syntax::{TextSpan, extract_leading_jsdoc};
use oxc_ast::ast::{Class, ClassElement, FormalParameters, Function, MethodDefinitionKind};
use oxc_span::GetSpan;

use crate::hir::{
    BindingKind, ClassData, ClassField, ClassMethod, ClassMethodKind, FunctionData, ParamData,
    ScopeId, ScopeKind,
};

use super::{Lowerer, property_key_static_name};

impl<'src> Lowerer<'src> {
    pub(super) fn visit_function(
        &mut self,
        func: &Function<'_>,
        is_expr: bool,
        is_concise_method: bool,
    ) -> FunctionData {
        let has_use_strict = func.body.as_ref().is_some_and(|b| {
            b.directives
                .iter()
                .any(|d| d.directive.as_str() == "use strict")
        });

        let prev = self.current_scope;
        let fn_scope = self.push_scope(ScopeKind::Function, has_use_strict);

        let name = if is_expr {
            func.id.as_ref().map(|ident| {
                let id = self.declare_binding(fn_scope, ident, BindingKind::Function, 0);
                self.hir.bindings[id.0 as usize].is_read = true;
                id
            })
        } else {
            func.id.as_ref().and_then(|ident| {
                self.predeclared
                    .get(&(ident.span.start, ident.span.end))
                    .copied()
            })
        };

        let params = self.visit_formal_params(&func.params, fn_scope);

        let body = if let Some(body) = &func.body {
            self.hoist_stmt_list(&body.statements, fn_scope, true);
            self.visit_stmt_list(&body.statements)
        } else {
            Vec::new()
        };

        self.pop_scope(prev);

        FunctionData {
            name,
            params,
            body,
            expr_body: None,
            is_async: func.r#async,
            is_generator: func.generator,
            is_arrow: false,
            is_concise_method,
            is_getter: false,
        }
    }

    pub(super) fn visit_formal_params(
        &mut self,
        params: &FormalParameters<'_>,
        fn_scope: ScopeId,
    ) -> Vec<ParamData> {
        let mut group = Vec::new();
        let mut param_data =
            Vec::with_capacity(params.items.len() + usize::from(params.rest.is_some()));
        for param in &params.items {
            let (binding, pattern_default, lowered_pat) = self.declare_pattern_immediate(
                &param.pattern,
                fn_scope,
                BindingKind::Param,
                &mut group,
            );
            let default = param
                .initializer
                .as_ref()
                .map(|init| self.visit_expr(init))
                .or(pattern_default);
            param_data.push(ParamData {
                binding,
                pattern: binding.is_none().then_some(lowered_pat),
                default,
                is_rest: false,
            });
        }
        if let Some(rest) = &params.rest {
            let (binding, default, lowered_pat) = self.declare_pattern_immediate(
                &rest.rest.argument,
                fn_scope,
                BindingKind::Param,
                &mut group,
            );
            param_data.push(ParamData {
                binding,
                pattern: binding.is_none().then_some(lowered_pat),
                default,
                is_rest: true,
            });
        }
        if !group.is_empty() {
            self.hir.param_groups.push(group);
        }
        param_data
    }

    pub(super) fn visit_class(&mut self, class: &Class<'_>, is_expr: bool) -> ClassData {
        let super_class = class
            .heritage
            .as_ref()
            .map(|h| self.visit_expr(&h.expression));

        let prev = self.current_scope;
        let class_scope = self.push_scope(ScopeKind::Class, true);
        let name = if is_expr {
            class.id.as_ref().map(|ident| {
                let id = self.declare_binding(class_scope, ident, BindingKind::Class, 0);
                self.hir.bindings[id.0 as usize].is_read = true;
                id
            })
        } else {
            class.id.as_ref().and_then(|ident| {
                self.predeclared
                    .get(&(ident.span.start, ident.span.end))
                    .copied()
            })
        };

        let mut constructor = None;
        let mut constructor_jsdoc = None;
        let mut methods = Vec::new();
        let mut fields = Vec::new();
        let mut static_blocks = Vec::new();

        for elem in &class.body.body {
            match elem {
                ClassElement::StaticBlock(block) => {
                    let prev_inner = self.current_scope;
                    let static_scope = self.push_scope(ScopeKind::StaticBlock, true);
                    self.hoist_stmt_list(&block.body, static_scope, true);
                    let stmts = self.visit_stmt_list(&block.body);
                    static_blocks.push(stmts);
                    self.pop_scope(prev_inner);
                }
                ClassElement::MethodDefinition(method) => {
                    self.visit_property_key(&method.key);
                    let func = self.visit_function(&method.value, false, true);
                    if method.kind == MethodDefinitionKind::Constructor {
                        constructor = Some(func);
                        constructor_jsdoc =
                            extract_leading_jsdoc(self.source, self.comments, method.span.start)
                                .map(|p| Box::new(p.info));
                    } else {
                        let method_name = property_key_static_name(&method.key).unwrap_or_default();
                        let kind = match method.kind {
                            MethodDefinitionKind::Get => ClassMethodKind::Get,
                            MethodDefinitionKind::Set => ClassMethodKind::Set,
                            _ => ClassMethodKind::Method,
                        };
                        let jsdoc =
                            extract_leading_jsdoc(self.source, self.comments, method.span.start)
                                .map(|p| p.info);
                        let span_id = self.source_map.class_member_spans.len() as u32;
                        self.source_map
                            .class_member_spans
                            .push(TextSpan::from(method.key.span()));
                        methods.push(ClassMethod {
                            name: method_name,
                            kind,
                            func,
                            is_static: method.r#static,
                            jsdoc,
                            span_id,
                        });
                    }
                }
                ClassElement::PropertyDefinition(prop) => {
                    self.visit_property_key(&prop.key);
                    let init = prop.value.as_ref().map(|val| self.visit_expr(val));
                    let field_name = property_key_static_name(&prop.key).unwrap_or_default();
                    let jsdoc = extract_leading_jsdoc(self.source, self.comments, prop.span.start)
                        .map(|p| p.info);
                    let span_id = self.source_map.class_member_spans.len() as u32;
                    self.source_map
                        .class_member_spans
                        .push(TextSpan::from(prop.key.span()));
                    fields.push(ClassField {
                        name: field_name,
                        init,
                        is_static: prop.r#static,
                        jsdoc,
                        span_id,
                    });
                }
                ClassElement::AccessorProperty(acc) => {
                    self.visit_property_key(&acc.key);
                    let init = acc.value.as_ref().map(|val| self.visit_expr(val));
                    let field_name = property_key_static_name(&acc.key).unwrap_or_default();
                    let jsdoc = extract_leading_jsdoc(self.source, self.comments, acc.span.start)
                        .map(|p| p.info);
                    let span_id = self.source_map.class_member_spans.len() as u32;
                    self.source_map
                        .class_member_spans
                        .push(TextSpan::from(acc.key.span()));
                    fields.push(ClassField {
                        name: field_name,
                        init,
                        is_static: acc.r#static,
                        jsdoc,
                        span_id,
                    });
                }
                _ => {}
            }
        }

        self.pop_scope(prev);

        if !is_expr
            && let Some(ident) = &class.id
            && let Some(&id) = self.predeclared.get(&(ident.span.start, ident.span.end))
        {
            let end_order = self.next_order();
            self.hir.bindings[id.0 as usize].init_end_order = end_order;
        }

        ClassData {
            name,
            super_class,
            constructor,
            constructor_jsdoc,
            methods,
            fields,
            static_blocks,
        }
    }
}
