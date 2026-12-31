use lyze_syntax::TextSpan;
use oxc_ast::ast::{
    BindingIdentifier, Declaration, ExportDefaultDeclarationKind, ExportNamedDeclaration,
    Expression, ForStatementInit, ForStatementLeft, ImportDeclarationSpecifier, Statement,
    VariableDeclaration, VariableDeclarationKind,
};
use oxc_span::GetSpan;

use crate::hir::{
    AssignTarget, BindingId, BindingKind, ExprId, ImportSpec, Pattern, ReferenceData, ScopeKind,
    Stmt, StmtId, SwitchCase, VarDeclarator,
};

use super::hoist::{is_hoisted_or_noop, stmt_definitely_terminates};
use super::{Lowerer, binding_kind_from_var_decl, string_literal_value};

impl<'src> Lowerer<'src> {
    pub(super) fn visit_stmt_list(&mut self, stmts: &[Statement<'_>]) -> Vec<StmtId> {
        let mut terminated = false;
        let mut reported_unreachable = false;
        let mut out = Vec::with_capacity(stmts.len());

        for stmt in stmts {
            if terminated && !reported_unreachable && !is_hoisted_or_noop(stmt) {
                reported_unreachable = true;
                let end = stmts.last().map_or(stmt.span().end, |s| s.span().end);
                self.source_map
                    .unreachable_spans
                    .push(TextSpan::new(stmt.span().start, end));
                self.hir.unreachable_count = self.hir.unreachable_count.saturating_add(1);
            }
            out.push(self.visit_stmt(stmt));
            if !terminated && stmt_definitely_terminates(stmt) {
                terminated = true;
            }
        }
        out
    }

    pub(super) fn visit_stmt(&mut self, stmt: &Statement<'_>) -> StmtId {
        if self.recursion_depth >= super::MAX_RECURSION_DEPTH {
            return self.alloc_stmt(Stmt::Empty, TextSpan::from(stmt.span()));
        }
        self.recursion_depth += 1;
        let id = self.visit_stmt_inner(stmt);
        self.recursion_depth -= 1;
        id
    }

    fn visit_stmt_inner(&mut self, stmt: &Statement<'_>) -> StmtId {
        let span = TextSpan::from(stmt.span());
        let lowered = match stmt {
            Statement::BlockStatement(block) => {
                let prev = self.current_scope;
                let scope = self.push_scope(ScopeKind::Block, false);
                self.hoist_stmt_list(&block.body, scope, false);
                let stmts = self.visit_stmt_list(&block.body);
                self.pop_scope(prev);
                Stmt::Block(stmts)
            }
            Statement::VariableDeclaration(decl) => {
                let (declarators, kind) = self.visit_var_decl(decl, Some(decl.span.start));
                Stmt::VarDecl { declarators, kind }
            }
            Statement::FunctionDeclaration(func) => {
                let data = self.visit_function(func, false, false);
                if let Some(b) = data.name {
                    self.attach_jsdoc(b, func.span.start);
                }
                Stmt::FunctionDecl(data)
            }
            Statement::ClassDeclaration(class) => {
                let data = self.visit_class(class, false);
                if let Some(b) = data.name {
                    self.attach_jsdoc(b, class.span.start);
                }
                Stmt::ClassDecl(data)
            }
            Statement::ExpressionStatement(expr_stmt) => {
                let expr = self.visit_expr(&expr_stmt.expression);
                self.attach_expr_jsdoc(expr, expr_stmt.span.start);
                Stmt::Expr(expr)
            }
            Statement::ReturnStatement(ret) => {
                let arg = ret.argument.as_ref().map(|a| self.visit_expr(a));
                Stmt::Return(arg)
            }
            Statement::ThrowStatement(throw) => {
                let arg = self.visit_expr(&throw.argument);
                Stmt::Throw(arg)
            }
            Statement::IfStatement(if_stmt) => {
                let test = self.visit_expr(&if_stmt.test);
                let consequent = self.visit_stmt(&if_stmt.consequent);
                let alternate = if_stmt.alternate.as_ref().map(|alt| self.visit_stmt(alt));
                Stmt::If {
                    test,
                    consequent,
                    alternate,
                }
            }
            Statement::SwitchStatement(switch) => {
                let discriminant = self.visit_expr(&switch.discriminant);
                let prev = self.current_scope;
                let scope = self.push_scope(ScopeKind::Switch, false);
                let all_stmts: Vec<&Statement<'_>> = switch
                    .cases
                    .iter()
                    .flat_map(|c| c.consequent.iter())
                    .collect();
                let fn_scope = self.scope_data(scope).fn_scope;
                let is_strict = self.scope_data(scope).is_strict;
                for s in all_stmts {
                    match s {
                        Statement::VariableDeclaration(decl) => {
                            self.hoist_var_decl(decl, scope, fn_scope);
                        }
                        Statement::FunctionDeclaration(func) => {
                            if let Some(ident) = &func.id {
                                let target = if is_strict { scope } else { fn_scope };
                                let id =
                                    self.declare_binding(target, ident, BindingKind::Function, 0);
                                self.predeclared
                                    .insert((ident.span.start, ident.span.end), id);
                            }
                        }
                        Statement::ClassDeclaration(class) => {
                            if let Some(ident) = &class.id {
                                let id = self.declare_binding(
                                    scope,
                                    ident,
                                    BindingKind::Class,
                                    u32::MAX,
                                );
                                self.predeclared
                                    .insert((ident.span.start, ident.span.end), id);
                            }
                        }
                        _ => {}
                    }
                }
                let mut cases = Vec::with_capacity(switch.cases.len());
                for case in &switch.cases {
                    let test = case.test.as_ref().map(|t| self.visit_expr(t));
                    let stmts = self.visit_stmt_list(&case.consequent);
                    cases.push(SwitchCase { test, stmts });
                }
                self.pop_scope(prev);
                Stmt::Switch {
                    discriminant,
                    cases,
                }
            }
            Statement::ForStatement(for_stmt) => {
                let prev = self.current_scope;
                let has_lexical_init = matches!(
                    &for_stmt.init,
                    Some(ForStatementInit::VariableDeclaration(d))
                        if d.kind != VariableDeclarationKind::Var
                );
                let init = if has_lexical_init {
                    let scope = self.push_scope(ScopeKind::For, false);
                    if let Some(ForStatementInit::VariableDeclaration(decl)) = &for_stmt.init {
                        let fn_scope = self.scope_data(scope).fn_scope;
                        self.hoist_var_decl(decl, scope, fn_scope);
                        let init_span = TextSpan::from(decl.span);
                        let (declarators, kind) = self.visit_var_decl(decl, None);
                        Some(self.alloc_stmt(Stmt::VarDecl { declarators, kind }, init_span))
                    } else {
                        None
                    }
                } else if let Some(init) = &for_stmt.init {
                    match init {
                        ForStatementInit::VariableDeclaration(decl) => {
                            let init_span = TextSpan::from(decl.span);
                            let (declarators, kind) = self.visit_var_decl(decl, None);
                            Some(self.alloc_stmt(Stmt::VarDecl { declarators, kind }, init_span))
                        }
                        _ => init.as_expression().map(|expr| {
                            let init_span = TextSpan::from(expr.span());
                            let expr_id = self.visit_expr(expr);
                            self.alloc_stmt(Stmt::Expr(expr_id), init_span)
                        }),
                    }
                } else {
                    None
                };
                let test = for_stmt.test.as_ref().map(|t| self.visit_expr(t));
                let update = for_stmt.update.as_ref().map(|u| self.visit_expr(u));
                let body = self.visit_stmt(&for_stmt.body);
                self.pop_scope(prev);
                Stmt::For {
                    init,
                    test,
                    update,
                    body,
                }
            }
            Statement::ForInStatement(for_in) => {
                let prev = self.current_scope;
                let (binding, pattern, is_decl, right) =
                    self.visit_for_left_and_right(&for_in.left, &for_in.right);
                let body = self.visit_stmt(&for_in.body);
                self.pop_scope(prev);
                Stmt::ForIn {
                    binding,
                    pattern,
                    is_decl,
                    right,
                    body,
                }
            }
            Statement::ForOfStatement(for_of) => {
                let prev = self.current_scope;
                let (binding, pattern, is_decl, right) =
                    self.visit_for_left_and_right(&for_of.left, &for_of.right);
                let body = self.visit_stmt(&for_of.body);
                self.pop_scope(prev);
                Stmt::ForOf {
                    binding,
                    pattern,
                    is_decl,
                    right,
                    is_await: for_of.r#await,
                    body,
                }
            }
            Statement::WhileStatement(w) => {
                let test = self.visit_expr(&w.test);
                let body = self.visit_stmt(&w.body);
                Stmt::While { test, body }
            }
            Statement::DoWhileStatement(dw) => {
                let body = self.visit_stmt(&dw.body);
                let test = self.visit_expr(&dw.test);
                Stmt::DoWhile { body, test }
            }
            Statement::LabeledStatement(l) => {
                let label: Box<str> = l.label.name.as_str().into();
                let body = self.visit_stmt(&l.body);
                Stmt::Labeled { label, body }
            }
            Statement::WithStatement(w) => {
                let obj_expr = self.visit_expr(&w.object);
                self.hir.with_stmt_exprs.push(obj_expr);
                return self.visit_stmt(&w.body);
            }
            Statement::TryStatement(t) => {
                let prev = self.current_scope;
                let block_scope = self.push_scope(ScopeKind::Block, false);
                self.hoist_stmt_list(&t.block.body, block_scope, false);
                let block = self.visit_stmt_list(&t.block.body);
                self.pop_scope(prev);

                let (catch_param, catch_body) = if let Some(handler) = &t.handler {
                    let prev = self.current_scope;
                    let catch_scope = self.push_scope(ScopeKind::Catch, false);
                    let param_binding = if let Some(param) = &handler.param {
                        let mut dummy = Vec::new();
                        let (b, _, _) = self.declare_pattern_immediate(
                            &param.pattern,
                            catch_scope,
                            BindingKind::CatchParam,
                            &mut dummy,
                        );
                        b
                    } else {
                        None
                    };
                    self.hoist_stmt_list(&handler.body.body, catch_scope, false);
                    let body = self.visit_stmt_list(&handler.body.body);
                    self.pop_scope(prev);
                    (param_binding, Some(body))
                } else {
                    (None, None)
                };

                let finally_body = if let Some(finalizer) = &t.finalizer {
                    let prev = self.current_scope;
                    let fin_scope = self.push_scope(ScopeKind::Block, false);
                    self.hoist_stmt_list(&finalizer.body, fin_scope, false);
                    let body = self.visit_stmt_list(&finalizer.body);
                    self.pop_scope(prev);
                    Some(body)
                } else {
                    None
                };

                Stmt::Try {
                    block,
                    catch_param,
                    catch_body,
                    finally_body,
                }
            }
            Statement::ImportDeclaration(import) => {
                let source = string_literal_value(&import.source);
                let mut specifiers = Vec::new();
                if let Some(specs) = &import.specifiers {
                    for spec in specs {
                        let (imported, local_ident): (Box<str>, &BindingIdentifier<'_>) = match spec
                        {
                            ImportDeclarationSpecifier::ImportSpecifier(s) => {
                                (s.imported.name().as_str().into(), &s.local)
                            }
                            ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                                ("default".into(), &s.local)
                            }
                            ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => {
                                ("*".into(), &s.local)
                            }
                        };
                        if let Some(&local) = self
                            .predeclared
                            .get(&(local_ident.span.start, local_ident.span.end))
                        {
                            specifiers.push(ImportSpec { imported, local });
                        }
                    }
                }
                Stmt::ImportDecl { source, specifiers }
            }
            Statement::TSImportEqualsDeclaration(import_eq) => {
                if let oxc_ast::ast::TSModuleReference::ExternalModuleReference(ext) =
                    &import_eq.module_reference
                {
                    let source = string_literal_value(&ext.expression);
                    let mut specifiers = Vec::new();
                    if let Some(&local) = self
                        .predeclared
                        .get(&(import_eq.id.span.start, import_eq.id.span.end))
                    {
                        specifiers.push(ImportSpec {
                            imported: "default".into(),
                            local,
                        });
                    }
                    Stmt::ImportDecl { source, specifiers }
                } else {
                    Stmt::Empty
                }
            }
            Statement::ExportDeclaration(export) => {
                let decl = self.visit_export_declaration(&export.declaration, export.span.start);
                Stmt::ExportNamed {
                    source: None,
                    specifiers: Vec::new(),
                    decl,
                }
            }
            Statement::ExportNamedDeclaration(export) => self.visit_export_named(export),
            Statement::ExportFromDeclaration(export) => {
                let source = string_literal_value(&export.source);
                let specifiers = export
                    .specifiers
                    .iter()
                    .map(|spec| {
                        let local: Box<str> = spec.local.name().as_str().into();
                        let exported: Box<str> = spec.exported.name().as_str().into();
                        (local, exported, None)
                    })
                    .collect();
                Stmt::ExportNamed {
                    source: Some(source),
                    specifiers,
                    decl: None,
                }
            }
            Statement::ExportDefaultDeclaration(export) => match &export.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(func) => {
                    let decl_span = TextSpan::from(func.span);
                    let data = self.visit_function(func, false, false);
                    if let Some(b) = data.name {
                        self.attach_jsdoc(b, export.span.start);
                    }
                    let decl_id = self.alloc_stmt(Stmt::FunctionDecl(data), decl_span);
                    Stmt::ExportDefault {
                        expr: None,
                        decl: Some(decl_id),
                    }
                }
                ExportDefaultDeclarationKind::ClassDeclaration(class) => {
                    let decl_span = TextSpan::from(class.span);
                    let data = self.visit_class(class, false);
                    if let Some(b) = data.name {
                        self.attach_jsdoc(b, export.span.start);
                    }
                    let decl_id = self.alloc_stmt(Stmt::ClassDecl(data), decl_span);
                    Stmt::ExportDefault {
                        expr: None,
                        decl: Some(decl_id),
                    }
                }
                other => {
                    let expr = other.as_expression().map(|e| self.visit_expr(e));
                    Stmt::ExportDefault { expr, decl: None }
                }
            },
            Statement::ExportAllDeclaration(export) => Stmt::ExportAll {
                source: string_literal_value(&export.source),
                exported: export.exported.as_ref().map(|e| e.name().as_str().into()),
            },
            Statement::BreakStatement(b) => {
                Stmt::Break(b.label.as_ref().map(|l| l.name.as_str().into()))
            }
            Statement::ContinueStatement(c) => {
                Stmt::Continue(c.label.as_ref().map(|l| l.name.as_str().into()))
            }
            Statement::EmptyStatement(_) | Statement::DebuggerStatement(_) => Stmt::Empty,
            _ => Stmt::Empty,
        };
        self.alloc_stmt(lowered, span)
    }

    fn visit_for_left_and_right(
        &mut self,
        left: &ForStatementLeft<'_>,
        right_expr: &Expression<'_>,
    ) -> (Option<BindingId>, Option<Pattern>, bool, ExprId) {
        match left {
            ForStatementLeft::VariableDeclaration(decl) => {
                if decl.kind != VariableDeclarationKind::Var {
                    let scope = self.push_scope(ScopeKind::For, false);
                    let fn_scope = self.scope_data(scope).fn_scope;
                    self.hoist_var_decl(decl, scope, fn_scope);
                }
                let right = self.visit_expr(right_expr);
                let (declarators, _) = self.visit_var_decl(decl, None);
                let pattern = declarators.into_iter().next().map(|d| d.pattern);
                let binding = match &pattern {
                    Some(Pattern::Ident(b)) => Some(*b),
                    _ => None,
                };
                (binding, pattern, true, right)
            }
            _ => {
                let binding = if let Some(target) = left.as_assignment_target() {
                    match self.visit_assignment_target(target, false, true) {
                        AssignTarget::Binding { binding, .. } => binding,
                        _ => None,
                    }
                } else {
                    None
                };
                let right = self.visit_expr(right_expr);
                (binding, None, false, right)
            }
        }
    }

    fn visit_var_decl(
        &mut self,
        decl: &VariableDeclaration<'_>,
        jsdoc_anchor: Option<u32>,
    ) -> (Vec<VarDeclarator>, BindingKind) {
        let kind = binding_kind_from_var_decl(decl.kind);
        let mut declarators = Vec::with_capacity(decl.declarations.len());
        for (idx, declarator) in decl.declarations.iter().enumerate() {
            let init = declarator.init.as_ref().map(|i| self.visit_expr(i));
            let mark_written = declarator.init.is_some();
            let pattern = self.lower_pattern_with_defaults(&declarator.id, mark_written);
            self.finish_pattern_init(&declarator.id, mark_written);
            if idx == 0
                && let Some(anchor) = jsdoc_anchor
                && let Pattern::Ident(b) = pattern
            {
                self.attach_jsdoc(b, anchor);
            }
            declarators.push(VarDeclarator { pattern, init });
        }
        (declarators, kind)
    }

    fn visit_export_declaration(
        &mut self,
        decl: &Declaration<'_>,
        export_start: u32,
    ) -> Option<StmtId> {
        match decl {
            Declaration::VariableDeclaration(var_decl) => {
                let span = TextSpan::from(var_decl.span);
                let (declarators, kind) = self.visit_var_decl(var_decl, Some(export_start));
                Some(self.alloc_stmt(Stmt::VarDecl { declarators, kind }, span))
            }
            Declaration::FunctionDeclaration(func) => {
                let span = TextSpan::from(func.span);
                let data = self.visit_function(func, false, false);
                if let Some(b) = data.name {
                    self.attach_jsdoc(b, export_start);
                }
                Some(self.alloc_stmt(Stmt::FunctionDecl(data), span))
            }
            Declaration::ClassDeclaration(class) => {
                let span = TextSpan::from(class.span);
                let data = self.visit_class(class, false);
                if let Some(b) = data.name {
                    self.attach_jsdoc(b, export_start);
                }
                Some(self.alloc_stmt(Stmt::ClassDecl(data), span))
            }
            _ => None,
        }
    }

    fn visit_export_named(&mut self, export: &ExportNamedDeclaration<'_>) -> Stmt {
        let mut specifiers = Vec::with_capacity(export.specifiers.len());
        for spec in &export.specifiers {
            let name = spec.local.name();
            let exported: Box<str> = spec.exported.name().as_str().into();
            let span = TextSpan::from(spec.local.span());
            let scope = self.current_scope;
            let use_order = self.next_order();
            let resolved = self.resolve_name(name.as_str(), scope);
            if let Some(id) = resolved {
                let binding = &mut self.hir.bindings[id.0 as usize];
                binding.is_read = true;
                binding.exported = true;
            }
            self.hir.references.push(ReferenceData {
                name: name.as_str().into(),
                scope,
                resolved,
                use_order,
                in_typeof: false,
                is_tdz: false,
            });
            self.source_map.reference_spans.push(span);
            specifiers.push((name.as_str().into(), exported, resolved));
        }
        Stmt::ExportNamed {
            source: None,
            specifiers,
            decl: None,
        }
    }
}
