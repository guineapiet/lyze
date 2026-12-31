use oxc_ast::ast::{
    BindingPattern, Declaration, ExportDefaultDeclarationKind, ForStatementInit, ForStatementLeft,
    ImportDeclarationSpecifier, Statement, VariableDeclaration, VariableDeclarationKind,
};

use crate::hir::{BindingKind, ScopeId};

use super::Lowerer;

pub(super) fn stmt_definitely_terminates(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(_)
        | Statement::ThrowStatement(_)
        | Statement::BreakStatement(_)
        | Statement::ContinueStatement(_) => true,
        Statement::BlockStatement(block) => block.body.iter().any(stmt_definitely_terminates),
        Statement::IfStatement(if_stmt) => if_stmt.alternate.as_ref().is_some_and(|alt| {
            stmt_definitely_terminates(&if_stmt.consequent) && stmt_definitely_terminates(alt)
        }),
        Statement::TryStatement(try_stmt) => {
            let finalizer_terminates = try_stmt
                .finalizer
                .as_ref()
                .is_some_and(|f| f.body.iter().any(stmt_definitely_terminates));
            if finalizer_terminates {
                return true;
            }
            let block_terminates = try_stmt.block.body.iter().any(stmt_definitely_terminates);
            if let Some(handler) = &try_stmt.handler {
                let handler_terminates = handler.body.body.iter().any(stmt_definitely_terminates);
                block_terminates && handler_terminates
            } else {
                block_terminates
            }
        }
        _ => false,
    }
}

pub(super) fn is_hoisted_or_noop(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::EmptyStatement(_) | Statement::FunctionDeclaration(_) => true,
        Statement::VariableDeclaration(decl) => {
            decl.kind == VariableDeclarationKind::Var
                && decl.declarations.iter().all(|d| d.init.is_none())
        }
        _ => false,
    }
}

impl<'src> Lowerer<'src> {
    pub(super) fn hoist_stmt_list(
        &mut self,
        stmts: &[Statement<'_>],
        scope: ScopeId,
        is_fn_body: bool,
    ) {
        let fn_scope = self.scope_data(scope).fn_scope;
        let is_strict = self.scope_data(scope).is_strict;

        for stmt in stmts {
            match stmt {
                Statement::VariableDeclaration(decl) => {
                    self.hoist_var_decl(decl, scope, fn_scope);
                }
                Statement::FunctionDeclaration(func) => {
                    if let Some(ident) = &func.id {
                        let target = if is_fn_body || !is_strict {
                            fn_scope
                        } else {
                            scope
                        };
                        let id = self.declare_binding(target, ident, BindingKind::Function, 0);
                        self.predeclared
                            .insert((ident.span.start, ident.span.end), id);
                    }
                }
                Statement::ClassDeclaration(class) => {
                    if let Some(ident) = &class.id {
                        let id = self.declare_binding(scope, ident, BindingKind::Class, u32::MAX);
                        self.predeclared
                            .insert((ident.span.start, ident.span.end), id);
                    }
                }
                Statement::ImportDeclaration(import) => {
                    if let Some(specifiers) = &import.specifiers {
                        for spec in specifiers {
                            let local = match spec {
                                ImportDeclarationSpecifier::ImportSpecifier(s) => &s.local,
                                ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => &s.local,
                                ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => &s.local,
                            };
                            let id = self.declare_binding(scope, local, BindingKind::Import, 0);
                            self.predeclared
                                .insert((local.span.start, local.span.end), id);
                        }
                    }
                }
                Statement::TSImportEqualsDeclaration(import_eq) => {
                    if matches!(
                        import_eq.module_reference,
                        oxc_ast::ast::TSModuleReference::ExternalModuleReference(_)
                    ) {
                        let local = &import_eq.id;
                        let id = self.declare_binding(scope, local, BindingKind::Import, 0);
                        self.predeclared
                            .insert((local.span.start, local.span.end), id);
                    }
                }
                Statement::ExportDeclaration(export) => {
                    self.hoist_declaration(
                        &export.declaration,
                        scope,
                        fn_scope,
                        is_fn_body,
                        is_strict,
                        true,
                    );
                }
                Statement::ExportDefaultDeclaration(export) => match &export.declaration {
                    ExportDefaultDeclarationKind::FunctionDeclaration(func) => {
                        if let Some(ident) = &func.id {
                            let target = if is_fn_body || !is_strict {
                                fn_scope
                            } else {
                                scope
                            };
                            let id = self.declare_binding(target, ident, BindingKind::Function, 0);
                            self.hir.bindings[id.0 as usize].exported = true;
                            self.predeclared
                                .insert((ident.span.start, ident.span.end), id);
                        }
                    }
                    ExportDefaultDeclarationKind::ClassDeclaration(class) => {
                        if let Some(ident) = &class.id {
                            let id =
                                self.declare_binding(scope, ident, BindingKind::Class, u32::MAX);
                            self.hir.bindings[id.0 as usize].exported = true;
                            self.predeclared
                                .insert((ident.span.start, ident.span.end), id);
                        }
                    }
                    _ => {}
                },
                other if is_fn_body => {
                    self.hoist_nested_vars(other, fn_scope, is_strict);
                }
                _ => {}
            }
        }
    }

    pub(super) fn hoist_declaration(
        &mut self,
        decl: &Declaration<'_>,
        scope: ScopeId,
        fn_scope: ScopeId,
        is_fn_body: bool,
        is_strict: bool,
        exported: bool,
    ) {
        match decl {
            Declaration::VariableDeclaration(var_decl) => {
                self.hoist_var_decl_with_export(var_decl, scope, fn_scope, exported);
            }
            Declaration::FunctionDeclaration(func) => {
                if let Some(ident) = &func.id {
                    let target = if is_fn_body || !is_strict {
                        fn_scope
                    } else {
                        scope
                    };
                    let id = self.declare_binding(target, ident, BindingKind::Function, 0);
                    if exported {
                        self.hir.bindings[id.0 as usize].exported = true;
                    }
                    self.predeclared
                        .insert((ident.span.start, ident.span.end), id);
                }
            }
            Declaration::ClassDeclaration(class) => {
                if let Some(ident) = &class.id {
                    let id = self.declare_binding(scope, ident, BindingKind::Class, u32::MAX);
                    if exported {
                        self.hir.bindings[id.0 as usize].exported = true;
                    }
                    self.predeclared
                        .insert((ident.span.start, ident.span.end), id);
                }
            }
            _ => {}
        }
    }

    pub(super) fn hoist_var_decl(
        &mut self,
        decl: &VariableDeclaration<'_>,
        scope: ScopeId,
        fn_scope: ScopeId,
    ) {
        self.hoist_var_decl_with_export(decl, scope, fn_scope, false);
    }

    pub(super) fn hoist_var_decl_with_export(
        &mut self,
        decl: &VariableDeclaration<'_>,
        scope: ScopeId,
        fn_scope: ScopeId,
        exported: bool,
    ) {
        let (target, kind) = match decl.kind {
            VariableDeclarationKind::Var => (fn_scope, BindingKind::Var),
            VariableDeclarationKind::Let => (scope, BindingKind::Let),
            VariableDeclarationKind::Const
            | VariableDeclarationKind::Using
            | VariableDeclarationKind::AwaitUsing => (scope, BindingKind::Const),
        };
        for d in &decl.declarations {
            self.predeclare_pattern(&d.id, target, kind);
            if exported {
                self.mark_pattern_exported(&d.id);
            }
        }
    }

    fn mark_pattern_exported(&mut self, pattern: &BindingPattern<'_>) {
        match pattern {
            BindingPattern::BindingIdentifier(ident) => {
                if let Some(&id) = self.predeclared.get(&(ident.span.start, ident.span.end)) {
                    self.hir.bindings[id.0 as usize].exported = true;
                }
            }
            BindingPattern::ObjectPattern(obj) => {
                for prop in &obj.properties {
                    self.mark_pattern_exported(&prop.value);
                }
                if let Some(rest) = &obj.rest {
                    self.mark_pattern_exported(&rest.argument);
                }
            }
            BindingPattern::ArrayPattern(arr) => {
                for elem in &arr.elements {
                    if let Some(p) = elem.as_binding_pattern() {
                        self.mark_pattern_exported(p);
                    }
                }
                if let Some(rest) = &arr.rest {
                    self.mark_pattern_exported(&rest.argument);
                }
            }
            BindingPattern::AssignmentPattern(assign) => {
                self.mark_pattern_exported(&assign.left);
            }
        }
    }

    pub(super) fn hoist_nested_vars(
        &mut self,
        stmt: &Statement<'_>,
        fn_scope: ScopeId,
        is_strict: bool,
    ) {
        match stmt {
            Statement::VariableDeclaration(decl) if decl.kind == VariableDeclarationKind::Var => {
                self.hoist_var_decl(decl, fn_scope, fn_scope);
            }
            Statement::FunctionDeclaration(func) if !is_strict => {
                if let Some(ident) = &func.id {
                    let id = self.declare_binding(fn_scope, ident, BindingKind::Function, 0);
                    self.predeclared
                        .insert((ident.span.start, ident.span.end), id);
                }
            }
            Statement::BlockStatement(block) => {
                for s in &block.body {
                    self.hoist_nested_vars(s, fn_scope, is_strict);
                }
            }
            Statement::IfStatement(if_stmt) => {
                self.hoist_nested_vars(&if_stmt.consequent, fn_scope, is_strict);
                if let Some(alt) = &if_stmt.alternate {
                    self.hoist_nested_vars(alt, fn_scope, is_strict);
                }
            }
            Statement::SwitchStatement(switch) => {
                for case in &switch.cases {
                    for s in &case.consequent {
                        self.hoist_nested_vars(s, fn_scope, is_strict);
                    }
                }
            }
            Statement::ForStatement(for_stmt) => {
                if let Some(ForStatementInit::VariableDeclaration(decl)) = &for_stmt.init
                    && decl.kind == VariableDeclarationKind::Var
                {
                    self.hoist_var_decl(decl, fn_scope, fn_scope);
                }
                self.hoist_nested_vars(&for_stmt.body, fn_scope, is_strict);
            }
            Statement::ForInStatement(for_in) => {
                if let ForStatementLeft::VariableDeclaration(decl) = &for_in.left
                    && decl.kind == VariableDeclarationKind::Var
                {
                    self.hoist_var_decl(decl, fn_scope, fn_scope);
                }
                self.hoist_nested_vars(&for_in.body, fn_scope, is_strict);
            }
            Statement::ForOfStatement(for_of) => {
                if let ForStatementLeft::VariableDeclaration(decl) = &for_of.left
                    && decl.kind == VariableDeclarationKind::Var
                {
                    self.hoist_var_decl(decl, fn_scope, fn_scope);
                }
                self.hoist_nested_vars(&for_of.body, fn_scope, is_strict);
            }
            Statement::WhileStatement(w) => {
                self.hoist_nested_vars(&w.body, fn_scope, is_strict);
            }
            Statement::DoWhileStatement(dw) => {
                self.hoist_nested_vars(&dw.body, fn_scope, is_strict);
            }
            Statement::LabeledStatement(l) => {
                self.hoist_nested_vars(&l.body, fn_scope, is_strict);
            }
            Statement::WithStatement(w) => {
                self.hoist_nested_vars(&w.body, fn_scope, is_strict);
            }
            Statement::TryStatement(t) => {
                for s in &t.block.body {
                    self.hoist_nested_vars(s, fn_scope, is_strict);
                }
                if let Some(handler) = &t.handler {
                    for s in &handler.body.body {
                        self.hoist_nested_vars(s, fn_scope, is_strict);
                    }
                }
                if let Some(finalizer) = &t.finalizer {
                    for s in &finalizer.body {
                        self.hoist_nested_vars(s, fn_scope, is_strict);
                    }
                }
            }
            _ => {}
        }
    }
}
