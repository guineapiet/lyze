use std::collections::HashMap;

use lyze_syntax::{JsParseMode, TextSpan};
use oxc_ast::ast::{
    Argument, ArrayAssignmentTargetElement, ArrayExpressionElement, ArrowFunctionBody,
    AssignmentOperator, AssignmentTarget, AssignmentTargetMaybeDefault, AssignmentTargetProperty,
    BindingIdentifier, BindingPattern, CallExpression, ChainElement, Class, ClassElement,
    Declaration, ExportDefaultDeclarationKind, ExportNamedDeclaration, Expression,
    ForStatementInit, ForStatementLeft, FormalParameters, Function, ImportDeclarationSpecifier,
    JSXAttributeItem, JSXAttributeValue, JSXChild, JSXElement, JSXElementName, JSXExpression,
    JSXMemberExpressionObject, MemberExpression, ObjectPropertyKind, Program, PropertyKey,
    SimpleAssignmentTarget, Statement, TemplateLiteral, UnaryOperator, VariableDeclaration,
    VariableDeclarationKind,
};
use oxc_span::GetSpan;

use crate::hir::{
    BindingData, BindingId, BindingKind, HirSourceMap, HirUnit, Redeclaration, RedeclarationSpan,
    ReferenceData, ScopeData, ScopeId, ScopeKind, TopLevelDecl,
};

pub(crate) fn lower_program(
    program: &Program<'_>,
    mode: JsParseMode,
    has_syntax_errors: bool,
) -> (HirUnit, HirSourceMap) {
    let is_module = detect_is_module(program, mode);
    let root_strict = is_module
        || program
            .directives
            .iter()
            .any(|d| d.directive.as_str() == "use strict");

    let mut lowerer = Lowerer::new(is_module, has_syntax_errors, root_strict);
    lowerer.hoist_stmt_list(&program.body, lowerer.root_scope, true);
    lowerer.visit_stmt_list(&program.body);
    (lowerer.hir, lowerer.source_map)
}

fn detect_is_module(program: &Program<'_>, mode: JsParseMode) -> bool {
    match mode {
        JsParseMode::Module | JsParseMode::JsxModule => true,
        JsParseMode::Script | JsParseMode::JsxScript | JsParseMode::Dts => false,
        JsParseMode::Unambiguous => program.body.iter().any(|stmt| {
            matches!(
                stmt,
                Statement::ImportDeclaration(_)
                    | Statement::ExportDeclaration(_)
                    | Statement::ExportNamedDeclaration(_)
                    | Statement::ExportFromDeclaration(_)
                    | Statement::ExportDefaultDeclaration(_)
                    | Statement::ExportAllDeclaration(_)
            )
        }),
    }
}

fn stmt_definitely_terminates(stmt: &Statement<'_>) -> bool {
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
            let handler_terminates = try_stmt
                .handler
                .as_ref()
                .is_some_and(|h| h.body.body.iter().any(stmt_definitely_terminates));
            block_terminates && handler_terminates
        }
        _ => false,
    }
}

fn is_hoisted_or_noop(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::EmptyStatement(_) | Statement::FunctionDeclaration(_) => true,
        Statement::VariableDeclaration(decl) => {
            decl.kind == VariableDeclarationKind::Var
                && decl.declarations.iter().all(|d| d.init.is_none())
        }
        _ => false,
    }
}

struct Lowerer {
    hir: HirUnit,
    source_map: HirSourceMap,
    root_scope: ScopeId,
    current_scope: ScopeId,
    scope_bindings: Vec<HashMap<Box<str>, BindingId>>,
    predeclared: HashMap<(u32, u32), BindingId>,
    order: u32,
}

impl Lowerer {
    fn new(is_module: bool, has_syntax_errors: bool, root_strict: bool) -> Self {
        let root_scope = ScopeId(0);
        let hir = HirUnit {
            scopes: vec![ScopeData {
                parent: None,
                kind: ScopeKind::Root,
                is_strict: root_strict,
                fn_scope: root_scope,
            }],
            has_syntax_errors,
            is_module,
            ..HirUnit::default()
        };
        Self {
            hir,
            source_map: HirSourceMap::default(),
            root_scope,
            current_scope: root_scope,
            scope_bindings: vec![HashMap::new()],
            predeclared: HashMap::new(),
            order: 0,
        }
    }

    #[inline]
    fn next_order(&mut self) -> u32 {
        let current = self.order;
        self.order = self.order.saturating_add(1);
        current
    }

    #[inline]
    fn scope_data(&self, scope: ScopeId) -> &ScopeData {
        &self.hir.scopes[scope.0 as usize]
    }

    fn push_scope(&mut self, kind: ScopeKind, is_strict: bool) -> ScopeId {
        let parent = self.current_scope;
        let id = ScopeId(self.hir.scopes.len() as u32);
        let fn_scope = match kind {
            ScopeKind::Root | ScopeKind::Function | ScopeKind::StaticBlock => id,
            _ => self.scope_data(parent).fn_scope,
        };
        let effective_strict = is_strict || self.scope_data(parent).is_strict;
        self.hir.scopes.push(ScopeData {
            parent: Some(parent),
            kind,
            is_strict: effective_strict,
            fn_scope,
        });
        self.scope_bindings.push(HashMap::new());
        self.current_scope = id;
        id
    }

    fn pop_scope(&mut self, prev: ScopeId) {
        self.current_scope = prev;
    }

    fn declare_binding(
        &mut self,
        target_scope: ScopeId,
        ident: &BindingIdentifier<'_>,
        kind: BindingKind,
        init_end_order: u32,
    ) -> BindingId {
        let name: Box<str> = ident.name.as_str().into();
        let span = TextSpan::from(ident.span);

        if let Some(&existing_id) = self.scope_bindings[target_scope.0 as usize].get(&name) {
            let existing_kind = self.hir.bindings[existing_id.0 as usize].kind;
            if kind.is_lexical() || existing_kind.is_lexical() {
                let duplicate_index = self.source_map.redeclaration_spans.len() as u32;
                let original_span = self.source_map.binding_spans[existing_id.0 as usize];
                self.source_map.redeclaration_spans.push(RedeclarationSpan {
                    duplicate: span,
                    original: original_span,
                });
                self.hir.redeclarations.push(Redeclaration {
                    binding: existing_id,
                    duplicate_index,
                    name,
                });
            }
            return existing_id;
        }

        let decl_order = self.next_order();
        let id = BindingId(self.hir.bindings.len() as u32);
        self.hir.bindings.push(BindingData {
            name: name.clone(),
            scope: target_scope,
            kind,
            decl_order,
            init_end_order,
            exported: false,
            is_read: false,
            is_written: false,
        });
        self.source_map.binding_spans.push(span);
        self.scope_bindings[target_scope.0 as usize].insert(name.clone(), id);
        if target_scope == self.root_scope {
            self.hir.top_level_decls.push(TopLevelDecl {
                name,
                kind,
                binding: id,
            });
        }
        id
    }

    fn predeclare_pattern(
        &mut self,
        pattern: &BindingPattern<'_>,
        target_scope: ScopeId,
        kind: BindingKind,
    ) {
        match pattern {
            BindingPattern::BindingIdentifier(ident) => {
                let init_end = if kind.has_tdz() { u32::MAX } else { 0 };
                let id = self.declare_binding(target_scope, ident, kind, init_end);
                self.predeclared
                    .insert((ident.span.start, ident.span.end), id);
            }
            BindingPattern::ObjectPattern(obj) => {
                for prop in &obj.properties {
                    self.predeclare_pattern(&prop.value, target_scope, kind);
                }
                if let Some(rest) = &obj.rest {
                    self.predeclare_pattern(&rest.argument, target_scope, kind);
                }
            }
            BindingPattern::ArrayPattern(arr) => {
                for elem in &arr.elements {
                    if let Some(p) = elem.as_binding_pattern() {
                        self.predeclare_pattern(p, target_scope, kind);
                    }
                }
                if let Some(rest) = &arr.rest {
                    self.predeclare_pattern(&rest.argument, target_scope, kind);
                }
            }
            BindingPattern::AssignmentPattern(assign) => {
                self.predeclare_pattern(&assign.left, target_scope, kind);
            }
        }
    }

    fn finish_pattern_init(&mut self, pattern: &BindingPattern<'_>, mark_written: bool) {
        match pattern {
            BindingPattern::BindingIdentifier(ident) => {
                if let Some(&id) = self.predeclared.get(&(ident.span.start, ident.span.end)) {
                    let binding = &mut self.hir.bindings[id.0 as usize];
                    if binding.kind.has_tdz() && binding.init_end_order == u32::MAX {
                        let end_order = self.next_order();
                        self.hir.bindings[id.0 as usize].init_end_order = end_order;
                    }
                    if mark_written {
                        self.hir.bindings[id.0 as usize].is_written = true;
                    }
                }
            }
            BindingPattern::ObjectPattern(obj) => {
                for prop in &obj.properties {
                    self.finish_pattern_init(&prop.value, mark_written);
                }
                if let Some(rest) = &obj.rest {
                    self.finish_pattern_init(&rest.argument, mark_written);
                }
            }
            BindingPattern::ArrayPattern(arr) => {
                for elem in &arr.elements {
                    if let Some(p) = elem.as_binding_pattern() {
                        self.finish_pattern_init(p, mark_written);
                    }
                }
                if let Some(rest) = &arr.rest {
                    self.finish_pattern_init(&rest.argument, mark_written);
                }
            }
            BindingPattern::AssignmentPattern(assign) => {
                self.finish_pattern_init(&assign.left, mark_written);
            }
        }
    }

    fn visit_pattern_defaults(&mut self, pattern: &BindingPattern<'_>) {
        match pattern {
            BindingPattern::BindingIdentifier(_) => {}
            BindingPattern::ObjectPattern(obj) => {
                for prop in &obj.properties {
                    self.visit_property_key(&prop.key);
                    self.visit_pattern_defaults(&prop.value);
                }
                if let Some(rest) = &obj.rest {
                    self.visit_pattern_defaults(&rest.argument);
                }
            }
            BindingPattern::ArrayPattern(arr) => {
                for elem in &arr.elements {
                    if let Some(p) = elem.as_binding_pattern() {
                        self.visit_pattern_defaults(p);
                    }
                }
                if let Some(rest) = &arr.rest {
                    self.visit_pattern_defaults(&rest.argument);
                }
            }
            BindingPattern::AssignmentPattern(assign) => {
                self.visit_pattern_defaults(&assign.left);
                self.visit_expr(&assign.right);
            }
        }
    }

    fn declare_pattern_immediate(
        &mut self,
        pattern: &BindingPattern<'_>,
        target_scope: ScopeId,
        kind: BindingKind,
        out: &mut Vec<BindingId>,
    ) {
        match pattern {
            BindingPattern::BindingIdentifier(ident) => {
                let id = self.declare_binding(target_scope, ident, kind, 0);
                out.push(id);
            }
            BindingPattern::ObjectPattern(obj) => {
                for prop in &obj.properties {
                    self.visit_property_key(&prop.key);
                    self.declare_pattern_immediate(&prop.value, target_scope, kind, out);
                }
                if let Some(rest) = &obj.rest {
                    self.declare_pattern_immediate(&rest.argument, target_scope, kind, out);
                }
            }
            BindingPattern::ArrayPattern(arr) => {
                for elem in &arr.elements {
                    if let Some(p) = elem.as_binding_pattern() {
                        self.declare_pattern_immediate(p, target_scope, kind, out);
                    }
                }
                if let Some(rest) = &arr.rest {
                    self.declare_pattern_immediate(&rest.argument, target_scope, kind, out);
                }
            }
            BindingPattern::AssignmentPattern(assign) => {
                self.declare_pattern_immediate(&assign.left, target_scope, kind, out);
                self.visit_expr(&assign.right);
            }
        }
    }

    fn resolve_name(&self, name: &str, scope: ScopeId) -> Option<BindingId> {
        let mut cur = Some(scope);
        while let Some(s) = cur {
            if let Some(&id) = self.scope_bindings[s.0 as usize].get(name) {
                return Some(id);
            }
            cur = self.scope_data(s).parent;
        }
        None
    }

    fn record_ref(
        &mut self,
        name: &str,
        span: TextSpan,
        is_read: bool,
        is_written: bool,
        in_typeof: bool,
    ) -> Option<BindingId> {
        let scope = self.current_scope;
        let use_order = self.next_order();
        let resolved = self.resolve_name(name, scope);
        let mut is_tdz = false;

        if let Some(id) = resolved {
            let binding = &mut self.hir.bindings[id.0 as usize];
            if is_read {
                binding.is_read = true;
            }
            if is_written {
                binding.is_written = true;
            }
            let b_kind = binding.kind;
            let b_scope = binding.scope;
            let b_init_end = binding.init_end_order;
            if b_kind.has_tdz()
                && self.scope_data(scope).fn_scope == self.scope_data(b_scope).fn_scope
                && use_order < b_init_end
            {
                is_tdz = true;
            }
        }

        self.hir.references.push(ReferenceData {
            name: name.into(),
            scope,
            resolved,
            use_order,
            in_typeof,
            is_tdz,
        });
        self.source_map.reference_spans.push(span);
        resolved
    }

    fn hoist_stmt_list(&mut self, stmts: &[Statement<'_>], scope: ScopeId, is_fn_body: bool) {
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

    fn hoist_declaration(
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

    fn hoist_var_decl(
        &mut self,
        decl: &VariableDeclaration<'_>,
        scope: ScopeId,
        fn_scope: ScopeId,
    ) {
        self.hoist_var_decl_with_export(decl, scope, fn_scope, false);
    }

    fn hoist_var_decl_with_export(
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

    fn hoist_nested_vars(&mut self, stmt: &Statement<'_>, fn_scope: ScopeId, is_strict: bool) {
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

    fn visit_stmt_list(&mut self, stmts: &[Statement<'_>]) {
        let mut terminated = false;
        let mut reported_unreachable = false;

        for stmt in stmts {
            if terminated && !reported_unreachable && !is_hoisted_or_noop(stmt) {
                reported_unreachable = true;
                let end = stmts.last().map_or(stmt.span().end, |s| s.span().end);
                self.source_map
                    .unreachable_spans
                    .push(TextSpan::new(stmt.span().start, end));
                self.hir.unreachable_count = self.hir.unreachable_count.saturating_add(1);
            }
            self.visit_stmt(stmt);
            if !terminated && stmt_definitely_terminates(stmt) {
                terminated = true;
            }
        }
    }

    fn visit_stmt(&mut self, stmt: &Statement<'_>) {
        match stmt {
            Statement::BlockStatement(block) => {
                let prev = self.current_scope;
                let scope = self.push_scope(ScopeKind::Block, false);
                self.hoist_stmt_list(&block.body, scope, false);
                self.visit_stmt_list(&block.body);
                self.pop_scope(prev);
            }
            Statement::VariableDeclaration(decl) => {
                self.visit_var_decl(decl);
            }
            Statement::FunctionDeclaration(func) => {
                self.visit_function(func, false);
            }
            Statement::ClassDeclaration(class) => {
                self.visit_class(class, false);
            }
            Statement::ExpressionStatement(expr_stmt) => {
                self.visit_expr(&expr_stmt.expression);
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    self.visit_expr(arg);
                }
            }
            Statement::ThrowStatement(throw) => {
                self.visit_expr(&throw.argument);
            }
            Statement::IfStatement(if_stmt) => {
                self.visit_expr(&if_stmt.test);
                self.visit_stmt(&if_stmt.consequent);
                if let Some(alt) = &if_stmt.alternate {
                    self.visit_stmt(alt);
                }
            }
            Statement::SwitchStatement(switch) => {
                self.visit_expr(&switch.discriminant);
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
                for case in &switch.cases {
                    if let Some(test) = &case.test {
                        self.visit_expr(test);
                    }
                    self.visit_stmt_list(&case.consequent);
                }
                self.pop_scope(prev);
            }
            Statement::ForStatement(for_stmt) => {
                let prev = self.current_scope;
                let has_lexical_init = matches!(
                    &for_stmt.init,
                    Some(ForStatementInit::VariableDeclaration(d))
                        if d.kind != VariableDeclarationKind::Var
                );
                if has_lexical_init {
                    let scope = self.push_scope(ScopeKind::For, false);
                    if let Some(ForStatementInit::VariableDeclaration(decl)) = &for_stmt.init {
                        let fn_scope = self.scope_data(scope).fn_scope;
                        self.hoist_var_decl(decl, scope, fn_scope);
                        self.visit_var_decl(decl);
                    }
                } else if let Some(init) = &for_stmt.init {
                    match init {
                        ForStatementInit::VariableDeclaration(decl) => self.visit_var_decl(decl),
                        _ => {
                            if let Some(expr) = init.as_expression() {
                                self.visit_expr(expr);
                            }
                        }
                    }
                }
                if let Some(test) = &for_stmt.test {
                    self.visit_expr(test);
                }
                if let Some(update) = &for_stmt.update {
                    self.visit_expr(update);
                }
                self.visit_stmt(&for_stmt.body);
                self.pop_scope(prev);
            }
            Statement::ForInStatement(for_in) => {
                let prev = self.current_scope;
                self.visit_for_left(&for_in.left);
                self.visit_expr(&for_in.right);
                self.visit_stmt(&for_in.body);
                self.pop_scope(prev);
            }
            Statement::ForOfStatement(for_of) => {
                let prev = self.current_scope;
                self.visit_for_left(&for_of.left);
                self.visit_expr(&for_of.right);
                self.visit_stmt(&for_of.body);
                self.pop_scope(prev);
            }
            Statement::WhileStatement(w) => {
                self.visit_expr(&w.test);
                self.visit_stmt(&w.body);
            }
            Statement::DoWhileStatement(dw) => {
                self.visit_stmt(&dw.body);
                self.visit_expr(&dw.test);
            }
            Statement::LabeledStatement(l) => {
                self.visit_stmt(&l.body);
            }
            Statement::WithStatement(w) => {
                self.visit_expr(&w.object);
                self.visit_stmt(&w.body);
            }
            Statement::TryStatement(t) => {
                let prev = self.current_scope;
                let block_scope = self.push_scope(ScopeKind::Block, false);
                self.hoist_stmt_list(&t.block.body, block_scope, false);
                self.visit_stmt_list(&t.block.body);
                self.pop_scope(prev);

                if let Some(handler) = &t.handler {
                    let prev = self.current_scope;
                    let catch_scope = self.push_scope(ScopeKind::Catch, false);
                    if let Some(param) = &handler.param {
                        let mut dummy = Vec::new();
                        self.declare_pattern_immediate(
                            &param.pattern,
                            catch_scope,
                            BindingKind::CatchParam,
                            &mut dummy,
                        );
                    }
                    self.hoist_stmt_list(&handler.body.body, catch_scope, false);
                    self.visit_stmt_list(&handler.body.body);
                    self.pop_scope(prev);
                }

                if let Some(finalizer) = &t.finalizer {
                    let prev = self.current_scope;
                    let fin_scope = self.push_scope(ScopeKind::Block, false);
                    self.hoist_stmt_list(&finalizer.body, fin_scope, false);
                    self.visit_stmt_list(&finalizer.body);
                    self.pop_scope(prev);
                }
            }
            Statement::ExportDeclaration(export) => {
                self.visit_export_declaration(&export.declaration);
            }
            Statement::ExportNamedDeclaration(export) => {
                self.visit_export_named(export);
            }
            Statement::ExportDefaultDeclaration(export) => match &export.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(func) => {
                    self.visit_function(func, false);
                }
                ExportDefaultDeclarationKind::ClassDeclaration(class) => {
                    self.visit_class(class, false);
                }
                other => {
                    if let Some(expr) = other.as_expression() {
                        self.visit_expr(expr);
                    }
                }
            },
            Statement::ImportDeclaration(_)
            | Statement::ExportAllDeclaration(_)
            | Statement::ExportFromDeclaration(_)
            | Statement::EmptyStatement(_)
            | Statement::DebuggerStatement(_)
            | Statement::BreakStatement(_)
            | Statement::ContinueStatement(_) => {}
            _ => {}
        }
    }

    fn visit_for_left(&mut self, left: &ForStatementLeft<'_>) {
        match left {
            ForStatementLeft::VariableDeclaration(decl) => {
                if decl.kind != VariableDeclarationKind::Var {
                    let scope = self.push_scope(ScopeKind::For, false);
                    let fn_scope = self.scope_data(scope).fn_scope;
                    self.hoist_var_decl(decl, scope, fn_scope);
                }
                self.visit_var_decl(decl);
            }
            _ => {
                if let Some(target) = left.as_assignment_target() {
                    self.visit_assignment_target(target, false, true);
                }
            }
        }
    }

    fn visit_var_decl(&mut self, decl: &VariableDeclaration<'_>) {
        for declarator in &decl.declarations {
            if let Some(init) = &declarator.init {
                self.visit_expr(init);
            }
            self.visit_pattern_defaults(&declarator.id);
            self.finish_pattern_init(&declarator.id, declarator.init.is_some());
        }
    }

    fn visit_export_declaration(&mut self, decl: &Declaration<'_>) {
        match decl {
            Declaration::VariableDeclaration(var_decl) => self.visit_var_decl(var_decl),
            Declaration::FunctionDeclaration(func) => self.visit_function(func, false),
            Declaration::ClassDeclaration(class) => self.visit_class(class, false),
            _ => {}
        }
    }

    fn visit_export_named(&mut self, export: &ExportNamedDeclaration<'_>) {
        for spec in &export.specifiers {
            let name = spec.local.name();
            let span = TextSpan::from(spec.local.span());
            if let Some(id) = self.record_ref(name.as_str(), span, true, false, false) {
                self.hir.bindings[id.0 as usize].exported = true;
            }
        }
    }

    fn visit_function(&mut self, func: &Function<'_>, is_expr: bool) {
        let has_use_strict = func.body.as_ref().is_some_and(|b| {
            b.directives
                .iter()
                .any(|d| d.directive.as_str() == "use strict")
        });

        let prev = self.current_scope;
        let fn_scope = self.push_scope(ScopeKind::Function, has_use_strict);

        if is_expr && let Some(ident) = &func.id {
            self.declare_binding(fn_scope, ident, BindingKind::Function, 0);
        }

        self.visit_formal_params(&func.params, fn_scope);

        if let Some(body) = &func.body {
            self.hoist_stmt_list(&body.statements, fn_scope, true);
            self.visit_stmt_list(&body.statements);
        }

        self.pop_scope(prev);
    }

    fn visit_formal_params(&mut self, params: &FormalParameters<'_>, fn_scope: ScopeId) {
        let mut group = Vec::new();
        for param in &params.items {
            self.declare_pattern_immediate(
                &param.pattern,
                fn_scope,
                BindingKind::Param,
                &mut group,
            );
        }
        if let Some(rest) = &params.rest {
            self.declare_pattern_immediate(
                &rest.rest.argument,
                fn_scope,
                BindingKind::Param,
                &mut group,
            );
        }
        if !group.is_empty() {
            self.hir.param_groups.push(group);
        }
    }

    fn visit_class(&mut self, class: &Class<'_>, is_expr: bool) {
        if let Some(heritage) = &class.heritage {
            self.visit_expr(&heritage.expression);
        }

        let prev = self.current_scope;
        let class_scope = self.push_scope(ScopeKind::Class, true);
        if is_expr && let Some(ident) = &class.id {
            self.declare_binding(class_scope, ident, BindingKind::Class, 0);
        }

        for elem in &class.body.body {
            match elem {
                ClassElement::StaticBlock(block) => {
                    let prev_inner = self.current_scope;
                    let static_scope = self.push_scope(ScopeKind::StaticBlock, true);
                    self.hoist_stmt_list(&block.body, static_scope, true);
                    self.visit_stmt_list(&block.body);
                    self.pop_scope(prev_inner);
                }
                ClassElement::MethodDefinition(method) => {
                    self.visit_property_key(&method.key);
                    self.visit_function(&method.value, false);
                }
                ClassElement::PropertyDefinition(prop) => {
                    self.visit_property_key(&prop.key);
                    if let Some(val) = &prop.value {
                        self.visit_expr(val);
                    }
                }
                ClassElement::AccessorProperty(acc) => {
                    self.visit_property_key(&acc.key);
                    if let Some(val) = &acc.value {
                        self.visit_expr(val);
                    }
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
    }

    fn visit_expr(&mut self, expr: &Expression<'_>) {
        match expr {
            Expression::Identifier(ident) => {
                self.record_ref(
                    ident.name.as_str(),
                    TextSpan::from(ident.span),
                    true,
                    false,
                    false,
                );
            }
            Expression::UnaryExpression(unary) => {
                if unary.operator == UnaryOperator::Typeof
                    && let Expression::Identifier(ident) = &unary.argument
                {
                    self.record_ref(
                        ident.name.as_str(),
                        TextSpan::from(ident.span),
                        true,
                        false,
                        true,
                    );
                    return;
                }
                self.visit_expr(&unary.argument);
            }
            Expression::BinaryExpression(bin) => {
                self.visit_expr(&bin.left);
                self.visit_expr(&bin.right);
            }
            Expression::LogicalExpression(log) => {
                self.visit_expr(&log.left);
                self.visit_expr(&log.right);
            }
            Expression::ConditionalExpression(cond) => {
                self.visit_expr(&cond.test);
                self.visit_expr(&cond.consequent);
                self.visit_expr(&cond.alternate);
            }
            Expression::SequenceExpression(seq) => {
                for e in &seq.expressions {
                    self.visit_expr(e);
                }
            }
            Expression::AssignmentExpression(assign) => {
                let is_compound = assign.operator.is_assign()
                    && !matches!(assign.operator, AssignmentOperator::Assign);
                self.visit_assignment_target(&assign.left, is_compound, true);
                self.visit_expr(&assign.right);
            }
            Expression::UpdateExpression(upd) => {
                self.visit_simple_assignment_target(&upd.argument, true, true);
            }
            Expression::CallExpression(call) => {
                self.visit_call_expr(call);
            }
            Expression::NewExpression(new_expr) => {
                self.visit_expr(&new_expr.callee);
                for arg in &new_expr.arguments {
                    self.visit_argument(arg);
                }
            }
            Expression::ChainExpression(chain) => {
                self.visit_chain_element(&chain.expression);
            }
            Expression::StaticMemberExpression(member) => {
                self.visit_expr(&member.object);
            }
            Expression::ComputedMemberExpression(member) => {
                self.visit_expr(&member.object);
                self.visit_expr(&member.expression);
            }
            Expression::PrivateFieldExpression(member) => {
                self.visit_expr(&member.object);
            }
            Expression::ObjectExpression(obj) => {
                for prop in &obj.properties {
                    match prop {
                        ObjectPropertyKind::ObjectProperty(p) => {
                            self.visit_property_key(&p.key);
                            self.visit_expr(&p.value);
                        }
                        ObjectPropertyKind::MethodProperty(m) => {
                            self.visit_property_key(&m.key);
                            self.visit_function(&m.value, false);
                        }
                        ObjectPropertyKind::SpreadProperty(s) => {
                            self.visit_expr(&s.argument);
                        }
                    }
                }
            }
            Expression::ArrayExpression(arr) => {
                for elem in &arr.elements {
                    match elem {
                        ArrayExpressionElement::SpreadElement(s) => self.visit_expr(&s.argument),
                        ArrayExpressionElement::Elision(_) => {}
                        other => {
                            if let Some(e) = other.as_expression() {
                                self.visit_expr(e);
                            }
                        }
                    }
                }
            }
            Expression::FunctionExpression(func) => {
                self.visit_function(func, true);
            }
            Expression::ArrowFunctionExpression(arrow) => {
                let has_use_strict = match &arrow.body {
                    ArrowFunctionBody::FunctionBody(body) => body
                        .directives
                        .iter()
                        .any(|d| d.directive.as_str() == "use strict"),
                    _ => false,
                };
                let prev = self.current_scope;
                let fn_scope = self.push_scope(ScopeKind::Function, has_use_strict);
                self.visit_formal_params(&arrow.params, fn_scope);
                match &arrow.body {
                    ArrowFunctionBody::FunctionBody(body) => {
                        self.hoist_stmt_list(&body.statements, fn_scope, true);
                        self.visit_stmt_list(&body.statements);
                    }
                    other => {
                        if let Some(expr) = other.as_expression() {
                            self.visit_expr(expr);
                        }
                    }
                }
                self.pop_scope(prev);
            }
            Expression::ClassExpression(class) => {
                self.visit_class(class, true);
            }
            Expression::TemplateLiteral(tpl) => {
                self.visit_template_literal(tpl);
            }
            Expression::TaggedTemplateExpression(tagged) => {
                self.visit_expr(&tagged.tag);
                self.visit_template_literal(&tagged.quasi);
            }
            Expression::AwaitExpression(await_expr) => {
                self.visit_expr(&await_expr.argument);
            }
            Expression::YieldExpression(yield_expr) => {
                if let Some(arg) = &yield_expr.argument {
                    self.visit_expr(arg);
                }
            }
            Expression::ParenthesizedExpression(paren) => {
                self.visit_expr(&paren.expression);
            }
            Expression::ImportExpression(imp) => {
                self.visit_expr(&imp.source);
                if let Some(opts) = &imp.options {
                    self.visit_expr(opts);
                }
            }
            Expression::JSXElement(el) => {
                self.visit_jsx_element(el);
            }
            Expression::JSXFragment(frag) => {
                for child in &frag.children {
                    self.visit_jsx_child(child);
                }
            }
            _ => {}
        }
    }

    fn visit_call_expr(&mut self, call: &CallExpression<'_>) {
        self.visit_expr(&call.callee);
        for arg in &call.arguments {
            self.visit_argument(arg);
        }
    }

    fn visit_chain_element(&mut self, elem: &ChainElement<'_>) {
        match elem {
            ChainElement::CallExpression(call) => self.visit_call_expr(call),
            ChainElement::StaticMemberExpression(m) => self.visit_expr(&m.object),
            ChainElement::ComputedMemberExpression(m) => {
                self.visit_expr(&m.object);
                self.visit_expr(&m.expression);
            }
            ChainElement::PrivateFieldExpression(m) => self.visit_expr(&m.object),
            ChainElement::TSNonNullExpression(e) => self.visit_expr(&e.expression),
        }
    }

    fn visit_argument(&mut self, arg: &Argument<'_>) {
        match arg {
            Argument::SpreadElement(s) => self.visit_expr(&s.argument),
            other => {
                if let Some(e) = other.as_expression() {
                    self.visit_expr(e);
                }
            }
        }
    }

    fn visit_template_literal(&mut self, tpl: &TemplateLiteral<'_>) {
        for e in &tpl.expressions {
            self.visit_expr(e);
        }
    }

    fn visit_property_key(&mut self, key: &PropertyKey<'_>) {
        if let Some(expr) = key.as_expression() {
            self.visit_expr(expr);
        }
    }

    fn visit_assignment_target(
        &mut self,
        target: &AssignmentTarget<'_>,
        is_read: bool,
        is_written: bool,
    ) {
        if let Some(simple) = target.as_simple_assignment_target() {
            self.visit_simple_assignment_target(simple, is_read, is_written);
            return;
        }
        match target {
            AssignmentTarget::ArrayAssignmentTarget(arr) => {
                for elem in &arr.elements {
                    match elem {
                        ArrayAssignmentTargetElement::Elision(_) => {}
                        other => {
                            if let Some(target) = other.as_assignment_target_maybe_default() {
                                self.visit_assignment_target_maybe_default(
                                    target, is_read, is_written,
                                );
                            }
                        }
                    }
                }
                if let Some(rest) = &arr.rest {
                    self.visit_assignment_target(&rest.target, is_read, is_written);
                }
            }
            AssignmentTarget::ObjectAssignmentTarget(obj) => {
                for prop in &obj.properties {
                    match prop {
                        AssignmentTargetProperty::AssignmentTargetPropertyIdentifier(p) => {
                            self.record_ref(
                                p.binding.name.as_str(),
                                TextSpan::from(p.binding.span),
                                is_read,
                                is_written,
                                false,
                            );
                            if let Some(init) = &p.init {
                                self.visit_expr(init);
                            }
                        }
                        AssignmentTargetProperty::AssignmentTargetPropertyProperty(p) => {
                            self.visit_property_key(&p.name);
                            self.visit_assignment_target_maybe_default(
                                &p.binding, is_read, is_written,
                            );
                        }
                    }
                }
                if let Some(rest) = &obj.rest {
                    self.visit_assignment_target(&rest.target, is_read, is_written);
                }
            }
            _ => {}
        }
    }

    fn visit_assignment_target_maybe_default(
        &mut self,
        elem: &AssignmentTargetMaybeDefault<'_>,
        is_read: bool,
        is_written: bool,
    ) {
        match elem {
            AssignmentTargetMaybeDefault::AssignmentTargetWithDefault(d) => {
                self.visit_assignment_target(&d.binding, is_read, is_written);
                self.visit_expr(&d.init);
            }
            other => {
                if let Some(target) = other.as_assignment_target() {
                    self.visit_assignment_target(target, is_read, is_written);
                }
            }
        }
    }

    fn visit_simple_assignment_target(
        &mut self,
        target: &SimpleAssignmentTarget<'_>,
        is_read: bool,
        is_written: bool,
    ) {
        match target {
            SimpleAssignmentTarget::AssignmentTargetIdentifier(ident) => {
                self.record_ref(
                    ident.name.as_str(),
                    TextSpan::from(ident.span),
                    is_read,
                    is_written,
                    false,
                );
            }
            other => {
                if let Some(member) = other.as_member_expression() {
                    match member {
                        MemberExpression::StaticMemberExpression(m) => {
                            self.visit_expr(&m.object);
                        }
                        MemberExpression::ComputedMemberExpression(m) => {
                            self.visit_expr(&m.object);
                            self.visit_expr(&m.expression);
                        }
                        MemberExpression::PrivateFieldExpression(m) => {
                            self.visit_expr(&m.object);
                        }
                    }
                }
            }
        }
    }

    fn visit_jsx_element_name(&mut self, name: &JSXElementName<'_>) {
        match name {
            JSXElementName::Identifier(ident) => {
                if ident
                    .name
                    .as_str()
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_uppercase() || c == '_' || c == '$')
                {
                    self.record_ref(
                        ident.name.as_str(),
                        TextSpan::from(ident.span),
                        true,
                        false,
                        false,
                    );
                }
            }
            JSXElementName::IdentifierReference(ident) => {
                self.record_ref(
                    ident.name.as_str(),
                    TextSpan::from(ident.span),
                    true,
                    false,
                    false,
                );
            }
            JSXElementName::MemberExpression(member) => {
                self.visit_jsx_member_object(&member.object);
            }
            JSXElementName::NamespacedName(_) | JSXElementName::ThisExpression(_) => {}
        }
    }

    fn visit_jsx_member_object(&mut self, obj: &JSXMemberExpressionObject<'_>) {
        match obj {
            JSXMemberExpressionObject::IdentifierReference(ident) => {
                self.record_ref(
                    ident.name.as_str(),
                    TextSpan::from(ident.span),
                    true,
                    false,
                    false,
                );
            }
            JSXMemberExpressionObject::MemberExpression(m) => {
                self.visit_jsx_member_object(&m.object);
            }
            JSXMemberExpressionObject::ThisExpression(_) => {}
        }
    }

    fn visit_jsx_element(&mut self, el: &JSXElement<'_>) {
        self.visit_jsx_element_name(&el.opening_element.name);
        for attr in &el.opening_element.attributes {
            match attr {
                JSXAttributeItem::Attribute(a) => {
                    if let Some(val) = &a.value {
                        match val {
                            JSXAttributeValue::ExpressionContainer(c) => {
                                self.visit_jsx_expr(&c.expression);
                            }
                            JSXAttributeValue::Element(child_el) => {
                                self.visit_jsx_element(child_el);
                            }
                            JSXAttributeValue::Fragment(frag) => {
                                for child in &frag.children {
                                    self.visit_jsx_child(child);
                                }
                            }
                            JSXAttributeValue::StringLiteral(_) => {}
                        }
                    }
                }
                JSXAttributeItem::SpreadAttribute(s) => {
                    self.visit_expr(&s.argument);
                }
            }
        }
        for child in &el.children {
            self.visit_jsx_child(child);
        }
    }

    fn visit_jsx_child(&mut self, child: &JSXChild<'_>) {
        match child {
            JSXChild::Element(el) => {
                self.visit_jsx_element(el);
            }
            JSXChild::Fragment(frag) => {
                for c in &frag.children {
                    self.visit_jsx_child(c);
                }
            }
            JSXChild::ExpressionContainer(c) => {
                self.visit_jsx_expr(&c.expression);
            }
            JSXChild::Spread(s) => {
                self.visit_expr(&s.expression);
            }
            JSXChild::Text(_) => {}
        }
    }

    fn visit_jsx_expr(&mut self, expr: &JSXExpression<'_>) {
        if let Some(e) = expr.as_expression() {
            self.visit_expr(e);
        }
    }
}
