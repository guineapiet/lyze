use std::collections::HashMap;

use lyze_syntax::{
    JsDocInfo, JsParseMode, TextSpan, TypeExpr, extract_all_typedefs, extract_leading_jsdoc,
};
use oxc_ast::ast::{
    Argument, ArrayAssignmentTargetElement, ArrayExpressionElement, ArrowFunctionBody,
    AssignmentOperator, AssignmentTarget, AssignmentTargetMaybeDefault, AssignmentTargetProperty,
    BinaryOperator, BindingIdentifier, BindingPattern, CallExpression, ChainElement, Class,
    ClassElement, Comment, Declaration, ExportDefaultDeclarationKind, ExportNamedDeclaration,
    Expression, ForStatementInit, ForStatementLeft, FormalParameters, Function,
    ImportDeclarationSpecifier, JSXAttributeItem, JSXAttributeValue, JSXChild, JSXElement,
    JSXElementName, JSXExpression, JSXMemberExpressionObject, LogicalOperator, MemberExpression,
    MethodDefinitionKind, ObjectPropertyKind, Program, PropertyKey, SimpleAssignmentTarget,
    Statement, StringLiteral, TemplateLiteral, UnaryOperator, UpdateOperator, VariableDeclaration,
    VariableDeclarationKind,
};
use oxc_span::GetSpan;

use crate::hir::{
    ArrayItem, AssignOp, AssignTarget, BinaryOp, BindingData, BindingId, BindingKind, ClassData,
    ClassField, ClassMethod, ClassMethodKind, Expr, ExprId, FunctionData, HirSourceMap, HirUnit,
    ImportSpec, LogicalOp, ObjectProp, ParamData, Pattern, Redeclaration, RedeclarationSpan, RefId,
    ReferenceData, ScopeData, ScopeId, ScopeKind, Stmt, StmtId, SwitchCase, TopLevelDecl, UnaryOp,
    VarDeclarator,
};

pub(crate) fn lower_program(
    program: &Program<'_>,
    source: &str,
    mode: JsParseMode,
    has_syntax_errors: bool,
) -> (HirUnit, HirSourceMap) {
    let is_module = detect_is_module(program, mode);
    let root_strict = is_module
        || program
            .directives
            .iter()
            .any(|d| d.directive.as_str() == "use strict");

    let mut lowerer = Lowerer::new(
        is_module,
        has_syntax_errors,
        root_strict,
        source,
        &program.comments,
    );
    if mode == JsParseMode::Dts {
        let (typedefs, dts_exports) = crate::dts::lower_dts_program(program);
        lowerer.hir.typedefs = typedefs;
        lowerer.hir.dts_exports = dts_exports;
    } else {
        lowerer.hir.typedefs = extract_all_typedefs(source, &program.comments);
    }
    lowerer.hoist_stmt_list(&program.body, lowerer.root_scope, true);
    let root_stmts = lowerer.visit_stmt_list(&program.body);
    lowerer.hir.root_stmts = root_stmts;
    lowerer.mark_all_jsdoc_type_refs_read();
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

fn canonical_f64_bits(value: f64) -> u64 {
    if value.is_nan() {
        f64::NAN.to_bits()
    } else if value == 0.0 {
        0.0f64.to_bits()
    } else {
        value.to_bits()
    }
}

fn map_unary_op(op: UnaryOperator) -> UnaryOp {
    match op {
        UnaryOperator::Typeof => UnaryOp::Typeof,
        UnaryOperator::LogicalNot => UnaryOp::Not,
        UnaryOperator::UnaryNegation => UnaryOp::Neg,
        UnaryOperator::UnaryPlus => UnaryOp::Plus,
        UnaryOperator::BitwiseNot => UnaryOp::BitNot,
        UnaryOperator::Void => UnaryOp::Void,
        UnaryOperator::Delete => UnaryOp::Delete,
    }
}

fn map_binary_op(op: BinaryOperator) -> BinaryOp {
    match op {
        BinaryOperator::Addition => BinaryOp::Add,
        BinaryOperator::Subtraction => BinaryOp::Sub,
        BinaryOperator::Multiplication => BinaryOp::Mul,
        BinaryOperator::Division => BinaryOp::Div,
        BinaryOperator::Remainder => BinaryOp::Mod,
        BinaryOperator::Exponential => BinaryOp::Pow,
        BinaryOperator::Equality => BinaryOp::Eq,
        BinaryOperator::Inequality => BinaryOp::Neq,
        BinaryOperator::StrictEquality => BinaryOp::StrictEq,
        BinaryOperator::StrictInequality => BinaryOp::StrictNeq,
        BinaryOperator::LessThan => BinaryOp::Lt,
        BinaryOperator::LessEqualThan => BinaryOp::Lte,
        BinaryOperator::GreaterThan => BinaryOp::Gt,
        BinaryOperator::GreaterEqualThan => BinaryOp::Gte,
        BinaryOperator::In => BinaryOp::In,
        BinaryOperator::Instanceof => BinaryOp::Instanceof,
        BinaryOperator::BitwiseAnd => BinaryOp::BitAnd,
        BinaryOperator::BitwiseOR => BinaryOp::BitOr,
        BinaryOperator::BitwiseXOR => BinaryOp::BitXor,
        BinaryOperator::ShiftLeft => BinaryOp::Shl,
        BinaryOperator::ShiftRight => BinaryOp::Shr,
        BinaryOperator::ShiftRightZeroFill => BinaryOp::Ushr,
    }
}

fn map_logical_op(op: LogicalOperator) -> LogicalOp {
    match op {
        LogicalOperator::And => LogicalOp::And,
        LogicalOperator::Or => LogicalOp::Or,
        LogicalOperator::Coalesce => LogicalOp::NullishCoalesce,
    }
}

fn map_assign_op(op: AssignmentOperator) -> AssignOp {
    match op {
        AssignmentOperator::Assign => AssignOp::Assign,
        AssignmentOperator::Addition => AssignOp::AddAssign,
        _ => AssignOp::OtherAssign,
    }
}

fn binding_kind_from_var_decl(kind: VariableDeclarationKind) -> BindingKind {
    match kind {
        VariableDeclarationKind::Var => BindingKind::Var,
        VariableDeclarationKind::Let => BindingKind::Let,
        VariableDeclarationKind::Const
        | VariableDeclarationKind::Using
        | VariableDeclarationKind::AwaitUsing => BindingKind::Const,
    }
}

fn string_literal_value(lit: &StringLiteral<'_>) -> Box<str> {
    lit.value.as_str().unwrap_or_default().into()
}

fn property_key_static_name(key: &PropertyKey<'_>) -> Option<Box<str>> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().into()),
        PropertyKey::PrivateIdentifier(id) => Some(format!("#{}", id.name).into()),
        _ => match key.as_expression()? {
            Expression::StringLiteral(s) => Some(string_literal_value(s)),
            Expression::NumericLiteral(n) => Some(n.value.to_string().into()),
            _ => None,
        },
    }
}

struct Lowerer<'src> {
    hir: HirUnit,
    source_map: HirSourceMap,
    root_scope: ScopeId,
    current_scope: ScopeId,
    scope_bindings: Vec<HashMap<Box<str>, BindingId>>,
    predeclared: HashMap<(u32, u32), BindingId>,
    order: u32,
    source: &'src str,
    comments: &'src [Comment],
}

impl<'src> Lowerer<'src> {
    fn new(
        is_module: bool,
        has_syntax_errors: bool,
        root_strict: bool,
        source: &'src str,
        comments: &'src [Comment],
    ) -> Self {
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
            source,
            comments,
        }
    }

    fn attach_jsdoc(&mut self, binding: BindingId, target_start: u32) {
        if let Some(parsed) = extract_leading_jsdoc(self.source, self.comments, target_start) {
            let info = parsed.info;
            if info.summary.is_some()
                || info.type_ann.is_some()
                || !info.params.is_empty()
                || info.returns.is_some()
                || info.deprecated.is_some()
            {
                self.hir.binding_jsdoc.push((binding, info));
            }
        }
    }

    fn mark_all_jsdoc_type_refs_read(&mut self) {
        let mut names = Vec::new();
        for (_, info) in &self.hir.binding_jsdoc {
            collect_jsdoc_type_names(info, &mut names);
        }
        for td in &self.hir.typedefs {
            collect_type_expr_names(&td.ty, &mut names);
        }
        for name in names {
            if let Some(id) = self.resolve_name(&name, self.root_scope) {
                self.hir.bindings[id.0 as usize].is_read = true;
            }
        }
    }

    #[inline]
    fn alloc_expr(&mut self, expr: Expr, span: TextSpan) -> ExprId {
        let id = ExprId(self.hir.exprs.len() as u32);
        self.hir.exprs.push(expr);
        self.source_map.expr_spans.push(span);
        id
    }

    #[inline]
    fn alloc_stmt(&mut self, stmt: Stmt, span: TextSpan) -> StmtId {
        let id = StmtId(self.hir.stmts.len() as u32);
        self.hir.stmts.push(stmt);
        self.source_map.stmt_spans.push(span);
        id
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

    fn lower_pattern_with_defaults(&mut self, pattern: &BindingPattern<'_>) -> Pattern {
        match pattern {
            BindingPattern::BindingIdentifier(ident) => self
                .predeclared
                .get(&(ident.span.start, ident.span.end))
                .copied()
                .map_or(Pattern::Other, Pattern::Ident),
            BindingPattern::ObjectPattern(obj) => {
                let mut entries = Vec::with_capacity(obj.properties.len());
                for prop in &obj.properties {
                    self.visit_property_key(&prop.key);
                    let key_name = property_key_static_name(&prop.key).unwrap_or_default();
                    let (inner_pat, default_expr) = self.lower_pattern_and_default(&prop.value);
                    entries.push((key_name, inner_pat, default_expr));
                }
                let rest = obj
                    .rest
                    .as_ref()
                    .map(|r| Box::new(self.lower_pattern_with_defaults(&r.argument)));
                Pattern::Object {
                    props: entries,
                    rest,
                }
            }
            BindingPattern::ArrayPattern(arr) => {
                let mut entries = Vec::with_capacity(arr.elements.len());
                for elem in &arr.elements {
                    if let Some(p) = elem.as_binding_pattern() {
                        let (inner_pat, default_expr) = self.lower_pattern_and_default(p);
                        entries.push((Some(inner_pat), default_expr));
                    } else {
                        entries.push((None, None));
                    }
                }
                let rest = arr
                    .rest
                    .as_ref()
                    .map(|r| Box::new(self.lower_pattern_with_defaults(&r.argument)));
                Pattern::Array {
                    elements: entries,
                    rest,
                }
            }
            BindingPattern::AssignmentPattern(assign) => {
                let pat = self.lower_pattern_with_defaults(&assign.left);
                self.visit_expr(&assign.right);
                pat
            }
        }
    }

    fn lower_pattern_and_default(
        &mut self,
        pattern: &BindingPattern<'_>,
    ) -> (Pattern, Option<ExprId>) {
        if let BindingPattern::AssignmentPattern(assign) = pattern {
            let pat = self.lower_pattern_with_defaults(&assign.left);
            let default_expr = self.visit_expr(&assign.right);
            (pat, Some(default_expr))
        } else {
            (self.lower_pattern_with_defaults(pattern), None)
        }
    }

    fn declare_pattern_immediate(
        &mut self,
        pattern: &BindingPattern<'_>,
        target_scope: ScopeId,
        kind: BindingKind,
        out: &mut Vec<BindingId>,
    ) -> (Option<BindingId>, Option<ExprId>) {
        match pattern {
            BindingPattern::BindingIdentifier(ident) => {
                let id = self.declare_binding(target_scope, ident, kind, 0);
                out.push(id);
                (Some(id), None)
            }
            BindingPattern::ObjectPattern(obj) => {
                for prop in &obj.properties {
                    self.visit_property_key(&prop.key);
                    self.declare_pattern_immediate(&prop.value, target_scope, kind, out);
                }
                if let Some(rest) = &obj.rest {
                    self.declare_pattern_immediate(&rest.argument, target_scope, kind, out);
                }
                (None, None)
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
                (None, None)
            }
            BindingPattern::AssignmentPattern(assign) => {
                let (binding, _) =
                    self.declare_pattern_immediate(&assign.left, target_scope, kind, out);
                let default = self.visit_expr(&assign.right);
                (binding, Some(default))
            }
        }
    }

    fn first_binding_in_pattern(&self, pattern: &BindingPattern<'_>) -> Option<BindingId> {
        match pattern {
            BindingPattern::BindingIdentifier(ident) => self
                .predeclared
                .get(&(ident.span.start, ident.span.end))
                .copied(),
            BindingPattern::AssignmentPattern(assign) => {
                self.first_binding_in_pattern(&assign.left)
            }
            _ => None,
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
    ) -> (RefId, Option<BindingId>) {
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

        let ref_id = RefId(self.hir.references.len() as u32);
        self.hir.references.push(ReferenceData {
            name: name.into(),
            scope,
            resolved,
            use_order,
            in_typeof,
            is_tdz,
        });
        self.source_map.reference_spans.push(span);
        (ref_id, resolved)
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

    fn visit_stmt_list(&mut self, stmts: &[Statement<'_>]) -> Vec<StmtId> {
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

    fn visit_stmt(&mut self, stmt: &Statement<'_>) -> StmtId {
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
                let data = self.visit_function(func, false);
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
                let (binding, right) = self.visit_for_left_and_right(&for_in.left, &for_in.right);
                let body = self.visit_stmt(&for_in.body);
                self.pop_scope(prev);
                Stmt::ForIn {
                    binding,
                    right,
                    body,
                }
            }
            Statement::ForOfStatement(for_of) => {
                let prev = self.current_scope;
                let (binding, right) = self.visit_for_left_and_right(&for_of.left, &for_of.right);
                let body = self.visit_stmt(&for_of.body);
                self.pop_scope(prev);
                Stmt::ForOf {
                    binding,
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
                return self.visit_stmt(&l.body);
            }
            Statement::WithStatement(w) => {
                self.visit_expr(&w.object);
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
                        let (b, _) = self.declare_pattern_immediate(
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
                    let data = self.visit_function(func, false);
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
            Statement::BreakStatement(_) => Stmt::Break,
            Statement::ContinueStatement(_) => Stmt::Continue,
            Statement::EmptyStatement(_) | Statement::DebuggerStatement(_) => Stmt::Empty,
            _ => Stmt::Empty,
        };
        self.alloc_stmt(lowered, span)
    }

    fn visit_for_left_and_right(
        &mut self,
        left: &ForStatementLeft<'_>,
        right_expr: &Expression<'_>,
    ) -> (Option<BindingId>, ExprId) {
        match left {
            ForStatementLeft::VariableDeclaration(decl) => {
                if decl.kind != VariableDeclarationKind::Var {
                    let scope = self.push_scope(ScopeKind::For, false);
                    let fn_scope = self.scope_data(scope).fn_scope;
                    self.hoist_var_decl(decl, scope, fn_scope);
                }
                let right = self.visit_expr(right_expr);
                let first = decl
                    .declarations
                    .first()
                    .and_then(|d| self.first_binding_in_pattern(&d.id));
                self.visit_var_decl(decl, None);
                (first, right)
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
                (binding, right)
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
            let pattern = self.lower_pattern_with_defaults(&declarator.id);
            self.finish_pattern_init(&declarator.id, declarator.init.is_some());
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
                let data = self.visit_function(func, false);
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

    fn visit_function(&mut self, func: &Function<'_>, is_expr: bool) -> FunctionData {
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
            is_arrow: false,
        }
    }

    fn visit_formal_params(
        &mut self,
        params: &FormalParameters<'_>,
        fn_scope: ScopeId,
    ) -> Vec<ParamData> {
        let mut group = Vec::new();
        let mut param_data =
            Vec::with_capacity(params.items.len() + usize::from(params.rest.is_some()));
        for param in &params.items {
            let (binding, pattern_default) = self.declare_pattern_immediate(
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
                default,
                is_rest: false,
            });
        }
        if let Some(rest) = &params.rest {
            let (binding, default) = self.declare_pattern_immediate(
                &rest.rest.argument,
                fn_scope,
                BindingKind::Param,
                &mut group,
            );
            param_data.push(ParamData {
                binding,
                default,
                is_rest: true,
            });
        }
        if !group.is_empty() {
            self.hir.param_groups.push(group);
        }
        param_data
    }

    fn visit_class(&mut self, class: &Class<'_>, is_expr: bool) -> ClassData {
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
        let mut methods = Vec::new();
        let mut fields = Vec::new();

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
                    let func = self.visit_function(&method.value, false);
                    if method.kind == MethodDefinitionKind::Constructor {
                        constructor = Some(func);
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
                        methods.push(ClassMethod {
                            name: method_name,
                            kind,
                            func,
                            is_static: method.r#static,
                            jsdoc,
                        });
                    }
                }
                ClassElement::PropertyDefinition(prop) => {
                    self.visit_property_key(&prop.key);
                    let init = prop.value.as_ref().map(|val| self.visit_expr(val));
                    let field_name = property_key_static_name(&prop.key).unwrap_or_default();
                    fields.push(ClassField {
                        name: field_name,
                        init,
                        is_static: prop.r#static,
                    });
                }
                ClassElement::AccessorProperty(acc) => {
                    self.visit_property_key(&acc.key);
                    let init = acc.value.as_ref().map(|val| self.visit_expr(val));
                    let field_name = property_key_static_name(&acc.key).unwrap_or_default();
                    fields.push(ClassField {
                        name: field_name,
                        init,
                        is_static: acc.r#static,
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
            methods,
            fields,
        }
    }

    fn visit_expr(&mut self, expr: &Expression<'_>) -> ExprId {
        let span = TextSpan::from(expr.span());
        let lowered = match expr {
            Expression::NullLiteral(_) => Expr::Null,
            Expression::BooleanLiteral(b) => Expr::Bool(b.value),
            Expression::NumericLiteral(n) => Expr::Number(canonical_f64_bits(n.value)),
            Expression::StringLiteral(s) => Expr::Str(string_literal_value(s)),
            Expression::BigIntLiteral(bi) => Expr::BigInt(parse_bigint_literal(bi.value.as_str())),
            Expression::RegExpLiteral(re) => Expr::RegExp {
                pattern: re.regex.pattern.text.as_str().into(),
                flags: re.regex.flags.to_string().into(),
            },
            Expression::ThisExpression(_) => Expr::This,
            Expression::Identifier(ident) => {
                if ident.name.as_str() == "undefined"
                    && self.resolve_name("undefined", self.current_scope).is_none()
                {
                    let (_, _) = self.record_ref(
                        ident.name.as_str(),
                        TextSpan::from(ident.span),
                        true,
                        false,
                        false,
                    );
                    Expr::Undefined
                } else {
                    let (ref_id, _) = self.record_ref(
                        ident.name.as_str(),
                        TextSpan::from(ident.span),
                        true,
                        false,
                        false,
                    );
                    Expr::Ident { ref_id }
                }
            }
            Expression::UnaryExpression(unary) => {
                let op = map_unary_op(unary.operator);
                if unary.operator == UnaryOperator::Typeof
                    && let Expression::Identifier(ident) = &unary.argument
                {
                    let arg_span = TextSpan::from(ident.span);
                    let (ref_id, _) =
                        self.record_ref(ident.name.as_str(), arg_span, true, false, true);
                    let arg = self.alloc_expr(Expr::Ident { ref_id }, arg_span);
                    return self.alloc_expr(Expr::Unary { op, arg }, span);
                }
                let arg = self.visit_expr(&unary.argument);
                Expr::Unary { op, arg }
            }
            Expression::BinaryExpression(bin) => {
                let left = self.visit_expr(&bin.left);
                let right = self.visit_expr(&bin.right);
                Expr::Binary {
                    op: map_binary_op(bin.operator),
                    left,
                    right,
                }
            }
            Expression::LogicalExpression(log) => {
                let left = self.visit_expr(&log.left);
                let right = self.visit_expr(&log.right);
                Expr::Logical {
                    op: map_logical_op(log.operator),
                    left,
                    right,
                }
            }
            Expression::ConditionalExpression(cond) => {
                let test = self.visit_expr(&cond.test);
                let consequent = self.visit_expr(&cond.consequent);
                let alternate = self.visit_expr(&cond.alternate);
                Expr::Conditional {
                    test,
                    consequent,
                    alternate,
                }
            }
            Expression::SequenceExpression(seq) => {
                let mut last = None;
                for e in &seq.expressions {
                    last = Some(self.visit_expr(e));
                }
                if let Some(last_id) = last {
                    return last_id;
                }
                Expr::Other
            }
            Expression::AssignmentExpression(assign) => {
                let is_compound = assign.operator.is_assign()
                    && !matches!(assign.operator, AssignmentOperator::Assign);
                let target = self.visit_assignment_target(&assign.left, is_compound, true);
                let value = self.visit_expr(&assign.right);
                Expr::Assign {
                    target,
                    op: map_assign_op(assign.operator),
                    value,
                }
            }
            Expression::UpdateExpression(upd) => {
                let target = match self.visit_simple_assignment_target(&upd.argument, true, true) {
                    AssignTarget::Binding { binding, .. } => binding,
                    _ => None,
                };
                Expr::Update {
                    target,
                    is_inc: upd.operator == UpdateOperator::Increment,
                }
            }
            Expression::CallExpression(call) => self.visit_call_expr(call),
            Expression::NewExpression(new_expr) => {
                let callee = self.visit_expr(&new_expr.callee);
                let args = new_expr
                    .arguments
                    .iter()
                    .map(|arg| self.visit_argument(arg))
                    .collect();
                Expr::New { callee, args }
            }
            Expression::ChainExpression(chain) => self.visit_chain_element(&chain.expression),
            Expression::StaticMemberExpression(member) => {
                let object = self.visit_expr(&member.object);
                Expr::Member {
                    object,
                    prop: member.property.name.as_str().into(),
                    optional: member.optional,
                }
            }
            Expression::ComputedMemberExpression(member) => {
                let object = self.visit_expr(&member.object);
                let index = self.visit_expr(&member.expression);
                Expr::Index {
                    object,
                    index,
                    optional: member.optional,
                }
            }
            Expression::PrivateFieldExpression(member) => {
                let object = self.visit_expr(&member.object);
                Expr::Member {
                    object,
                    prop: format!("#{}", member.field.name).into(),
                    optional: member.optional,
                }
            }
            Expression::ObjectExpression(obj) => {
                let mut props = Vec::with_capacity(obj.properties.len());
                for prop in &obj.properties {
                    match prop {
                        ObjectPropertyKind::ObjectProperty(p) => {
                            if let Some(name) = property_key_static_name(&p.key) {
                                let value = self.visit_expr(&p.value);
                                props.push(ObjectProp::Prop { key: name, value });
                            } else {
                                let key = self.visit_property_key(&p.key);
                                let value = self.visit_expr(&p.value);
                                if let Some(key) = key {
                                    props.push(ObjectProp::Computed { key, value });
                                } else {
                                    props.push(ObjectProp::Prop {
                                        key: Box::from(""),
                                        value,
                                    });
                                }
                            }
                        }
                        ObjectPropertyKind::MethodProperty(m) => {
                            let static_name = property_key_static_name(&m.key);
                            let key_expr = if static_name.is_none() {
                                self.visit_property_key(&m.key)
                            } else {
                                None
                            };
                            let func_span = TextSpan::from(m.value.span);
                            let func = self.visit_function(&m.value, false);
                            let value = self.alloc_expr(Expr::Function(func), func_span);
                            if let Some(name) = static_name {
                                props.push(ObjectProp::Prop { key: name, value });
                            } else if let Some(key) = key_expr {
                                props.push(ObjectProp::Computed { key, value });
                            } else {
                                props.push(ObjectProp::Prop {
                                    key: Box::from(""),
                                    value,
                                });
                            }
                        }
                        ObjectPropertyKind::SpreadProperty(s) => {
                            let expr = self.visit_expr(&s.argument);
                            props.push(ObjectProp::Spread(expr));
                        }
                    }
                }
                Expr::Object(props)
            }
            Expression::ArrayExpression(arr) => {
                let mut items = Vec::with_capacity(arr.elements.len());
                for elem in &arr.elements {
                    match elem {
                        ArrayExpressionElement::SpreadElement(s) => {
                            let expr = self.visit_expr(&s.argument);
                            items.push(ArrayItem::Spread(expr));
                        }
                        ArrayExpressionElement::Elision(_) => {}
                        other => {
                            if let Some(e) = other.as_expression() {
                                let expr = self.visit_expr(e);
                                items.push(ArrayItem::Expr(expr));
                            }
                        }
                    }
                }
                Expr::Array(items)
            }
            Expression::FunctionExpression(func) => Expr::Function(self.visit_function(func, true)),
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
                let params = self.visit_formal_params(&arrow.params, fn_scope);
                let (body, expr_body) = match &arrow.body {
                    ArrowFunctionBody::FunctionBody(body) => {
                        self.hoist_stmt_list(&body.statements, fn_scope, true);
                        (self.visit_stmt_list(&body.statements), None)
                    }
                    other => (
                        Vec::new(),
                        other.as_expression().map(|e| self.visit_expr(e)),
                    ),
                };
                self.pop_scope(prev);
                Expr::Function(FunctionData {
                    name: None,
                    params,
                    body,
                    expr_body,
                    is_async: arrow.r#async,
                    is_arrow: true,
                })
            }
            Expression::ClassExpression(class) => Expr::Class(self.visit_class(class, true)),
            Expression::TemplateLiteral(tpl) => {
                let (quasis, exprs) = self.visit_template_literal(tpl);
                Expr::Template { quasis, exprs }
            }
            Expression::TaggedTemplateExpression(tagged) => {
                let tag = self.visit_expr(&tagged.tag);
                let (quasis, exprs) = self.visit_template_literal(&tagged.quasi);
                let quasi_span = TextSpan::from(tagged.quasi.span);
                let quasi_id = self.alloc_expr(Expr::Template { quasis, exprs }, quasi_span);
                Expr::Call {
                    callee: tag,
                    args: vec![quasi_id],
                    optional: false,
                }
            }
            Expression::AwaitExpression(await_expr) => {
                let arg = self.visit_expr(&await_expr.argument);
                Expr::Await(arg)
            }
            Expression::YieldExpression(yield_expr) => {
                if let Some(arg) = &yield_expr.argument {
                    self.visit_expr(arg);
                }
                Expr::Other
            }
            Expression::ParenthesizedExpression(paren) => {
                return self.visit_expr(&paren.expression);
            }
            Expression::ImportExpression(imp) => {
                self.visit_expr(&imp.source);
                if let Some(opts) = &imp.options {
                    self.visit_expr(opts);
                }
                Expr::Other
            }
            Expression::JSXElement(el) => {
                self.visit_jsx_element(el);
                Expr::JsxElement
            }
            Expression::JSXFragment(frag) => {
                for child in &frag.children {
                    self.visit_jsx_child(child);
                }
                Expr::JsxElement
            }
            _ => Expr::Other,
        };
        self.alloc_expr(lowered, span)
    }

    fn visit_call_expr(&mut self, call: &CallExpression<'_>) -> Expr {
        let callee = self.visit_expr(&call.callee);
        let args = call
            .arguments
            .iter()
            .map(|arg| self.visit_argument(arg))
            .collect();
        Expr::Call {
            callee,
            args,
            optional: call.optional,
        }
    }

    fn visit_chain_expr(&mut self, expr: &Expression<'_>) -> (ExprId, bool) {
        let span = TextSpan::from(expr.span());
        match expr {
            Expression::StaticMemberExpression(m) => {
                let (object, inner_opt) = self.visit_chain_expr(&m.object);
                let optional = m.optional || inner_opt;
                let id = self.alloc_expr(
                    Expr::Member {
                        object,
                        prop: m.property.name.as_str().into(),
                        optional,
                    },
                    span,
                );
                (id, optional)
            }
            Expression::ComputedMemberExpression(m) => {
                let (object, inner_opt) = self.visit_chain_expr(&m.object);
                let index = self.visit_expr(&m.expression);
                let optional = m.optional || inner_opt;
                let id = self.alloc_expr(
                    Expr::Index {
                        object,
                        index,
                        optional,
                    },
                    span,
                );
                (id, optional)
            }
            Expression::PrivateFieldExpression(m) => {
                let (object, inner_opt) = self.visit_chain_expr(&m.object);
                let optional = m.optional || inner_opt;
                let id = self.alloc_expr(
                    Expr::Member {
                        object,
                        prop: format!("#{}", m.field.name).into(),
                        optional,
                    },
                    span,
                );
                (id, optional)
            }
            Expression::CallExpression(call) => {
                let (callee, inner_opt) = self.visit_chain_expr(&call.callee);
                let args = call
                    .arguments
                    .iter()
                    .map(|arg| self.visit_argument(arg))
                    .collect();
                let optional = call.optional || inner_opt;
                let id = self.alloc_expr(
                    Expr::Call {
                        callee,
                        args,
                        optional,
                    },
                    span,
                );
                (id, optional)
            }
            Expression::TSNonNullExpression(e) => {
                let (_, inner_opt) = self.visit_chain_expr(&e.expression);
                let id = self.alloc_expr(Expr::Other, span);
                (id, inner_opt)
            }
            other => (self.visit_expr(other), false),
        }
    }

    fn visit_chain_element(&mut self, elem: &ChainElement<'_>) -> Expr {
        match elem {
            ChainElement::CallExpression(call) => {
                let (callee, inner_opt) = self.visit_chain_expr(&call.callee);
                let args = call
                    .arguments
                    .iter()
                    .map(|arg| self.visit_argument(arg))
                    .collect();
                Expr::Call {
                    callee,
                    args,
                    optional: call.optional || inner_opt,
                }
            }
            ChainElement::StaticMemberExpression(m) => {
                let (object, inner_opt) = self.visit_chain_expr(&m.object);
                Expr::Member {
                    object,
                    prop: m.property.name.as_str().into(),
                    optional: m.optional || inner_opt,
                }
            }
            ChainElement::ComputedMemberExpression(m) => {
                let (object, inner_opt) = self.visit_chain_expr(&m.object);
                let index = self.visit_expr(&m.expression);
                Expr::Index {
                    object,
                    index,
                    optional: m.optional || inner_opt,
                }
            }
            ChainElement::PrivateFieldExpression(m) => {
                let (object, inner_opt) = self.visit_chain_expr(&m.object);
                Expr::Member {
                    object,
                    prop: format!("#{}", m.field.name).into(),
                    optional: m.optional || inner_opt,
                }
            }
            ChainElement::TSNonNullExpression(e) => {
                self.visit_chain_expr(&e.expression);
                Expr::Other
            }
        }
    }

    fn visit_argument(&mut self, arg: &Argument<'_>) -> ExprId {
        match arg {
            Argument::SpreadElement(s) => self.visit_expr(&s.argument),
            other => {
                if let Some(e) = other.as_expression() {
                    self.visit_expr(e)
                } else {
                    self.alloc_expr(Expr::Other, TextSpan::from(other.span()))
                }
            }
        }
    }

    fn visit_template_literal(
        &mut self,
        tpl: &TemplateLiteral<'_>,
    ) -> (Vec<Box<str>>, Vec<ExprId>) {
        let quasis = tpl
            .quasis
            .iter()
            .map(|q| {
                q.value
                    .cooked
                    .as_ref()
                    .and_then(|c| c.as_str())
                    .unwrap_or(q.value.raw.as_str())
                    .into()
            })
            .collect();
        let exprs = tpl.expressions.iter().map(|e| self.visit_expr(e)).collect();
        (quasis, exprs)
    }

    fn visit_property_key(&mut self, key: &PropertyKey<'_>) -> Option<ExprId> {
        key.as_expression().map(|expr| self.visit_expr(expr))
    }

    fn visit_assignment_target(
        &mut self,
        target: &AssignmentTarget<'_>,
        is_read: bool,
        is_written: bool,
    ) -> AssignTarget {
        if let Some(simple) = target.as_simple_assignment_target() {
            return self.visit_simple_assignment_target(simple, is_read, is_written);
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
        AssignTarget::Other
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
    ) -> AssignTarget {
        match target {
            SimpleAssignmentTarget::AssignmentTargetIdentifier(ident) => {
                let (ref_id, binding) = self.record_ref(
                    ident.name.as_str(),
                    TextSpan::from(ident.span),
                    is_read,
                    is_written,
                    false,
                );
                AssignTarget::Binding { binding, ref_id }
            }
            other => {
                if let Some(member) = other.as_member_expression() {
                    match member {
                        MemberExpression::StaticMemberExpression(m) => {
                            let object = self.visit_expr(&m.object);
                            AssignTarget::Member {
                                object,
                                prop: m.property.name.as_str().into(),
                            }
                        }
                        MemberExpression::ComputedMemberExpression(m) => {
                            let object = self.visit_expr(&m.object);
                            let index = self.visit_expr(&m.expression);
                            AssignTarget::Index { object, index }
                        }
                        MemberExpression::PrivateFieldExpression(m) => {
                            let object = self.visit_expr(&m.object);
                            AssignTarget::Member {
                                object,
                                prop: format!("#{}", m.field.name).into(),
                            }
                        }
                    }
                } else {
                    AssignTarget::Other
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
        _ => {}
    }
}

fn parse_bigint_literal(raw: &str) -> Option<i128> {
    let s = raw.trim().strip_suffix('n').unwrap_or(raw.trim());
    let cleaned: String = s.chars().filter(|&c| c != '_').collect();
    if let Some(hex) = cleaned
        .strip_prefix("0x")
        .or_else(|| cleaned.strip_prefix("0X"))
    {
        i128::from_str_radix(hex, 16).ok()
    } else if let Some(bin) = cleaned
        .strip_prefix("0b")
        .or_else(|| cleaned.strip_prefix("0B"))
    {
        i128::from_str_radix(bin, 2).ok()
    } else if let Some(oct) = cleaned
        .strip_prefix("0o")
        .or_else(|| cleaned.strip_prefix("0O"))
    {
        i128::from_str_radix(oct, 8).ok()
    } else {
        cleaned.parse::<i128>().ok()
    }
}
