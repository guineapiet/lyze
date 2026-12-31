mod class;
mod expr;
mod hoist;
mod jsdoc;
mod jsx;
mod pat;
mod stmt;

use std::collections::HashMap;

use lyze_syntax::{JsParseMode, TextSpan, extract_all_typedefs};
use oxc_ast::ast::{
    BindingIdentifier, Comment, Expression, Program, PropertyKey, Statement, StringLiteral,
    VariableDeclarationKind,
};

use crate::hir::{
    BindingData, BindingId, BindingKind, Expr, ExprId, HirSourceMap, HirUnit, Redeclaration,
    RedeclarationSpan, RefId, ReferenceData, ScopeData, ScopeId, ScopeKind, Stmt, StmtId,
    TopLevelDecl,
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

pub(super) fn binding_kind_from_var_decl(kind: VariableDeclarationKind) -> BindingKind {
    match kind {
        VariableDeclarationKind::Var => BindingKind::Var,
        VariableDeclarationKind::Let => BindingKind::Let,
        VariableDeclarationKind::Const
        | VariableDeclarationKind::Using
        | VariableDeclarationKind::AwaitUsing => BindingKind::Const,
    }
}

pub(super) fn string_literal_value(lit: &StringLiteral<'_>) -> Box<str> {
    lit.value.as_str().unwrap_or_default().into()
}

pub(super) fn property_key_static_name(key: &PropertyKey<'_>) -> Option<Box<str>> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().into()),
        PropertyKey::PrivateIdentifier(id) => Some(format!("#{}", id.name).into()),
        PropertyKey::StaticStringLiteral(s) | PropertyKey::StringLiteral(s) => {
            Some(string_literal_value(s))
        }
        PropertyKey::StaticNumericLiteral(n) | PropertyKey::NumericLiteral(n) => Some(
            n.raw
                .as_ref()
                .map(|r| r.as_str().into())
                .unwrap_or_else(|| n.value.to_string().into()),
        ),
        _ => match key.as_expression()? {
            Expression::StringLiteral(s) => Some(string_literal_value(s)),
            Expression::NumericLiteral(n) => Some(
                n.raw
                    .as_ref()
                    .map(|r| r.as_str().into())
                    .unwrap_or_else(|| n.value.to_string().into()),
            ),
            Expression::StaticMemberExpression(mem) => {
                if let Expression::Identifier(obj) = &mem.object
                    && obj.name.as_str() == "Symbol"
                {
                    Some(format!("[Symbol.{}]", mem.property.name.as_str()).into())
                } else {
                    None
                }
            }
            _ => None,
        },
    }
}

pub(super) const MAX_RECURSION_DEPTH: u32 = 256;

pub(super) struct Lowerer<'src> {
    pub(super) hir: HirUnit,
    pub(super) source_map: HirSourceMap,
    pub(super) root_scope: ScopeId,
    pub(super) current_scope: ScopeId,
    pub(super) scope_bindings: Vec<HashMap<Box<str>, BindingId>>,
    pub(super) predeclared: HashMap<(u32, u32), BindingId>,
    pub(super) order: u32,
    pub(super) recursion_depth: u32,
    pub(super) source: &'src str,
    pub(super) comments: &'src [Comment],
}

impl<'src> Lowerer<'src> {
    pub(super) fn new(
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
            recursion_depth: 0,
            source,
            comments,
        }
    }

    #[inline]
    pub(super) fn alloc_expr(&mut self, expr: Expr, span: TextSpan) -> ExprId {
        let id = ExprId(self.hir.exprs.len() as u32);
        self.hir.exprs.push(expr);
        self.source_map.expr_spans.push(span);
        id
    }

    #[inline]
    pub(super) fn alloc_stmt(&mut self, stmt: Stmt, span: TextSpan) -> StmtId {
        let id = StmtId(self.hir.stmts.len() as u32);
        self.hir.stmts.push(stmt);
        self.source_map.stmt_spans.push(span);
        id
    }

    #[inline]
    pub(super) fn next_order(&mut self) -> u32 {
        let current = self.order;
        self.order = self.order.saturating_add(1);
        current
    }

    #[inline]
    pub(super) fn scope_data(&self, scope: ScopeId) -> &ScopeData {
        &self.hir.scopes[scope.0 as usize]
    }

    pub(super) fn push_scope(&mut self, kind: ScopeKind, is_strict: bool) -> ScopeId {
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

    pub(super) fn pop_scope(&mut self, prev: ScopeId) {
        self.current_scope = prev;
    }

    pub(super) fn declare_binding(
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

    pub(super) fn resolve_name(&self, name: &str, scope: ScopeId) -> Option<BindingId> {
        let mut cur = Some(scope);
        while let Some(s) = cur {
            if let Some(&id) = self.scope_bindings[s.0 as usize].get(name) {
                return Some(id);
            }
            cur = self.scope_data(s).parent;
        }
        None
    }

    pub(super) fn record_ref(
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
}
