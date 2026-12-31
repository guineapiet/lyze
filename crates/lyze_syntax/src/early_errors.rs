use std::collections::{HashMap, HashSet};

use oxc_ast::ast::{
    ArrowFunctionBody, BindingPattern, Class, ClassElement, ExportDefaultDeclaration,
    FormalParameters, Function, LabeledStatement, MethodDefinitionKind, Program, PropertyKey,
    Statement, VariableDeclarationKind,
};
use oxc_span::Span;

use crate::span::{SyntaxDiagnostic, TextSpan};

const MAX_DEPTH: usize = 256;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum PrivateKind {
    Value,
    Getter,
    Setter,
}

#[derive(Clone, Debug)]
struct ScopeFrame {
    lexical: HashSet<String>,
    vars: HashSet<String>,
    is_fn_boundary: bool,
}

pub(super) struct Checker {
    diags: Vec<SyntaxDiagnostic>,
    pub(super) strict: bool,
    pub(super) in_derived_ctor: bool,
    pub(super) in_method_or_ctor_or_field: bool,
    pub(super) in_loop: bool,
    pub(super) in_switch: bool,
    pub(super) labels: Vec<(String, bool)>,
    private_scopes: Vec<HashSet<String>>,
    scopes: Vec<ScopeFrame>,
    exported_names: HashSet<String>,
    pub(super) depth: usize,
}

impl Checker {
    fn new(is_module: bool) -> Self {
        Self {
            diags: Vec::new(),
            strict: is_module,
            in_derived_ctor: false,
            in_method_or_ctor_or_field: false,
            in_loop: false,
            in_switch: false,
            labels: Vec::new(),
            private_scopes: Vec::new(),
            scopes: vec![ScopeFrame {
                lexical: HashSet::new(),
                vars: HashSet::new(),
                is_fn_boundary: true,
            }],
            exported_names: HashSet::new(),
            depth: 0,
        }
    }

    pub(super) fn err(&mut self, span: Span, message: impl Into<String>) {
        self.diags.push(SyntaxDiagnostic {
            message: message.into(),
            span: TextSpan::new(span.start, span.end),
            help: None,
            labels: Vec::new(),
        });
    }

    fn push_block_scope(&mut self) {
        self.scopes.push(ScopeFrame {
            lexical: HashSet::new(),
            vars: HashSet::new(),
            is_fn_boundary: false,
        });
    }

    pub(super) fn push_fn_scope(&mut self) {
        self.scopes.push(ScopeFrame {
            lexical: HashSet::new(),
            vars: HashSet::new(),
            is_fn_boundary: true,
        });
    }

    pub(super) fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn declare_lexical(&mut self, name: &str, span: Span) {
        if self.strict && matches!(name, "eval" | "arguments") {
            self.err(
                span,
                format!("Binding `{name}` is not allowed in strict mode"),
            );
        }
        if let Some(frame) = self.scopes.last_mut() {
            frame.lexical.insert(name.to_owned());
        }
    }

    fn declare_var(&mut self, name: &str, span: Span) {
        if self.strict && matches!(name, "eval" | "arguments") {
            self.err(
                span,
                format!("Binding `{name}` is not allowed in strict mode"),
            );
        }
        for frame in self.scopes.iter_mut().rev() {
            frame.vars.insert(name.to_owned());
            if frame.is_fn_boundary {
                break;
            }
        }
    }

    pub(super) fn has_private(&self, name: &str) -> bool {
        self.private_scopes.iter().rev().any(|s| s.contains(name))
    }

    fn record_export(&mut self, name: &str, span: Span) {
        if !self.exported_names.insert(name.to_owned()) {
            self.err(span, format!("Duplicate export of `{name}`"));
        }
    }

    fn collect_pattern_names(pat: &BindingPattern<'_>, out: &mut Vec<(String, Span)>) {
        match pat {
            BindingPattern::BindingIdentifier(id) => out.push((id.name.to_string(), id.span)),
            BindingPattern::ObjectPattern(obj) => {
                for prop in &obj.properties {
                    Self::collect_pattern_names(&prop.value, out);
                }
                if let Some(rest) = &obj.rest {
                    Self::collect_pattern_names(&rest.argument, out);
                }
            }
            BindingPattern::ArrayPattern(arr) => {
                for elem in &arr.elements {
                    if let Some(p) = elem.as_binding_pattern() {
                        Self::collect_pattern_names(p, out);
                    }
                }
                if let Some(rest) = &arr.rest {
                    Self::collect_pattern_names(&rest.argument, out);
                }
            }
            BindingPattern::AssignmentPattern(ap) => Self::collect_pattern_names(&ap.left, out),
        }
    }

    fn is_simple_params(params: &FormalParameters<'_>) -> bool {
        params.rest.is_none()
            && params.items.iter().all(|p| {
                p.initializer.is_none() && matches!(p.pattern, BindingPattern::BindingIdentifier(_))
            })
    }

    pub(super) fn has_use_strict(directives: &[oxc_ast::ast::Directive<'_>]) -> bool {
        directives.iter().any(|d| d.directive == "use strict")
    }

    pub(super) fn check_params(&mut self, params: &FormalParameters<'_>, disallow_dups: bool) {
        let mut seen = HashSet::new();
        let mut names = Vec::new();
        for item in &params.items {
            Self::collect_pattern_names(&item.pattern, &mut names);
        }
        if let Some(rest) = &params.rest {
            Self::collect_pattern_names(&rest.rest.argument, &mut names);
        }
        for (name, span) in names {
            if self.strict && matches!(name.as_str(), "eval" | "arguments") {
                self.err(
                    span,
                    format!("Parameter name `{name}` is not allowed in strict mode"),
                );
            }
            if disallow_dups && !seen.insert(name.clone()) {
                self.err(span, format!("Duplicate parameter name `{name}`"));
            }
            if let Some(frame) = self.scopes.last_mut() {
                frame.vars.insert(name);
            }
        }
    }

    pub(super) fn check_function(
        &mut self,
        func: &Function<'_>,
        is_method: bool,
        is_derived_ctor: bool,
        is_ctor: bool,
    ) {
        if self.depth >= MAX_DEPTH {
            return;
        }
        self.depth += 1;
        let prev_strict = self.strict;
        let prev_derived = self.in_derived_ctor;
        let prev_method = self.in_method_or_ctor_or_field;
        let prev_loop = self.in_loop;
        let prev_switch = self.in_switch;
        let prev_labels = std::mem::take(&mut self.labels);

        let body_strict = func
            .body
            .as_ref()
            .is_some_and(|b| Self::has_use_strict(&b.directives));
        self.strict = prev_strict || body_strict;
        self.in_derived_ctor = is_derived_ctor;
        self.in_method_or_ctor_or_field = is_method || is_ctor;
        self.in_loop = false;
        self.in_switch = false;

        self.push_fn_scope();
        let disallow_dups =
            self.strict || is_method || is_ctor || !Self::is_simple_params(&func.params);
        self.check_params(&func.params, disallow_dups);
        if let Some(body) = &func.body {
            for stmt in &body.statements {
                self.visit_stmt(stmt);
            }
        }
        self.pop_scope();

        self.strict = prev_strict;
        self.in_derived_ctor = prev_derived;
        self.in_method_or_ctor_or_field = prev_method;
        self.in_loop = prev_loop;
        self.in_switch = prev_switch;
        self.labels = prev_labels;
        self.depth -= 1;
    }

    pub(super) fn check_class(&mut self, class: &Class<'_>) {
        if self.depth >= MAX_DEPTH {
            return;
        }
        self.depth += 1;
        let prev_strict = self.strict;
        self.strict = true;

        if let Some(heritage) = &class.heritage {
            self.visit_expr(&heritage.expression);
        }

        let mut priv_decls: HashMap<String, PrivateKind> = HashMap::new();
        let mut priv_names = HashSet::new();
        for elem in &class.body.body {
            let (name, span, kind) = match elem {
                ClassElement::PropertyDefinition(p) => {
                    let PropertyKey::PrivateIdentifier(id) = &p.key else {
                        continue;
                    };
                    (id.name.to_string(), id.span, PrivateKind::Value)
                }
                ClassElement::AccessorProperty(p) => {
                    let PropertyKey::PrivateIdentifier(id) = &p.key else {
                        continue;
                    };
                    (id.name.to_string(), id.span, PrivateKind::Value)
                }
                ClassElement::MethodDefinition(m) => {
                    let PropertyKey::PrivateIdentifier(id) = &m.key else {
                        continue;
                    };
                    let kind = match m.kind {
                        MethodDefinitionKind::Get => PrivateKind::Getter,
                        MethodDefinitionKind::Set => PrivateKind::Setter,
                        _ => PrivateKind::Value,
                    };
                    (id.name.to_string(), id.span, kind)
                }
                _ => continue,
            };
            priv_names.insert(name.clone());
            match priv_decls.get(&name).copied() {
                None => {
                    priv_decls.insert(name, kind);
                }
                Some(PrivateKind::Getter) if kind == PrivateKind::Setter => {}
                Some(PrivateKind::Setter) if kind == PrivateKind::Getter => {}
                Some(_) => {
                    self.err(span, format!("Duplicate private identifier `#{name}`"));
                }
            }
        }

        self.private_scopes.push(priv_names);
        let is_derived = class.heritage.is_some();
        for elem in &class.body.body {
            match elem {
                ClassElement::MethodDefinition(m) => {
                    if let Some(expr) = m.key.as_expression() {
                        self.visit_expr(expr);
                    }
                    let is_ctor = m.kind == MethodDefinitionKind::Constructor;
                    self.check_function(&m.value, !is_ctor, is_ctor && is_derived, is_ctor);
                }
                ClassElement::PropertyDefinition(p) => {
                    if let Some(expr) = p.key.as_expression() {
                        self.visit_expr(expr);
                    }
                    if let Some(val) = &p.value {
                        let prev_m = self.in_method_or_ctor_or_field;
                        self.in_method_or_ctor_or_field = true;
                        self.visit_expr(val);
                        self.in_method_or_ctor_or_field = prev_m;
                    }
                }
                ClassElement::AccessorProperty(p) => {
                    if let Some(val) = &p.value {
                        let prev_m = self.in_method_or_ctor_or_field;
                        self.in_method_or_ctor_or_field = true;
                        self.visit_expr(val);
                        self.in_method_or_ctor_or_field = prev_m;
                    }
                }
                ClassElement::StaticBlock(sb) => {
                    let prev_m = self.in_method_or_ctor_or_field;
                    self.in_method_or_ctor_or_field = true;
                    self.push_fn_scope();
                    for stmt in &sb.body {
                        self.visit_stmt(stmt);
                    }
                    self.pop_scope();
                    self.in_method_or_ctor_or_field = prev_m;
                }
                ClassElement::TSIndexSignature(_) => {}
            }
        }
        self.private_scopes.pop();
        self.strict = prev_strict;
        self.depth -= 1;
    }

    fn is_iteration_stmt(stmt: &Statement<'_>) -> bool {
        match stmt {
            Statement::ForStatement(_)
            | Statement::ForInStatement(_)
            | Statement::ForOfStatement(_)
            | Statement::WhileStatement(_)
            | Statement::DoWhileStatement(_) => true,
            Statement::LabeledStatement(ls) => Self::is_iteration_stmt(&ls.body),
            _ => false,
        }
    }

    pub(super) fn visit_stmt(&mut self, stmt: &Statement<'_>) {
        if self.depth >= MAX_DEPTH {
            return;
        }
        self.depth += 1;
        match stmt {
            Statement::BlockStatement(b) => {
                self.push_block_scope();
                for s in &b.body {
                    self.visit_stmt(s);
                }
                self.pop_scope();
            }
            Statement::ExpressionStatement(e) => self.visit_expr(&e.expression),
            Statement::IfStatement(i) => {
                self.visit_expr(&i.test);
                self.visit_stmt(&i.consequent);
                if let Some(alt) = &i.alternate {
                    self.visit_stmt(alt);
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    self.visit_expr(arg);
                }
            }
            Statement::ThrowStatement(t) => self.visit_expr(&t.argument),
            Statement::WithStatement(w) => {
                if self.strict {
                    self.err(w.span, "`with` statement is not allowed in strict mode");
                }
                self.visit_expr(&w.object);
                self.visit_stmt(&w.body);
            }
            Statement::LabeledStatement(ls) => {
                let LabeledStatement { label, body, .. } = ls.as_ref();
                let is_iter = Self::is_iteration_stmt(body);
                self.labels.push((label.name.to_string(), is_iter));
                self.visit_stmt(body);
                self.labels.pop();
            }
            Statement::BreakStatement(b) => {
                if let Some(label) = &b.label {
                    if !self.labels.iter().any(|(l, _)| l == label.name.as_str()) {
                        self.err(label.span, format!("Undefined label `{}`", label.name));
                    }
                } else if !self.in_loop && !self.in_switch {
                    self.err(b.span, "Illegal break statement");
                }
            }
            Statement::ContinueStatement(c) => {
                if let Some(label) = &c.label {
                    match self
                        .labels
                        .iter()
                        .rev()
                        .find(|(l, _)| l == label.name.as_str())
                    {
                        None => self.err(label.span, format!("Undefined label `{}`", label.name)),
                        Some((_, false)) => self.err(
                            label.span,
                            format!(
                                "Label `{}` does not refer to an iteration statement",
                                label.name
                            ),
                        ),
                        Some((_, true)) => {}
                    }
                } else if !self.in_loop {
                    self.err(c.span, "Illegal continue statement");
                }
            }
            Statement::WhileStatement(w) => {
                self.visit_expr(&w.test);
                let prev = self.in_loop;
                self.in_loop = true;
                self.visit_stmt(&w.body);
                self.in_loop = prev;
            }
            Statement::DoWhileStatement(d) => {
                let prev = self.in_loop;
                self.in_loop = true;
                self.visit_stmt(&d.body);
                self.in_loop = prev;
                self.visit_expr(&d.test);
            }
            Statement::ForStatement(f) => {
                self.push_block_scope();
                if let Some(init) = &f.init {
                    match init {
                        oxc_ast::ast::ForStatementInit::VariableDeclaration(vd) => {
                            let mut names = Vec::new();
                            for d in &vd.declarations {
                                names.clear();
                                Self::collect_pattern_names(&d.id, &mut names);
                                for (name, span) in &names {
                                    match vd.kind {
                                        VariableDeclarationKind::Var => {
                                            self.declare_var(name, *span)
                                        }
                                        _ => self.declare_lexical(name, *span),
                                    }
                                }
                                if let Some(e) = &d.init {
                                    self.visit_expr(e);
                                }
                            }
                        }
                        _ => {
                            if let Some(e) = init.as_expression() {
                                self.visit_expr(e);
                            }
                        }
                    }
                }
                if let Some(t) = &f.test {
                    self.visit_expr(t);
                }
                if let Some(u) = &f.update {
                    self.visit_expr(u);
                }
                let prev = self.in_loop;
                self.in_loop = true;
                self.visit_stmt(&f.body);
                self.in_loop = prev;
                self.pop_scope();
            }
            Statement::ForInStatement(f) => {
                self.push_block_scope();
                if let oxc_ast::ast::ForStatementLeft::VariableDeclaration(vd) = &f.left {
                    let mut names = Vec::new();
                    for d in &vd.declarations {
                        names.clear();
                        Self::collect_pattern_names(&d.id, &mut names);
                        for (name, span) in &names {
                            match vd.kind {
                                VariableDeclarationKind::Var => self.declare_var(name, *span),
                                _ => self.declare_lexical(name, *span),
                            }
                        }
                    }
                }
                self.visit_expr(&f.right);
                let prev = self.in_loop;
                self.in_loop = true;
                self.visit_stmt(&f.body);
                self.in_loop = prev;
                self.pop_scope();
            }
            Statement::ForOfStatement(f) => {
                self.push_block_scope();
                if let oxc_ast::ast::ForStatementLeft::VariableDeclaration(vd) = &f.left {
                    let mut names = Vec::new();
                    for d in &vd.declarations {
                        names.clear();
                        Self::collect_pattern_names(&d.id, &mut names);
                        for (name, span) in &names {
                            match vd.kind {
                                VariableDeclarationKind::Var => self.declare_var(name, *span),
                                _ => self.declare_lexical(name, *span),
                            }
                        }
                    }
                }
                self.visit_expr(&f.right);
                let prev = self.in_loop;
                self.in_loop = true;
                self.visit_stmt(&f.body);
                self.in_loop = prev;
                self.pop_scope();
            }
            Statement::SwitchStatement(sw) => {
                self.visit_expr(&sw.discriminant);
                self.push_block_scope();
                let prev = self.in_switch;
                self.in_switch = true;
                for case in &sw.cases {
                    if let Some(test) = &case.test {
                        self.visit_expr(test);
                    }
                    for s in &case.consequent {
                        self.visit_stmt(s);
                    }
                }
                self.in_switch = prev;
                self.pop_scope();
            }
            Statement::TryStatement(tr) => {
                self.push_block_scope();
                for s in &tr.block.body {
                    self.visit_stmt(s);
                }
                self.pop_scope();
                if let Some(h) = &tr.handler {
                    self.push_block_scope();
                    if let Some(p) = &h.param {
                        let mut names = Vec::new();
                        Self::collect_pattern_names(&p.pattern, &mut names);
                        for (name, span) in names {
                            self.declare_lexical(&name, span);
                        }
                    }
                    for s in &h.body.body {
                        self.visit_stmt(s);
                    }
                    self.pop_scope();
                }
                if let Some(f) = &tr.finalizer {
                    self.push_block_scope();
                    for s in &f.body {
                        self.visit_stmt(s);
                    }
                    self.pop_scope();
                }
            }
            Statement::VariableDeclaration(vd) => {
                let mut names = Vec::new();
                for d in &vd.declarations {
                    names.clear();
                    Self::collect_pattern_names(&d.id, &mut names);
                    for (name, span) in &names {
                        match vd.kind {
                            VariableDeclarationKind::Var => self.declare_var(name, *span),
                            _ => self.declare_lexical(name, *span),
                        }
                    }
                    if let Some(init) = &d.init {
                        self.visit_expr(init);
                    }
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id {
                    self.declare_var(id.name.as_str(), id.span);
                }
                self.check_function(f, false, false, false);
            }
            Statement::ClassDeclaration(c) => {
                if let Some(id) = &c.id {
                    self.declare_lexical(id.name.as_str(), id.span);
                }
                self.check_class(c);
            }
            Statement::ExportNamedDeclaration(e) => {
                for spec in &e.specifiers {
                    self.record_export(spec.exported.name().as_str(), spec.span);
                }
            }
            Statement::ExportDefaultDeclaration(e) => {
                let ExportDefaultDeclaration {
                    declaration, span, ..
                } = e.as_ref();
                self.record_export("default", *span);
                match declaration {
                    oxc_ast::ast::ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                        self.check_function(f, false, false, false);
                    }
                    oxc_ast::ast::ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                        self.check_class(c);
                    }
                    _ => {
                        if let Some(expr) = declaration.as_expression() {
                            self.visit_expr(expr);
                        }
                    }
                }
            }
            _ => {}
        }
        self.depth -= 1;
    }
}

pub(super) fn check_arrow_body(checker: &mut Checker, body: &ArrowFunctionBody<'_>) {
    match body {
        ArrowFunctionBody::FunctionBody(b) => {
            for s in &b.statements {
                checker.visit_stmt(s);
            }
        }
        other => {
            if let Some(e) = other.as_expression() {
                checker.visit_expr(e);
            }
        }
    }
}

pub(crate) fn check_early_errors(program: &Program<'_>, is_module: bool) -> Vec<SyntaxDiagnostic> {
    let mut checker = Checker::new(is_module || Checker::has_use_strict(&program.directives));
    for stmt in &program.body {
        checker.visit_stmt(stmt);
    }
    checker.diags
}
