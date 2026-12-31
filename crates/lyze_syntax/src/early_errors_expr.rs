use oxc_ast::ast::{
    ArrowFunctionBody, AssignmentTarget, Expression, ObjectPropertyKind, SimpleAssignmentTarget,
    UnaryOperator,
};

use super::early_errors::{Checker, check_arrow_body};

const MAX_DEPTH: usize = 256;

impl Checker {
    fn check_assignment_target(&mut self, target: &AssignmentTarget<'_>) {
        if let Some(simple) = target.as_simple_assignment_target() {
            match simple {
                SimpleAssignmentTarget::AssignmentTargetIdentifier(id) => {
                    if self.strict && matches!(id.name.as_str(), "eval" | "arguments") {
                        self.err(
                            id.span,
                            format!("Cannot assign to `{}` in strict mode", id.name),
                        );
                    }
                }
                SimpleAssignmentTarget::PrivateFieldExpression(pf) => {
                    if !self.has_private(pf.field.name.as_str()) {
                        self.err(
                            pf.field.span,
                            format!(
                                "Private field `#{}` must be declared in an enclosing class",
                                pf.field.name
                            ),
                        );
                    }
                    self.visit_expr(&pf.object);
                }
                SimpleAssignmentTarget::StaticMemberExpression(m) => self.visit_expr(&m.object),
                SimpleAssignmentTarget::ComputedMemberExpression(m) => {
                    self.visit_expr(&m.object);
                    self.visit_expr(&m.expression);
                }
                _ => {}
            }
        }
    }

    pub(super) fn visit_expr(&mut self, expr: &Expression<'_>) {
        if self.depth >= MAX_DEPTH {
            return;
        }
        self.depth += 1;
        match expr {
            Expression::CallExpression(c) => {
                if matches!(c.callee, Expression::Super(_)) && !self.in_derived_ctor {
                    self.err(
                        c.span,
                        "`super()` call is only valid inside a derived class constructor",
                    );
                }
                self.visit_expr(&c.callee);
                for arg in &c.arguments {
                    if let Some(e) = arg.as_expression() {
                        self.visit_expr(e);
                    }
                }
            }
            Expression::NewExpression(n) => {
                self.visit_expr(&n.callee);
                for arg in &n.arguments {
                    if let Some(e) = arg.as_expression() {
                        self.visit_expr(e);
                    }
                }
            }
            Expression::StaticMemberExpression(m) => {
                if matches!(m.object, Expression::Super(_)) && !self.in_method_or_ctor_or_field {
                    self.err(
                        m.span,
                        "`super` property access is only valid inside a method, constructor, or class field",
                    );
                }
                self.visit_expr(&m.object);
            }
            Expression::ComputedMemberExpression(m) => {
                if matches!(m.object, Expression::Super(_)) && !self.in_method_or_ctor_or_field {
                    self.err(
                        m.span,
                        "`super` property access is only valid inside a method, constructor, or class field",
                    );
                }
                self.visit_expr(&m.object);
                self.visit_expr(&m.expression);
            }
            Expression::PrivateFieldExpression(pf) => {
                if !self.has_private(pf.field.name.as_str()) {
                    self.err(
                        pf.field.span,
                        format!(
                            "Private field `#{}` must be declared in an enclosing class",
                            pf.field.name
                        ),
                    );
                }
                self.visit_expr(&pf.object);
            }
            Expression::PrivateInExpression(pi) => {
                if !self.has_private(pi.left.name.as_str()) {
                    self.err(
                        pi.left.span,
                        format!(
                            "Private field `#{}` must be declared in an enclosing class",
                            pi.left.name
                        ),
                    );
                }
                self.visit_expr(&pi.right);
            }
            Expression::UnaryExpression(u) => {
                if u.operator == UnaryOperator::Delete
                    && self.strict
                    && matches!(u.argument, Expression::Identifier(_))
                {
                    self.err(
                        u.span,
                        "`delete` of an unqualified identifier is not allowed in strict mode",
                    );
                }
                self.visit_expr(&u.argument);
            }
            Expression::UpdateExpression(u) => match &u.argument {
                SimpleAssignmentTarget::AssignmentTargetIdentifier(id) => {
                    if self.strict && matches!(id.name.as_str(), "eval" | "arguments") {
                        self.err(
                            id.span,
                            format!("Cannot update `{}` in strict mode", id.name),
                        );
                    }
                }
                SimpleAssignmentTarget::PrivateFieldExpression(pf) => {
                    if !self.has_private(pf.field.name.as_str()) {
                        self.err(
                            pf.field.span,
                            format!(
                                "Private field `#{}` must be declared in an enclosing class",
                                pf.field.name
                            ),
                        );
                    }
                    self.visit_expr(&pf.object);
                }
                _ => {}
            },
            Expression::AssignmentExpression(a) => {
                self.check_assignment_target(&a.left);
                self.visit_expr(&a.right);
            }
            Expression::BinaryExpression(b) => {
                self.visit_expr(&b.left);
                self.visit_expr(&b.right);
            }
            Expression::LogicalExpression(l) => {
                self.visit_expr(&l.left);
                self.visit_expr(&l.right);
            }
            Expression::ConditionalExpression(c) => {
                self.visit_expr(&c.test);
                self.visit_expr(&c.consequent);
                self.visit_expr(&c.alternate);
            }
            Expression::SequenceExpression(s) => {
                for e in &s.expressions {
                    self.visit_expr(e);
                }
            }
            Expression::ParenthesizedExpression(p) => self.visit_expr(&p.expression),
            Expression::AwaitExpression(a) => self.visit_expr(&a.argument),
            Expression::YieldExpression(y) => {
                if let Some(arg) = &y.argument {
                    self.visit_expr(arg);
                }
            }
            Expression::ArrayExpression(a) => {
                for elem in &a.elements {
                    if let Some(e) = elem.as_expression() {
                        self.visit_expr(e);
                    }
                }
            }
            Expression::ObjectExpression(o) => {
                for prop in &o.properties {
                    match prop {
                        ObjectPropertyKind::ObjectProperty(p) => {
                            self.visit_expr(&p.value);
                        }
                        ObjectPropertyKind::MethodProperty(m) => {
                            self.check_function(&m.value, true, false, false);
                        }
                        ObjectPropertyKind::SpreadProperty(sp) => {
                            self.visit_expr(&sp.argument);
                        }
                    }
                }
            }
            Expression::FunctionExpression(f) => self.check_function(f, false, false, false),
            Expression::ArrowFunctionExpression(a) => {
                let prev_strict = self.strict;
                let prev_loop = self.in_loop;
                let prev_switch = self.in_switch;
                let prev_labels = std::mem::take(&mut self.labels);
                let body_strict = match &a.body {
                    ArrowFunctionBody::FunctionBody(b) => Self::has_use_strict(&b.directives),
                    _ => false,
                };
                self.strict = prev_strict || body_strict;
                self.in_loop = false;
                self.in_switch = false;
                self.push_fn_scope();
                self.check_params(&a.params, true);
                check_arrow_body(self, &a.body);
                self.pop_scope();
                self.strict = prev_strict;
                self.in_loop = prev_loop;
                self.in_switch = prev_switch;
                self.labels = prev_labels;
            }
            Expression::ClassExpression(c) => self.check_class(c),
            Expression::TemplateLiteral(t) => {
                for e in &t.expressions {
                    self.visit_expr(e);
                }
            }
            Expression::TaggedTemplateExpression(t) => {
                self.visit_expr(&t.tag);
                for e in &t.quasi.expressions {
                    self.visit_expr(e);
                }
            }
            Expression::ChainExpression(c) => match &c.expression {
                oxc_ast::ast::ChainElement::CallExpression(call) => {
                    self.visit_expr(&call.callee);
                    for arg in &call.arguments {
                        if let Some(e) = arg.as_expression() {
                            self.visit_expr(e);
                        }
                    }
                }
                oxc_ast::ast::ChainElement::StaticMemberExpression(m) => self.visit_expr(&m.object),
                oxc_ast::ast::ChainElement::ComputedMemberExpression(m) => {
                    self.visit_expr(&m.object);
                    self.visit_expr(&m.expression);
                }
                oxc_ast::ast::ChainElement::PrivateFieldExpression(pf) => {
                    if !self.has_private(pf.field.name.as_str()) {
                        self.err(
                            pf.field.span,
                            format!(
                                "Private field `#{}` must be declared in an enclosing class",
                                pf.field.name
                            ),
                        );
                    }
                    self.visit_expr(&pf.object);
                }
                _ => {}
            },
            _ => {}
        }
        self.depth -= 1;
    }
}
