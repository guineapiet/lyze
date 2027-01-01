use lyze_syntax::{CanonF64, TextSpan};
use oxc_ast::ast::{
    Argument, ArrayExpressionElement, ArrowFunctionBody, AssignmentOperator, BinaryOperator,
    CallExpression, ChainElement, Expression, LogicalOperator, ObjectPropertyKind, PropertyKey,
    TemplateLiteral, UnaryOperator, UpdateOperator,
};
use oxc_span::GetSpan;

use crate::hir::{
    ArrayItem, AssignOp, AssignTarget, BinaryOp, CallArg, Expr, ExprId, FunctionData, LogicalOp,
    ObjectProp, ScopeKind, UnaryOp,
};

use super::{Lowerer, property_key_static_name, string_literal_value};

fn canonical_f64_bits(value: f64) -> u64 {
    CanonF64::from_f64(value).bits()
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

impl<'src> Lowerer<'src> {
    pub(super) fn visit_expr(&mut self, expr: &Expression<'_>) -> ExprId {
        if self.recursion_depth >= super::MAX_RECURSION_DEPTH {
            return self.alloc_expr(Expr::Other, TextSpan::from(expr.span()));
        }
        self.recursion_depth += 1;
        let id = self.visit_expr_inner(expr);
        self.recursion_depth -= 1;
        id
    }

    fn visit_expr_inner(&mut self, expr: &Expression<'_>) -> ExprId {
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
            Expression::Super(_) => Expr::Super,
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
                let exprs = seq.expressions.iter().map(|e| self.visit_expr(e)).collect();
                Expr::Sequence(exprs)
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
                let (target, member) =
                    match self.visit_simple_assignment_target(&upd.argument, true, true) {
                        AssignTarget::Binding { binding, .. } => (binding, None),
                        AssignTarget::Member { object, prop } => (None, Some((object, prop))),
                        _ => (None, None),
                    };
                Expr::Update {
                    target,
                    member,
                    is_inc: upd.operator == UpdateOperator::Increment,
                    is_prefix: upd.prefix,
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
                            let mut func = self.visit_function(&m.value, false, true);
                            func.is_getter = m.kind == oxc_ast::ast::ObjectMethodKind::Get;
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
            Expression::FunctionExpression(func) => {
                Expr::Function(self.visit_function(func, true, false))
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
                    is_generator: false,
                    is_arrow: true,
                    is_concise_method: false,
                    is_getter: false,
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
                    args: vec![CallArg::Expr(quasi_id)],
                    optional: false,
                }
            }
            Expression::AwaitExpression(await_expr) => {
                let arg = self.visit_expr(&await_expr.argument);
                Expr::Await(arg)
            }
            Expression::YieldExpression(yield_expr) => {
                let arg = yield_expr.argument.as_ref().map(|a| self.visit_expr(a));
                Expr::Yield {
                    arg,
                    delegate: yield_expr.delegate,
                }
            }
            Expression::ParenthesizedExpression(paren) => {
                let inner_id = self.visit_expr(&paren.expression);
                if !self.hir.expr_jsdoc.iter().any(|(id, _)| *id == inner_id) {
                    self.attach_expr_jsdoc(inner_id, paren.span.start);
                }
                return inner_id;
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
            Expression::ImportMeta(_) => Expr::ImportMeta,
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

    fn visit_argument(&mut self, arg: &Argument<'_>) -> CallArg {
        match arg {
            Argument::SpreadElement(s) => CallArg::Spread(self.visit_expr(&s.argument)),
            other => {
                if let Some(e) = other.as_expression() {
                    CallArg::Expr(self.visit_expr(e))
                } else {
                    CallArg::Expr(self.alloc_expr(Expr::Other, TextSpan::from(other.span())))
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

    pub(super) fn visit_property_key(&mut self, key: &PropertyKey<'_>) -> Option<ExprId> {
        key.as_expression().map(|expr| self.visit_expr(expr))
    }
}
