use lyze_syntax::TextSpan;
use oxc_ast::ast::{
    JSXAttributeItem, JSXAttributeValue, JSXChild, JSXElement, JSXElementName, JSXExpression,
    JSXMemberExpressionObject,
};

use super::Lowerer;

impl<'src> Lowerer<'src> {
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

    pub(super) fn visit_jsx_element(&mut self, el: &JSXElement<'_>) {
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

    pub(super) fn visit_jsx_child(&mut self, child: &JSXChild<'_>) {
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
