use lyze_syntax::TextSpan;
use oxc_ast::ast::{
    ArrayAssignmentTargetElement, AssignmentTarget, AssignmentTargetMaybeDefault,
    AssignmentTargetProperty, BindingPattern, MemberExpression, SimpleAssignmentTarget,
};

use crate::hir::{AssignTarget, BindingId, BindingKind, ExprId, Pattern, ScopeId};

use super::{Lowerer, property_key_static_name};

impl<'src> Lowerer<'src> {
    pub(super) fn predeclare_pattern(
        &mut self,
        pattern: &BindingPattern<'_>,
        target_scope: ScopeId,
        kind: BindingKind,
    ) {
        if self.recursion_depth >= super::MAX_RECURSION_DEPTH {
            return;
        }
        self.recursion_depth += 1;
        self.predeclare_pattern_inner(pattern, target_scope, kind);
        self.recursion_depth -= 1;
    }

    fn predeclare_pattern_inner(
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

    pub(super) fn finish_pattern_init(&mut self, pattern: &BindingPattern<'_>, mark_written: bool) {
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

    pub(super) fn lower_pattern_with_defaults(
        &mut self,
        pattern: &BindingPattern<'_>,
        mark_written: bool,
    ) -> Pattern {
        if self.recursion_depth >= super::MAX_RECURSION_DEPTH {
            return Pattern::Other;
        }
        self.recursion_depth += 1;
        let out = self.lower_pattern_with_defaults_inner(pattern, mark_written);
        self.recursion_depth -= 1;
        out
    }

    fn lower_pattern_with_defaults_inner(
        &mut self,
        pattern: &BindingPattern<'_>,
        mark_written: bool,
    ) -> Pattern {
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
                    let (inner_pat, default_expr) =
                        self.lower_pattern_and_default(&prop.value, mark_written);
                    self.finish_pattern_init(&prop.value, mark_written);
                    entries.push((key_name, inner_pat, default_expr));
                }
                let rest = obj.rest.as_ref().map(|r| {
                    let p = self.lower_pattern_with_defaults(&r.argument, mark_written);
                    self.finish_pattern_init(&r.argument, mark_written);
                    Box::new(p)
                });
                Pattern::Object {
                    props: entries,
                    rest,
                }
            }
            BindingPattern::ArrayPattern(arr) => {
                let mut entries = Vec::with_capacity(arr.elements.len());
                for elem in &arr.elements {
                    if let Some(p) = elem.as_binding_pattern() {
                        let (inner_pat, default_expr) =
                            self.lower_pattern_and_default(p, mark_written);
                        self.finish_pattern_init(p, mark_written);
                        entries.push((Some(inner_pat), default_expr));
                    } else {
                        entries.push((None, None));
                    }
                }
                let rest = arr.rest.as_ref().map(|r| {
                    let p = self.lower_pattern_with_defaults(&r.argument, mark_written);
                    self.finish_pattern_init(&r.argument, mark_written);
                    Box::new(p)
                });
                Pattern::Array {
                    elements: entries,
                    rest,
                }
            }
            BindingPattern::AssignmentPattern(assign) => {
                let pat = self.lower_pattern_with_defaults(&assign.left, mark_written);
                self.visit_expr(&assign.right);
                self.finish_pattern_init(&assign.left, mark_written);
                pat
            }
        }
    }

    fn lower_pattern_and_default(
        &mut self,
        pattern: &BindingPattern<'_>,
        mark_written: bool,
    ) -> (Pattern, Option<ExprId>) {
        if let BindingPattern::AssignmentPattern(assign) = pattern {
            let pat = self.lower_pattern_with_defaults(&assign.left, mark_written);
            let default_expr = self.visit_expr(&assign.right);
            (pat, Some(default_expr))
        } else {
            (
                self.lower_pattern_with_defaults(pattern, mark_written),
                None,
            )
        }
    }

    pub(super) fn declare_pattern_immediate(
        &mut self,
        pattern: &BindingPattern<'_>,
        target_scope: ScopeId,
        kind: BindingKind,
        out: &mut Vec<BindingId>,
    ) -> (Option<BindingId>, Option<ExprId>, Pattern) {
        match pattern {
            BindingPattern::BindingIdentifier(ident) => {
                let id = self.declare_binding(target_scope, ident, kind, 0);
                out.push(id);
                (Some(id), None, Pattern::Ident(id))
            }
            BindingPattern::ObjectPattern(obj) => {
                let mut entries = Vec::with_capacity(obj.properties.len());
                for prop in &obj.properties {
                    self.visit_property_key(&prop.key);
                    let key_name = property_key_static_name(&prop.key).unwrap_or_default();
                    let (_, def_expr, sub_pat) =
                        self.declare_pattern_immediate(&prop.value, target_scope, kind, out);
                    entries.push((key_name, sub_pat, def_expr));
                }
                let rest = obj.rest.as_ref().map(|r| {
                    let (_, _, sub_pat) =
                        self.declare_pattern_immediate(&r.argument, target_scope, kind, out);
                    Box::new(sub_pat)
                });
                (
                    None,
                    None,
                    Pattern::Object {
                        props: entries,
                        rest,
                    },
                )
            }
            BindingPattern::ArrayPattern(arr) => {
                let mut entries = Vec::with_capacity(arr.elements.len());
                for elem in &arr.elements {
                    if let Some(p) = elem.as_binding_pattern() {
                        let (_, def_expr, sub_pat) =
                            self.declare_pattern_immediate(p, target_scope, kind, out);
                        entries.push((Some(sub_pat), def_expr));
                    } else {
                        entries.push((None, None));
                    }
                }
                let rest = arr.rest.as_ref().map(|r| {
                    let (_, _, sub_pat) =
                        self.declare_pattern_immediate(&r.argument, target_scope, kind, out);
                    Box::new(sub_pat)
                });
                (
                    None,
                    None,
                    Pattern::Array {
                        elements: entries,
                        rest,
                    },
                )
            }
            BindingPattern::AssignmentPattern(assign) => {
                let (binding, _, sub_pat) =
                    self.declare_pattern_immediate(&assign.left, target_scope, kind, out);
                let default = self.visit_expr(&assign.right);
                (binding, Some(default), sub_pat)
            }
        }
    }

    pub(super) fn visit_assignment_target(
        &mut self,
        target: &AssignmentTarget<'_>,
        is_read: bool,
        is_written: bool,
    ) -> AssignTarget {
        if let Some(simple) = target.as_simple_assignment_target() {
            return self.visit_simple_assignment_target(simple, is_read, is_written);
        }
        let mut bindings = Vec::new();
        match target {
            AssignmentTarget::ArrayAssignmentTarget(arr) => {
                for elem in &arr.elements {
                    match elem {
                        ArrayAssignmentTargetElement::Elision(_) => {}
                        other => {
                            if let Some(target) = other.as_assignment_target_maybe_default() {
                                self.collect_assignment_target_maybe_default(
                                    target,
                                    is_read,
                                    is_written,
                                    &mut bindings,
                                );
                            }
                        }
                    }
                }
                if let Some(rest) = &arr.rest {
                    self.collect_assignment_target_bindings(
                        &rest.target,
                        is_read,
                        is_written,
                        &mut bindings,
                    );
                }
            }
            AssignmentTarget::ObjectAssignmentTarget(obj) => {
                for prop in &obj.properties {
                    match prop {
                        AssignmentTargetProperty::AssignmentTargetPropertyIdentifier(p) => {
                            let (_, b) = self.record_ref(
                                p.binding.name.as_str(),
                                TextSpan::from(p.binding.span),
                                is_read,
                                is_written,
                                false,
                            );
                            if let Some(b) = b {
                                bindings.push(b);
                            }
                            if let Some(init) = &p.init {
                                self.visit_expr(init);
                            }
                        }
                        AssignmentTargetProperty::AssignmentTargetPropertyProperty(p) => {
                            self.visit_property_key(&p.name);
                            self.collect_assignment_target_maybe_default(
                                &p.binding,
                                is_read,
                                is_written,
                                &mut bindings,
                            );
                        }
                    }
                }
                if let Some(rest) = &obj.rest {
                    self.collect_assignment_target_bindings(
                        &rest.target,
                        is_read,
                        is_written,
                        &mut bindings,
                    );
                }
            }
            _ => {}
        }
        if bindings.is_empty() {
            AssignTarget::Other
        } else {
            AssignTarget::Pattern { bindings }
        }
    }

    fn collect_assignment_target_bindings(
        &mut self,
        target: &AssignmentTarget<'_>,
        is_read: bool,
        is_written: bool,
        out: &mut Vec<BindingId>,
    ) {
        match self.visit_assignment_target(target, is_read, is_written) {
            AssignTarget::Binding {
                binding: Some(b), ..
            } => out.push(b),
            AssignTarget::Pattern { bindings } => out.extend(bindings),
            _ => {}
        }
    }

    fn collect_assignment_target_maybe_default(
        &mut self,
        elem: &AssignmentTargetMaybeDefault<'_>,
        is_read: bool,
        is_written: bool,
        out: &mut Vec<BindingId>,
    ) {
        match elem {
            AssignmentTargetMaybeDefault::AssignmentTargetWithDefault(d) => {
                self.collect_assignment_target_bindings(&d.binding, is_read, is_written, out);
                self.visit_expr(&d.init);
            }
            other => {
                if let Some(target) = other.as_assignment_target() {
                    self.collect_assignment_target_bindings(target, is_read, is_written, out);
                }
            }
        }
    }

    pub(super) fn visit_simple_assignment_target(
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
}
