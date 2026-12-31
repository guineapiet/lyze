mod const_sets;
mod deltas;
mod finish;
mod havoc;
mod slice;

use std::collections::{BTreeMap, HashSet};
use std::sync::Arc;

use rustc_hash::FxHashMap;

use lyze_hir::{BinaryOp, BindingId, Expr, ExprId, FunctionData, LogicalOp, UnaryOp};

use crate::domain::{BigIntDomain, CmpMask, NumDomain, StrDomain};
use crate::ty::{ExportedTy, TypeId, TypeStore};

use super::ir::{
    BddArena, CallbackTemporal, ErrShape, EscapeKind, ExportedFnSummary, GuardAtom, GuardId,
    GuardedThrow, HeapDelta, MAX_SYM_NODES, ParamContract, ParamMutation, SymBinOp, SymId, SymNode,
    SymUnaryOp, ThrowKind,
};

pub struct CompiledSummary {
    pub summary: ExportedFnSummary,
    pub throw_messages: Vec<(Box<str>, Box<str>)>,
    pub declared_throws: Vec<Box<str>>,
}

pub(super) enum BreakFrame {
    Switch(GuardId),
    Loop,
}

pub(super) struct SummaryCompiler<'a> {
    hir: &'a lyze_hir::HirUnit,
    store: &'a TypeStore,
    expr_types: &'a [TypeId],
    known_summaries: &'a FxHashMap<BindingId, Option<Arc<ExportedFnSummary>>>,
    fn_name: &'a str,
    nodes: Vec<SymNode>,
    node_map: FxHashMap<SymNode, SymId>,
    bdd: BddArena,
    param_bindings: FxHashMap<BindingId, u16>,
    local_syms: FxHashMap<BindingId, SymId>,
    this_field_syms: BTreeMap<Box<str>, SymId>,
    mutated_this_fields: HashSet<Box<str>>,
    this_field_deltas: HeapDelta,
    param_field_deltas: Vec<(u8, Box<str>, ExportedTy)>,
    branch_field_deltas: Vec<(GuardId, HeapDelta)>,
    returns: Vec<(GuardId, SymId, HeapDelta)>,
    can_return: GuardId,
    throws: Vec<GuardedThrow>,
    throw_messages: Vec<(Box<str>, Box<str>)>,
    contracts: Vec<ParamContract>,
    throw_frames: Vec<Vec<GuardedThrow>>,
    is_async: bool,
    has_opaque_return: bool,
    capped: bool,
    capped_sym: Option<SymId>,
    pub(super) break_frames: Vec<BreakFrame>,
    pub(super) in_typeof_branch: bool,
    pub(super) string_sets: FxHashMap<BindingId, Vec<Box<str>>>,
}

impl<'a> SummaryCompiler<'a> {
    fn new(
        hir: &'a lyze_hir::HirUnit,
        store: &'a TypeStore,
        expr_types: &'a [TypeId],
        known_summaries: &'a FxHashMap<BindingId, Option<Arc<ExportedFnSummary>>>,
        fn_name: &'a str,
        func: &FunctionData,
    ) -> Self {
        let mut param_bindings = FxHashMap::default();
        let mut local_syms = FxHashMap::default();
        let mut nodes = Vec::new();
        let mut node_map = FxHashMap::default();
        for (i, p) in func.params.iter().enumerate() {
            let node = SymNode::Param(i as u16);
            let sid = SymId(nodes.len() as u16);
            nodes.push(node.clone());
            node_map.insert(node, sid);
            if let Some(b) = p.binding {
                param_bindings.insert(b, i as u16);
                local_syms.insert(b, sid);
            }
        }
        Self {
            hir,
            store,
            expr_types,
            known_summaries,
            fn_name,
            nodes,
            node_map,
            bdd: BddArena::new(),
            param_bindings,
            local_syms,
            this_field_syms: BTreeMap::new(),
            mutated_this_fields: HashSet::new(),
            this_field_deltas: Vec::new(),
            param_field_deltas: Vec::new(),
            branch_field_deltas: Vec::new(),
            returns: Vec::new(),
            can_return: GuardId::FALSE,
            throws: Vec::new(),
            throw_messages: Vec::new(),
            contracts: vec![ParamContract::default(); func.params.len()],
            throw_frames: Vec::new(),
            is_async: func.is_async,
            has_opaque_return: false,
            capped: false,
            capped_sym: None,
            break_frames: Vec::new(),
            in_typeof_branch: false,
            string_sets: const_sets::collect_const_string_sets(hir),
        }
    }

    fn intern_node(&mut self, node: SymNode) -> SymId {
        if let Some(&id) = self.node_map.get(&node) {
            return id;
        }
        if self.nodes.len() >= MAX_SYM_NODES * 4 {
            self.capped = true;
            return self.intern_const(ExportedTy::Unknown);
        }
        let id = SymId(self.nodes.len() as u16);
        self.nodes.push(node.clone());
        self.node_map.insert(node, id);
        id
    }

    fn intern_const(&mut self, ty: ExportedTy) -> SymId {
        let is_opaque = matches!(
            ty,
            ExportedTy::Unknown | ExportedTy::Any | ExportedTy::Dynamic(_)
        );
        if is_opaque {
            if self.nodes.len() >= MAX_SYM_NODES * 4 {
                self.capped = true;
                if let Some(id) = self.capped_sym {
                    return id;
                }
                let id = SymId(self.nodes.len() as u16);
                self.nodes.push(SymNode::Const(ExportedTy::Unknown));
                self.capped_sym = Some(id);
                return id;
            }
            let id = SymId(self.nodes.len() as u16);
            self.nodes.push(SymNode::Const(ty));
            return id;
        }
        let node = SymNode::Const(ty);
        if let Some(&id) = self.node_map.get(&node) {
            return id;
        }
        if self.nodes.len() >= MAX_SYM_NODES * 4 {
            self.capped = true;
            return self.intern_const(ExportedTy::Unknown);
        }
        let id = SymId(self.nodes.len() as u16);
        self.nodes.push(node.clone());
        self.node_map.insert(node, id);
        id
    }

    fn push_throw(&mut self, guard: GuardId, err_shape: ErrShape, kind: ThrowKind) {
        if self.bdd.is_false(guard) {
            return;
        }
        let gt = GuardedThrow {
            guard,
            err_shape,
            kind,
        };
        if let Some(frame) = self.throw_frames.last_mut() {
            frame.push(gt);
        } else {
            self.throws.push(gt);
        }
    }

    fn record_throw_message(&mut self, err_name: &str, msg: &str) {
        let key: Box<str> = if self.fn_name.is_empty() {
            err_name.into()
        } else {
            format!("{}::{err_name}", self.fn_name).into()
        };
        if !self.throw_messages.iter().any(|(k, _)| k == &key) {
            self.throw_messages.push((key, msg.into()));
        }
    }

    fn compile_expr(&mut self, expr_id: ExprId, path_guard: GuardId) -> SymId {
        let hir = self.hir;
        match &hir.exprs[expr_id.0 as usize] {
            Expr::Null => self.intern_const(ExportedTy::Null),
            Expr::Undefined => self.intern_const(ExportedTy::Undefined),
            &Expr::Bool(b) => self.intern_const(ExportedTy::BoolLiteral(b)),
            &Expr::Number(bits) => self.intern_const(ExportedTy::NumberLiteral(bits)),
            Expr::Str(s) => self.intern_const(ExportedTy::StringLiteral(s.clone())),
            &Expr::BigInt(Some(v)) => {
                self.intern_const(ExportedTy::RefinedBigInt(BigIntDomain::singleton(v)))
            }
            Expr::BigInt(None) => self.intern_const(ExportedTy::BigInt),
            Expr::This => self.intern_node(SymNode::This),
            &Expr::Ident { ref_id } => {
                let r = &hir.references[ref_id.0 as usize];
                if let Some(b) = r.resolved
                    && let Some(&sym) = self.local_syms.get(&b)
                {
                    return sym;
                }
                if let Some(b) = r.resolved
                    && let Some(&idx) = self.param_bindings.get(&b)
                {
                    return self.intern_node(SymNode::Param(idx));
                }
                if let Some(&ty_id) = self.expr_types.get(expr_id.0 as usize) {
                    match self.store.get(ty_id) {
                        crate::ty::Ty::BigInt => {
                            return self.intern_const(ExportedTy::BigInt);
                        }
                        crate::ty::Ty::RefinedBigInt(dom) => {
                            return self.intern_const(ExportedTy::RefinedBigInt(dom.clone()));
                        }
                        crate::ty::Ty::NumberLiteral(bits) => {
                            return self.intern_const(ExportedTy::NumberLiteral(*bits));
                        }
                        crate::ty::Ty::StringLiteral(s) => {
                            return self.intern_const(ExportedTy::StringLiteral(s.clone()));
                        }
                        crate::ty::Ty::BoolLiteral(b) => {
                            return self.intern_const(ExportedTy::BoolLiteral(*b));
                        }
                        _ => {}
                    }
                }
                self.intern_const(ExportedTy::Unknown)
            }
            Expr::Member { object, prop, .. } => {
                if let Expr::Ident { ref_id } = &hir.exprs[object.0 as usize]
                    && &*hir.references[ref_id.0 as usize].name == "console"
                {
                    return self.intern_const(ExportedTy::Undefined);
                }
                if matches!(hir.exprs[object.0 as usize], Expr::This)
                    && let Some(&sym) = self.this_field_syms.get(prop)
                {
                    return sym;
                }
                let base = self.compile_expr(*object, path_guard);
                self.intern_node(SymNode::Prop {
                    base,
                    key: prop.clone(),
                })
            }
            &Expr::Unary { op, arg } => {
                let arg_sym = self.compile_expr(arg, path_guard);
                let sop = match op {
                    UnaryOp::Typeof => SymUnaryOp::Typeof,
                    UnaryOp::Not => SymUnaryOp::Not,
                    UnaryOp::Neg => SymUnaryOp::Neg,
                    UnaryOp::Plus => SymUnaryOp::Plus,
                    UnaryOp::BitNot => SymUnaryOp::BitNot,
                    UnaryOp::Void => return self.intern_const(ExportedTy::Undefined),
                    UnaryOp::Delete => return self.intern_const(ExportedTy::Boolean),
                };
                self.intern_node(SymNode::Unary {
                    op: sop,
                    arg: arg_sym,
                })
            }
            &Expr::Binary { op, left, right } => {
                let lhs = self.compile_expr(left, path_guard);
                let rhs = self.compile_expr(right, path_guard);
                let sop = match op {
                    BinaryOp::Add => SymBinOp::JsAdd,
                    BinaryOp::Sub => SymBinOp::Sub,
                    BinaryOp::Mul => SymBinOp::Mul,
                    BinaryOp::Div => SymBinOp::Div,
                    BinaryOp::Mod => SymBinOp::Mod,
                    BinaryOp::Pow => SymBinOp::Pow,
                    BinaryOp::BitOr => SymBinOp::BitOr,
                    BinaryOp::BitAnd => SymBinOp::BitAnd,
                    BinaryOp::BitXor => SymBinOp::BitXor,
                    BinaryOp::Shl => SymBinOp::Shl,
                    BinaryOp::Shr => SymBinOp::Shr,
                    BinaryOp::Ushr => SymBinOp::Ushr,
                    BinaryOp::StrictEq => SymBinOp::StrictEq,
                    BinaryOp::StrictNeq => SymBinOp::StrictNeq,
                    BinaryOp::Eq => SymBinOp::Eq,
                    BinaryOp::Neq => SymBinOp::Neq,
                    BinaryOp::Lt => SymBinOp::Lt,
                    BinaryOp::Lte => SymBinOp::Lte,
                    BinaryOp::Gt => SymBinOp::Gt,
                    BinaryOp::Gte => SymBinOp::Gte,
                    BinaryOp::Instanceof => SymBinOp::Instanceof,
                    _ => return self.intern_const(ExportedTy::Boolean),
                };
                self.intern_node(SymNode::Binary { op: sop, lhs, rhs })
            }
            &Expr::Logical { op, left, right } => {
                let l_sym = self.compile_expr(left, path_guard);
                let l_guard = self.compile_guard(left);
                match op {
                    LogicalOp::And => {
                        let r_g = self.bdd.and(path_guard, l_guard);
                        let r_sym = self.compile_expr(right, r_g);
                        let nl = self.bdd.not(l_guard);
                        let f_g = self.bdd.and(path_guard, nl);
                        self.intern_node(SymNode::Phi(vec![(f_g, l_sym), (r_g, r_sym)]))
                    }
                    LogicalOp::Or => {
                        let nl = self.bdd.not(l_guard);
                        let r_g = self.bdd.and(path_guard, nl);
                        let r_sym = self.compile_expr(right, r_g);
                        let t_g = self.bdd.and(path_guard, l_guard);
                        self.intern_node(SymNode::Phi(vec![(t_g, l_sym), (r_g, r_sym)]))
                    }
                    LogicalOp::NullishCoalesce => {
                        let is_null = self.bdd.atom(GuardAtom::Nullish(l_sym));
                        let non_null = self.bdd.not(is_null);
                        let t_g = self.bdd.and(path_guard, non_null);
                        let f_g = self.bdd.and(path_guard, is_null);
                        let r_sym = self.compile_expr(right, f_g);
                        self.intern_node(SymNode::Phi(vec![(t_g, l_sym), (f_g, r_sym)]))
                    }
                }
            }
            &Expr::Conditional {
                test,
                consequent,
                alternate,
            } => {
                let t_guard = self.compile_guard(test);
                let nt_guard = self.bdd.not(t_guard);
                let then_g = self.bdd.and(path_guard, t_guard);
                let else_g = self.bdd.and(path_guard, nt_guard);
                let then_s = self.compile_expr(consequent, then_g);
                let else_s = self.compile_expr(alternate, else_g);
                self.intern_node(SymNode::Phi(vec![(then_g, then_s), (else_g, else_s)]))
            }
            Expr::Call { callee, args, .. } => {
                if let Expr::Member { object, prop, .. } = &hir.exprs[callee.0 as usize] {
                    if let Expr::Ident { ref_id } = &hir.exprs[object.0 as usize] {
                        let name = hir.references[ref_id.0 as usize].name.as_ref();
                        if name == "console" {
                            return self.intern_const(ExportedTy::Undefined);
                        }
                        if name == "Math"
                            && hir.references[ref_id.0 as usize].resolved.is_none()
                            && prop.as_ref() == "random"
                        {
                            return self.intern_const(ExportedTy::RefinedNumber(
                                NumDomain::unit_open_hi(),
                            ));
                        }
                        if name == "Math"
                            && hir.references[ref_id.0 as usize].resolved.is_none()
                            && let Some(sym) = self.try_compile_math_minmax(prop, args, path_guard)
                        {
                            return sym;
                        }
                        if name == "Date"
                            && hir.references[ref_id.0 as usize].resolved.is_none()
                            && prop.as_ref() == "now"
                        {
                            return self.intern_const(ExportedTy::RefinedNumber(
                                NumDomain::closed(
                                    0.0,
                                    8_640_000_000_000_000.0,
                                    true,
                                    crate::domain::NanState::Absent,
                                ),
                            ));
                        }
                    }
                    let recv = self.compile_expr(*object, path_guard);
                    if let Some(pidx) = self.sym_param_index(recv) {
                        self.contracts[pidx].calls_methods = true;
                        if matches!(prop.as_ref(), "push" | "unshift") {
                            self.contracts[pidx].mutation = match self.contracts[pidx].mutation {
                                ParamMutation::ReadOnly => ParamMutation::LengthGrowOnly,
                                other => other,
                            };
                        } else if matches!(
                            prop.as_ref(),
                            "pop" | "shift" | "splice" | "sort" | "reverse"
                        ) {
                            self.contracts[pidx].mutation = ParamMutation::MayMutate;
                        }
                    }
                    let arg_syms: Vec<SymId> = args
                        .iter()
                        .map(|&a| self.compile_expr(a.expr_id(), path_guard))
                        .collect();
                    if matches!(
                        prop.as_ref(),
                        "startsWith" | "endsWith" | "includes" | "trim" | "test"
                    ) {
                        return self.intern_node(SymNode::CallMethod {
                            receiver: recv,
                            method: prop.clone(),
                            args: arg_syms,
                        });
                    }
                    self.has_opaque_return = true;
                    return self.intern_const(ExportedTy::Unknown);
                }

                if let Expr::Ident { ref_id } = &hir.exprs[callee.0 as usize]
                    && hir.references[ref_id.0 as usize].resolved.is_none()
                    && hir.references[ref_id.0 as usize].name.as_ref() == "BigInt"
                {
                    for &a in args {
                        let _ = self.compile_expr(a.expr_id(), path_guard);
                    }
                    return self.intern_const(ExportedTy::BigInt);
                }

                let arg_syms: Vec<SymId> = args
                    .iter()
                    .map(|&a| self.compile_expr(a.expr_id(), path_guard))
                    .collect();

                if let Expr::Ident { ref_id } = hir.exprs[callee.0 as usize]
                    && let Some(b) = hir.references[ref_id.0 as usize].resolved
                {
                    if let Some(&pidx) = self.param_bindings.get(&b) {
                        self.contracts[pidx as usize].callback =
                            match self.contracts[pidx as usize].callback {
                                CallbackTemporal::NotCalled => CallbackTemporal::SyncOnce,
                                CallbackTemporal::SyncOnce => CallbackTemporal::SyncMany,
                                other => other,
                            };
                        return self.intern_node(SymNode::CallCallee {
                            summary_ref: None,
                            callee_param: Some(pidx),
                            args: arg_syms,
                        });
                    }
                    if let Some(Some(callee_sum)) = self.known_summaries.get(&b) {
                        for gt in &callee_sum.throws {
                            let remapped_g = self.import_callee_guard(
                                &callee_sum.nodes,
                                &callee_sum.bdd,
                                gt.guard,
                                &arg_syms,
                            );
                            let combined = self.bdd.and(path_guard, remapped_g);
                            self.push_throw(combined, gt.err_shape.clone(), gt.kind);
                        }
                        return self.intern_node(SymNode::CallCallee {
                            summary_ref: Some(callee_sum.clone()),
                            callee_param: None,
                            args: arg_syms,
                        });
                    }
                }

                self.has_opaque_return = true;
                self.intern_const(ExportedTy::Unknown)
            }
            Expr::Assign { target, op, value } => {
                self.compile_assign_expr(target.clone(), *op, *value, path_guard)
            }
            _ => {
                if let Some(&ty_id) = self.expr_types.get(expr_id.0 as usize)
                    && !matches!(
                        self.store.get(ty_id),
                        crate::ty::Ty::Unknown
                            | crate::ty::Ty::Error
                            | crate::ty::Ty::TypeParam(_)
                            | crate::ty::Ty::Dynamic(_)
                            | crate::ty::Ty::Any
                            | crate::ty::Ty::Never
                    )
                {
                    return self.intern_const(crate::ty::export_ty_nominal_ref(self.store, ty_id));
                }
                self.has_opaque_return = true;
                self.intern_const(ExportedTy::Unknown)
            }
        }
    }

    fn sym_param_index(&self, sym: SymId) -> Option<usize> {
        match self.nodes.get(sym.0 as usize) {
            Some(SymNode::Param(i)) => Some(*i as usize),
            _ => None,
        }
    }

    fn compile_guard(&mut self, expr_id: ExprId) -> GuardId {
        let hir = self.hir;
        match &hir.exprs[expr_id.0 as usize] {
            Expr::Bool(true) => GuardId::TRUE,
            Expr::Bool(false) => GuardId::FALSE,
            &Expr::Unary {
                op: UnaryOp::Not,
                arg,
            } => {
                let inner = self.compile_guard(arg);
                self.bdd.not(inner)
            }
            &Expr::Logical {
                op: LogicalOp::And,
                left,
                right,
            } => {
                let l = self.compile_guard(left);
                let r = self.compile_guard(right);
                self.bdd.and(l, r)
            }
            &Expr::Logical {
                op: LogicalOp::Or,
                left,
                right,
            } => {
                let l = self.compile_guard(left);
                let r = self.compile_guard(right);
                self.bdd.or(l, r)
            }
            &Expr::Binary { op, left, right } => self.compile_binary_guard(op, left, right),
            Expr::Call { callee, args, .. } => {
                if let Expr::Member { object, prop, .. } = &hir.exprs[callee.0 as usize]
                    && let Some(&arg0) = args.first()
                {
                    let arg0 = arg0.expr_id();
                    if prop.as_ref() == "isArray"
                        && let Expr::Ident { ref_id } = &hir.exprs[object.0 as usize]
                        && &*hir.references[ref_id.0 as usize].name == "Array"
                    {
                        let s = self.compile_expr(arg0, GuardId::TRUE);
                        return self.bdd.atom(GuardAtom::InstanceOf {
                            sym: s,
                            nominal_name: "Array".into(),
                        });
                    }
                    if let Expr::Ident { ref_id } = &hir.exprs[object.0 as usize]
                        && &*hir.references[ref_id.0 as usize].name == "Number"
                        && hir.references[ref_id.0 as usize].resolved.is_none()
                    {
                        match prop.as_ref() {
                            "isInteger" | "isSafeInteger" => {
                                let s = self.compile_expr(arg0, GuardId::TRUE);
                                return self.bdd.atom(GuardAtom::InNumDomain {
                                    sym: s,
                                    domain: NumDomain::all_ints(),
                                });
                            }
                            "isFinite" => {
                                let s = self.compile_expr(arg0, GuardId::TRUE);
                                return self.bdd.atom(GuardAtom::InNumDomain {
                                    sym: s,
                                    domain: NumDomain::finite(),
                                });
                            }
                            "isNaN" => {
                                let s = self.compile_expr(arg0, GuardId::TRUE);
                                return self.bdd.atom(GuardAtom::InNumDomain {
                                    sym: s,
                                    domain: NumDomain::explicit_nan(),
                                });
                            }
                            _ => {}
                        }
                    }
                    if prop.as_ref() == "has"
                        && let Some(g) = self.try_compile_string_set_has_guard(*object, arg0)
                    {
                        return g;
                    }
                    if matches!(prop.as_ref(), "startsWith" | "endsWith" | "includes")
                        && let Expr::Str(lit) = &hir.exprs[arg0.0 as usize]
                    {
                        let recv = self.compile_expr(*object, GuardId::TRUE);
                        let dom = match prop.as_ref() {
                            "startsWith" => StrDomain::top().narrow_starts_with(lit, true),
                            "endsWith" => StrDomain::top().narrow_ends_with(lit, true),
                            "includes" => StrDomain::top().narrow_includes(lit, true),
                            _ => StrDomain::top(),
                        };
                        return self.bdd.atom(GuardAtom::InStrDomain {
                            sym: recv,
                            domain: dom,
                        });
                    }
                }
                let s = self.compile_expr(expr_id, GuardId::TRUE);
                self.bdd.atom(GuardAtom::Truthy(s))
            }
            _ => {
                let s = self.compile_expr(expr_id, GuardId::TRUE);
                self.bdd.atom(GuardAtom::Truthy(s))
            }
        }
    }

    fn compile_binary_guard(&mut self, op: BinaryOp, left: ExprId, right: ExprId) -> GuardId {
        if matches!(
            op,
            BinaryOp::StrictEq | BinaryOp::StrictNeq | BinaryOp::Eq | BinaryOp::Neq
        ) {
            let negated = matches!(op, BinaryOp::StrictNeq | BinaryOp::Neq);
            if let Some(g) = self.try_typeof_guard(left, right, negated) {
                return g;
            }
            if let Some(g) = self.try_typeof_guard(right, left, negated) {
                return g;
            }
            if matches!(op, BinaryOp::Eq | BinaryOp::Neq) {
                let r_null = matches!(
                    self.hir.exprs[right.0 as usize],
                    Expr::Null | Expr::Undefined
                );
                let l_null = matches!(
                    self.hir.exprs[left.0 as usize],
                    Expr::Null | Expr::Undefined
                );
                if r_null {
                    let s = self.compile_expr(left, GuardId::TRUE);
                    let a = self.bdd.atom(GuardAtom::Nullish(s));
                    return if negated { self.bdd.not(a) } else { a };
                }
                if l_null {
                    let s = self.compile_expr(right, GuardId::TRUE);
                    let a = self.bdd.atom(GuardAtom::Nullish(s));
                    return if negated { self.bdd.not(a) } else { a };
                }
            }
        }

        if matches!(op, BinaryOp::Instanceof)
            && let Expr::Ident { ref_id } = &self.hir.exprs[right.0 as usize]
        {
            let nom_name = self.hir.references[ref_id.0 as usize].name.clone();
            let s = self.compile_expr(left, GuardId::TRUE);
            return self.bdd.atom(GuardAtom::InstanceOf {
                sym: s,
                nominal_name: nom_name,
            });
        }

        if let Some(mask) = match op {
            BinaryOp::Lt => Some(CmpMask::lt()),
            BinaryOp::Lte => Some(CmpMask::lte()),
            BinaryOp::Gt => Some(CmpMask::gt()),
            BinaryOp::Gte => Some(CmpMask::gte()),
            BinaryOp::StrictEq => Some(CmpMask::eq()),
            BinaryOp::StrictNeq => Some(CmpMask::eq().complement()),
            _ => None,
        } {
            let lhs = self.compile_expr(left, GuardId::TRUE);
            let rhs = self.compile_expr(right, GuardId::TRUE);
            return self.bdd.atom(GuardAtom::RelCmp { mask, lhs, rhs });
        }

        let s = self.compile_expr(left, GuardId::TRUE);
        let _ = right;
        self.bdd.atom(GuardAtom::Truthy(s))
    }

    fn try_typeof_guard(&mut self, lhs: ExprId, rhs: ExprId, negated: bool) -> Option<GuardId> {
        let Expr::Unary {
            op: UnaryOp::Typeof,
            arg,
        } = self.hir.exprs[lhs.0 as usize]
        else {
            return None;
        };
        let Expr::Str(tag) = self.hir.exprs[rhs.0 as usize].clone() else {
            return None;
        };
        let sym = self.compile_expr(arg, GuardId::TRUE);
        let a = self.bdd.atom(GuardAtom::TypeOf { sym, tag });
        Some(if negated { self.bdd.not(a) } else { a })
    }
}

pub fn compile_fn_summary(
    hir: &lyze_hir::HirUnit,
    store: &TypeStore,
    expr_types: &[TypeId],
    known_summaries: &FxHashMap<BindingId, Option<Arc<ExportedFnSummary>>>,
    fn_name: &str,
    func: &FunctionData,
    jsdoc_throws: &[TypeId],
) -> CompiledSummary {
    let mut compiler = SummaryCompiler::new(hir, store, expr_types, known_summaries, fn_name, func);
    for (i, p) in func.params.iter().enumerate() {
        if let Some(def_expr) = p.default {
            let param_sym = compiler.intern_node(SymNode::Param(i as u16));
            let is_nullish = compiler.bdd.atom(GuardAtom::Nullish(param_sym));
            let not_nullish = compiler.bdd.not(is_nullish);
            let def_sym = compiler.compile_expr(def_expr, is_nullish);
            let phi = compiler.intern_node(SymNode::Phi(vec![
                (is_nullish, def_sym),
                (not_nullish, param_sym),
            ]));
            if let Some(b) = p.binding {
                compiler.local_syms.insert(b, phi);
            }
        }
    }
    if let Some(expr_body) = func.expr_body {
        let sym = compiler.compile_expr(expr_body, GuardId::TRUE);
        if let Some(pidx) = compiler.sym_param_index(sym) {
            compiler.contracts[pidx].escape = EscapeKind::ReturnAlias;
        }
        compiler.returns.push((GuardId::TRUE, sym, Vec::new()));
        compiler.can_return = GuardId::TRUE;
    } else {
        let fallthrough = compiler.compile_stmt_list(&func.body, GuardId::TRUE);
        if !compiler.bdd.is_false(fallthrough) {
            let void_sym = compiler.intern_const(ExportedTy::Void);
            if !compiler.branch_field_deltas.is_empty() {
                let branches = std::mem::take(&mut compiler.branch_field_deltas);
                for (bg, bdelta) in branches {
                    let g = compiler.bdd.and(fallthrough, bg);
                    if !compiler.bdd.is_false(g) {
                        compiler.returns.push((g, void_sym, bdelta));
                        compiler.can_return = compiler.bdd.or(compiler.can_return, g);
                    }
                }
            } else {
                let deltas = compiler.this_field_deltas.clone();
                compiler.returns.push((fallthrough, void_sym, deltas));
                compiler.can_return = compiler.bdd.or(compiler.can_return, fallthrough);
            }
        }
    }
    compiler.finish(jsdoc_throws)
}
