mod finish;
mod havoc;
mod slice;

use std::collections::{BTreeMap, HashMap};

use lyze_hir::{AssignTarget, BinaryOp, BindingId, Expr, ExprId, FunctionData, LogicalOp, UnaryOp};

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

pub(super) struct SummaryCompiler<'a> {
    hir: &'a lyze_hir::HirUnit,
    store: &'a TypeStore,
    known_summaries: &'a HashMap<BindingId, Option<Box<ExportedFnSummary>>>,
    fn_name: &'a str,
    nodes: Vec<SymNode>,
    node_map: HashMap<SymNode, SymId>,
    bdd: BddArena,
    param_bindings: HashMap<BindingId, u16>,
    local_syms: HashMap<BindingId, SymId>,
    this_field_syms: BTreeMap<Box<str>, SymId>,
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
    capped: bool,
    pub(super) in_typeof_branch: bool,
}

impl<'a> SummaryCompiler<'a> {
    fn new(
        hir: &'a lyze_hir::HirUnit,
        store: &'a TypeStore,
        known_summaries: &'a HashMap<BindingId, Option<Box<ExportedFnSummary>>>,
        fn_name: &'a str,
        func: &FunctionData,
    ) -> Self {
        let mut param_bindings = HashMap::new();
        let mut local_syms = HashMap::new();
        let mut nodes = Vec::new();
        let mut node_map = HashMap::new();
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
            known_summaries,
            fn_name,
            nodes,
            node_map,
            bdd: BddArena::new(),
            param_bindings,
            local_syms,
            this_field_syms: BTreeMap::new(),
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
            capped: false,
            in_typeof_branch: false,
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
        let node = SymNode::Const(ty);
        if let Some(&id) = self.node_map.get(&node) {
            return id;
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
        let expr = self.hir.exprs[expr_id.0 as usize].clone();
        match expr {
            Expr::Null => self.intern_const(ExportedTy::Null),
            Expr::Undefined => self.intern_const(ExportedTy::Undefined),
            Expr::Bool(b) => self.intern_const(ExportedTy::BoolLiteral(b)),
            Expr::Number(bits) => self.intern_const(ExportedTy::NumberLiteral(bits)),
            Expr::Str(s) => self.intern_const(ExportedTy::StringLiteral(s)),
            Expr::BigInt(Some(v)) => {
                self.intern_const(ExportedTy::RefinedBigInt(BigIntDomain::singleton(v)))
            }
            Expr::BigInt(None) => self.intern_const(ExportedTy::BigInt),
            Expr::This => self.intern_node(SymNode::This),
            Expr::Ident { ref_id } => {
                let r = &self.hir.references[ref_id.0 as usize];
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
                self.intern_const(ExportedTy::Unknown)
            }
            Expr::Member { object, prop, .. } => {
                if let Expr::Ident { ref_id } = &self.hir.exprs[object.0 as usize]
                    && &*self.hir.references[ref_id.0 as usize].name == "console"
                {
                    return self.intern_const(ExportedTy::Undefined);
                }
                if matches!(self.hir.exprs[object.0 as usize], Expr::This)
                    && let Some(&sym) = self.this_field_syms.get(&prop)
                {
                    return sym;
                }
                let base = self.compile_expr(object, path_guard);
                if let Some(pidx) = self.sym_param_index(base) {
                    self.contracts[pidx].calls_methods = true;
                }
                self.intern_node(SymNode::Prop { base, key: prop })
            }
            Expr::Unary { op, arg } => {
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
            Expr::Binary { op, left, right } => {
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
            Expr::Logical { op, left, right } => {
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
            Expr::Conditional {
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
                if let Expr::Member { object, prop, .. } = self.hir.exprs[callee.0 as usize].clone()
                {
                    if let Expr::Ident { ref_id } = &self.hir.exprs[object.0 as usize] {
                        let name = self.hir.references[ref_id.0 as usize].name.as_ref();
                        if name == "console" {
                            return self.intern_const(ExportedTy::Undefined);
                        }
                        if name == "Math"
                            && self.hir.references[ref_id.0 as usize].resolved.is_none()
                            && &*prop == "random"
                        {
                            return self.intern_const(ExportedTy::RefinedNumber(
                                NumDomain::unit_open_hi(),
                            ));
                        }
                    }
                    let recv = self.compile_expr(object, path_guard);
                    if let Some(pidx) = self.sym_param_index(recv) {
                        self.contracts[pidx].calls_methods = true;
                        if matches!(&*prop, "push" | "unshift") {
                            self.contracts[pidx].mutation = match self.contracts[pidx].mutation {
                                ParamMutation::ReadOnly => ParamMutation::LengthGrowOnly,
                                other => other,
                            };
                        } else if matches!(&*prop, "pop" | "shift" | "splice" | "sort" | "reverse")
                        {
                            self.contracts[pidx].mutation = ParamMutation::MayMutate;
                        }
                    }
                    let arg_syms: Vec<SymId> = args
                        .iter()
                        .map(|&a| self.compile_expr(a.expr_id(), path_guard))
                        .collect();
                    if matches!(
                        &*prop,
                        "startsWith" | "endsWith" | "includes" | "trim" | "test"
                    ) {
                        return self.intern_node(SymNode::CallMethod {
                            receiver: recv,
                            method: prop,
                            args: arg_syms,
                        });
                    }
                    return self.intern_const(ExportedTy::Unknown);
                }

                let arg_syms: Vec<SymId> = args
                    .iter()
                    .map(|&a| self.compile_expr(a.expr_id(), path_guard))
                    .collect();

                if let Expr::Ident { ref_id } = self.hir.exprs[callee.0 as usize]
                    && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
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

                self.intern_const(ExportedTy::Unknown)
            }
            Expr::Assign {
                target: AssignTarget::Member { object, prop },
                op,
                value,
            } => {
                let obj = self.compile_expr(object, path_guard);
                let rhs = self.compile_expr(value, path_guard);
                let val = if matches!(op, lyze_hir::AssignOp::AddAssign) {
                    let prev = self.intern_node(SymNode::Prop {
                        base: obj,
                        key: prop.clone(),
                    });
                    self.intern_node(SymNode::Binary {
                        op: SymBinOp::JsAdd,
                        lhs: prev,
                        rhs,
                    })
                } else {
                    rhs
                };
                if let Some(pidx) = self.sym_param_index(obj) {
                    self.contracts[pidx].mutation = match self.contracts[pidx].mutation {
                        ParamMutation::ReadOnly => ParamMutation::PropWrite,
                        other => other,
                    };
                    let delta_ty = match self.nodes.get(val.0 as usize) {
                        Some(SymNode::Const(exp_ty)) => exp_ty.clone(),
                        _ => ExportedTy::Unknown,
                    };
                    let key_idx = pidx as u8;
                    if let Some(slot) = self
                        .param_field_deltas
                        .iter_mut()
                        .find(|(i, k, _)| *i == key_idx && k == &prop)
                    {
                        slot.2 = finish::union_exported_ty(slot.2.clone(), delta_ty);
                    } else if self.param_field_deltas.len() < 16 {
                        self.param_field_deltas
                            .push((key_idx, prop.clone(), delta_ty));
                    }
                }
                if matches!(self.hir.exprs[object.0 as usize], Expr::This) {
                    self.this_field_syms.insert(prop.clone(), val);
                    let delta_opt = match self.nodes.get(val.0 as usize).cloned() {
                        Some(SymNode::Const(exp_ty))
                            if !matches!(
                                exp_ty,
                                ExportedTy::Null
                                    | ExportedTy::Undefined
                                    | ExportedTy::Unknown
                                    | ExportedTy::Never
                            ) =>
                        {
                            Some(exp_ty)
                        }
                        _ => None,
                    };
                    if let Some(exp_ty) = delta_opt {
                        if let Some(slot) =
                            self.this_field_deltas.iter_mut().find(|(k, _)| k == &prop)
                        {
                            slot.1 = exp_ty;
                        } else if self.this_field_deltas.len() < 8 {
                            self.this_field_deltas.push((prop, exp_ty));
                        }
                    }
                }
                val
            }
            Expr::Assign {
                target:
                    AssignTarget::Binding {
                        binding: Some(b), ..
                    },
                op,
                value,
            } => {
                let rhs = self.compile_expr(value, path_guard);
                let val = if matches!(op, lyze_hir::AssignOp::AddAssign) {
                    let prev = self
                        .local_syms
                        .get(&b)
                        .copied()
                        .unwrap_or_else(|| self.intern_const(ExportedTy::Unknown));
                    self.intern_node(SymNode::Binary {
                        op: SymBinOp::JsAdd,
                        lhs: prev,
                        rhs,
                    })
                } else {
                    rhs
                };
                self.local_syms.insert(b, val);
                val
            }
            _ => self.intern_const(ExportedTy::Unknown),
        }
    }

    fn sym_param_index(&self, sym: SymId) -> Option<usize> {
        match self.nodes.get(sym.0 as usize) {
            Some(SymNode::Param(i)) => Some(*i as usize),
            _ => None,
        }
    }

    fn compile_guard(&mut self, expr_id: ExprId) -> GuardId {
        let expr = self.hir.exprs[expr_id.0 as usize].clone();
        match expr {
            Expr::Bool(true) => GuardId::TRUE,
            Expr::Bool(false) => GuardId::FALSE,
            Expr::Unary {
                op: UnaryOp::Not,
                arg,
            } => {
                let inner = self.compile_guard(arg);
                self.bdd.not(inner)
            }
            Expr::Logical {
                op: LogicalOp::And,
                left,
                right,
            } => {
                let l = self.compile_guard(left);
                let r = self.compile_guard(right);
                self.bdd.and(l, r)
            }
            Expr::Logical {
                op: LogicalOp::Or,
                left,
                right,
            } => {
                let l = self.compile_guard(left);
                let r = self.compile_guard(right);
                self.bdd.or(l, r)
            }
            Expr::Binary { op, left, right } => self.compile_binary_guard(op, left, right),
            Expr::Call { callee, args, .. } => {
                if let Expr::Member { object, prop, .. } = self.hir.exprs[callee.0 as usize].clone()
                    && let Some(&arg0) = args.first()
                {
                    let arg0 = arg0.expr_id();
                    if &*prop == "isArray"
                        && let Expr::Ident { ref_id } = &self.hir.exprs[object.0 as usize]
                        && &*self.hir.references[ref_id.0 as usize].name == "Array"
                    {
                        let s = self.compile_expr(arg0, GuardId::TRUE);
                        return self.bdd.atom(GuardAtom::InstanceOf {
                            sym: s,
                            nominal_name: "Array".into(),
                        });
                    }
                    if matches!(&*prop, "startsWith" | "endsWith" | "includes")
                        && let Expr::Str(lit) = self.hir.exprs[arg0.0 as usize].clone()
                    {
                        let recv = self.compile_expr(object, GuardId::TRUE);
                        let dom = match &*prop {
                            "startsWith" => StrDomain::top().narrow_starts_with(&lit, true),
                            "endsWith" => StrDomain::top().narrow_ends_with(&lit, true),
                            "includes" => StrDomain::top().narrow_includes(&lit, true),
                            _ => unreachable!(),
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
    known_summaries: &HashMap<BindingId, Option<Box<ExportedFnSummary>>>,
    fn_name: &str,
    func: &FunctionData,
    jsdoc_throws: &[TypeId],
) -> CompiledSummary {
    let mut compiler = SummaryCompiler::new(hir, store, known_summaries, fn_name, func);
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
