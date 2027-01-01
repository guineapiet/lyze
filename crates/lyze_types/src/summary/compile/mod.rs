pub(super) mod callee;
mod const_sets;
mod deltas;
mod finish;
mod havoc;
mod slice;

use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;

use rustc_hash::{FxHashMap, FxHashSet};

use lyze_hir::{BinaryOp, BindingId, Expr, ExprId, FunctionData, LogicalOp, UnaryOp};

use crate::domain::{BigIntDomain, CmpMask, NumDomain, StrDomain};
use crate::ty::{ExportedTy, TypeId, TypeStore};

use super::ir::{
    BddArena, ErrShape, EscapeKind, ExportedFnSummary, GuardAtom, GuardId, GuardedThrow, HeapDelta,
    MAX_SYM_NODES, ParamContract, SymBinOp, SymId, SymNode, SymUnaryOp, ThrowKind,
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
    external_summaries: &'a FxHashSet<BindingId>,
    existing_throw_messages: &'a HashMap<Box<str>, Box<str>>,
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
    effects: Vec<(GuardId, SymId)>,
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
    pub(super) in_try_depth: u32,
    pub(super) string_sets: FxHashMap<BindingId, Vec<Box<str>>>,
    outer_prov_tps: &'a FxHashMap<BindingId, u8>,
}

impl<'a> SummaryCompiler<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn new(
        hir: &'a lyze_hir::HirUnit,
        store: &'a TypeStore,
        expr_types: &'a [TypeId],
        known_summaries: &'a FxHashMap<BindingId, Option<Arc<ExportedFnSummary>>>,
        external_summaries: &'a FxHashSet<BindingId>,
        existing_throw_messages: &'a HashMap<Box<str>, Box<str>>,
        fn_name: &'a str,
        func: &FunctionData,
        outer_prov_tps: &'a FxHashMap<BindingId, u8>,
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
                if p.is_rest {
                    let arr_node = SymNode::Const(ExportedTy::Array(Box::new(
                        ExportedTy::Dynamic(crate::ty::DynamicReason::UnannotatedParam),
                    )));
                    let arr_sid = SymId(nodes.len() as u16);
                    nodes.push(arr_node.clone());
                    node_map.insert(arr_node, arr_sid);
                    local_syms.insert(b, arr_sid);
                } else {
                    param_bindings.insert(b, i as u16);
                    local_syms.insert(b, sid);
                }
            } else if let Some(ref pat) = p.pattern {
                Self::bind_param_pattern_syms(
                    &mut nodes,
                    &mut node_map,
                    &mut local_syms,
                    pat,
                    sid,
                    0,
                );
            }
        }
        Self {
            hir,
            store,
            expr_types,
            known_summaries,
            external_summaries,
            existing_throw_messages,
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
            effects: Vec::new(),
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
            in_try_depth: 0,
            string_sets: const_sets::collect_const_string_sets(hir),
            outer_prov_tps,
        }
    }

    fn nullish_guard(&mut self, sym: SymId) -> GuardId {
        let null_sym = self.intern_const(ExportedTy::Null);
        let undef_sym = self.intern_const(ExportedTy::Undefined);
        let eq_null = self.bdd.atom(GuardAtom::RelCmp {
            mask: CmpMask::eq(),
            lhs: sym,
            rhs: null_sym,
        });
        let eq_undef = self.bdd.atom(GuardAtom::RelCmp {
            mask: CmpMask::eq(),
            lhs: sym,
            rhs: undef_sym,
        });
        self.bdd.or(eq_null, eq_undef)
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

    fn compile_expr(&mut self, expr_id: ExprId, path_guard: GuardId) -> (SymId, GuardId) {
        let hir = self.hir;
        if hir
            .expr_jsdoc
            .iter()
            .any(|(eid, j)| *eid == expr_id && j.type_ann.is_some())
        {
            return (self.intern_const(ExportedTy::Unknown), path_guard);
        }
        match &hir.exprs[expr_id.0 as usize] {
            Expr::Null => (self.intern_const(ExportedTy::Null), path_guard),
            Expr::Undefined => (self.intern_const(ExportedTy::Undefined), path_guard),
            &Expr::Bool(b) => (self.intern_const(ExportedTy::BoolLiteral(b)), path_guard),
            &Expr::Number(bits) => (
                self.intern_const(ExportedTy::NumberLiteral(bits)),
                path_guard,
            ),
            Expr::Str(s) => (
                self.intern_const(ExportedTy::StringLiteral(s.clone())),
                path_guard,
            ),
            &Expr::BigInt(Some(v)) => (
                self.intern_const(ExportedTy::RefinedBigInt(BigIntDomain::singleton(v))),
                path_guard,
            ),
            Expr::BigInt(None) => (self.intern_const(ExportedTy::BigInt), path_guard),
            Expr::This => (self.intern_node(SymNode::This), path_guard),
            &Expr::Ident { ref_id } => {
                let r = &hir.references[ref_id.0 as usize];
                if let Some(b) = r.resolved
                    && let Some(&sym) = self.local_syms.get(&b)
                {
                    return (sym, path_guard);
                }
                if let Some(b) = r.resolved
                    && let Some(&idx) = self.param_bindings.get(&b)
                {
                    return (self.intern_node(SymNode::Param(idx)), path_guard);
                }
                if let Some(b) = r.resolved
                    && let Some(&tp_idx) = self.outer_prov_tps.get(&b)
                {
                    return (self.intern_const(ExportedTy::TypeParam(tp_idx)), path_guard);
                }
                if let Some(&ty_id) = self.expr_types.get(expr_id.0 as usize) {
                    match self.store.get(ty_id) {
                        crate::ty::Ty::BigInt => {
                            return (self.intern_const(ExportedTy::BigInt), path_guard);
                        }
                        crate::ty::Ty::RefinedBigInt(dom) => {
                            return (
                                self.intern_const(ExportedTy::RefinedBigInt(dom.clone())),
                                path_guard,
                            );
                        }
                        crate::ty::Ty::NumberLiteral(bits) => {
                            return (
                                self.intern_const(ExportedTy::NumberLiteral(*bits)),
                                path_guard,
                            );
                        }
                        crate::ty::Ty::StringLiteral(s) => {
                            return (
                                self.intern_const(ExportedTy::StringLiteral(s.clone())),
                                path_guard,
                            );
                        }
                        crate::ty::Ty::BoolLiteral(b) => {
                            return (self.intern_const(ExportedTy::BoolLiteral(*b)), path_guard);
                        }
                        _ => {}
                    }
                }
                (self.intern_const(ExportedTy::Unknown), path_guard)
            }
            Expr::Member {
                object,
                prop,
                optional,
            } => {
                if let Expr::Ident { ref_id } = &hir.exprs[object.0 as usize]
                    && &*hir.references[ref_id.0 as usize].name == "console"
                {
                    return (self.intern_const(ExportedTy::Undefined), path_guard);
                }
                if !*optional
                    && matches!(hir.exprs[object.0 as usize], Expr::This)
                    && let Some(&sym) = self.this_field_syms.get(prop)
                {
                    return (sym, path_guard);
                }
                let (base, g1) = self.compile_expr(*object, path_guard);
                let prop_sym = self.intern_node(SymNode::Prop {
                    base,
                    key: prop.clone(),
                });
                if *optional {
                    let is_null = self.nullish_guard(base);
                    let non_null = self.bdd.not(is_null);
                    let g_null = self.bdd.and(g1, is_null);
                    let g_ok = self.bdd.and(g1, non_null);
                    let undef = self.intern_const(ExportedTy::Undefined);
                    (
                        self.intern_node(SymNode::Phi(vec![(g_null, undef), (g_ok, prop_sym)])),
                        g1,
                    )
                } else {
                    (prop_sym, g1)
                }
            }
            &Expr::Unary { op, arg } => {
                let (arg_sym, g1) = self.compile_expr(arg, path_guard);
                let sop = match op {
                    UnaryOp::Typeof => SymUnaryOp::Typeof,
                    UnaryOp::Not => SymUnaryOp::Not,
                    UnaryOp::Neg => SymUnaryOp::Neg,
                    UnaryOp::Plus => SymUnaryOp::Plus,
                    UnaryOp::BitNot => SymUnaryOp::BitNot,
                    UnaryOp::Void => return (self.intern_const(ExportedTy::Undefined), g1),
                    UnaryOp::Delete => return (self.intern_const(ExportedTy::Boolean), g1),
                };
                (
                    self.intern_node(SymNode::Unary {
                        op: sop,
                        arg: arg_sym,
                    }),
                    g1,
                )
            }
            &Expr::Binary { op, left, right } => {
                let (lhs, g1) = self.compile_expr(left, path_guard);
                let (rhs, g2) = self.compile_expr(right, g1);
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
                    _ => return (self.intern_const(ExportedTy::Boolean), g2),
                };
                (self.intern_node(SymNode::Binary { op: sop, lhs, rhs }), g2)
            }
            &Expr::Logical { op, left, right } => {
                let (l_sym, l_out) = self.compile_expr(left, path_guard);
                let l_guard = self.compile_guard(left);
                match op {
                    LogicalOp::And => {
                        let nl = self.bdd.not(l_guard);
                        let r_in = self.bdd.and(l_out, l_guard);
                        let (r_sym, r_out) = self.compile_expr(right, r_in);
                        let f_out = self.bdd.and(l_out, nl);
                        let post = self.bdd.or(f_out, r_out);
                        (
                            self.intern_node(SymNode::Phi(vec![(f_out, l_sym), (r_out, r_sym)])),
                            post,
                        )
                    }
                    LogicalOp::Or => {
                        let nl = self.bdd.not(l_guard);
                        let t_out = self.bdd.and(l_out, l_guard);
                        let r_in = self.bdd.and(l_out, nl);
                        let (r_sym, r_out) = self.compile_expr(right, r_in);
                        let post = self.bdd.or(t_out, r_out);
                        (
                            self.intern_node(SymNode::Phi(vec![(t_out, l_sym), (r_out, r_sym)])),
                            post,
                        )
                    }
                    LogicalOp::NullishCoalesce => {
                        let is_null = self.bdd.atom(GuardAtom::Nullish(l_sym));
                        let non_null = self.bdd.not(is_null);
                        let t_out = self.bdd.and(l_out, non_null);
                        let f_in = self.bdd.and(l_out, is_null);
                        let (r_sym, r_out) = self.compile_expr(right, f_in);
                        let post = self.bdd.or(t_out, r_out);
                        (
                            self.intern_node(SymNode::Phi(vec![(t_out, l_sym), (r_out, r_sym)])),
                            post,
                        )
                    }
                }
            }
            &Expr::Conditional {
                test,
                consequent,
                alternate,
            } => {
                let (_, test_out) = self.compile_expr(test, path_guard);
                let t_guard = self.compile_guard(test);
                let nt_guard = self.bdd.not(t_guard);
                let then_in = self.bdd.and(test_out, t_guard);
                let else_in = self.bdd.and(test_out, nt_guard);
                let (then_s, then_out) = self.compile_expr(consequent, then_in);
                let (else_s, else_out) = self.compile_expr(alternate, else_in);
                let post = self.bdd.or(then_out, else_out);
                (
                    self.intern_node(SymNode::Phi(vec![(then_out, then_s), (else_out, else_s)])),
                    post,
                )
            }
            Expr::Call {
                callee,
                args,
                optional,
            } => {
                let opt_base = if *optional {
                    Some(*callee)
                } else if let Expr::Member {
                    object,
                    optional: true,
                    ..
                } = &hir.exprs[callee.0 as usize]
                {
                    Some(*object)
                } else {
                    None
                };
                if let Some(opt_expr) = opt_base {
                    let (opt_sym, g1) = self.compile_expr(opt_expr, path_guard);
                    let is_null = self.nullish_guard(opt_sym);
                    let non_null = self.bdd.not(is_null);
                    let g_null = self.bdd.and(g1, is_null);
                    let g_ok = self.bdd.and(g1, non_null);
                    let (call_sym, _) = self.compile_call_expr(*callee, args, g_ok);
                    let undef = self.intern_const(ExportedTy::Undefined);
                    (
                        self.intern_node(SymNode::Phi(vec![(g_null, undef), (g_ok, call_sym)])),
                        g1,
                    )
                } else {
                    self.compile_call_expr(*callee, args, path_guard)
                }
            }
            Expr::Await(inner) => {
                let (arg_sym, next_g) = self.compile_expr(*inner, path_guard);
                (
                    self.intern_node(SymNode::Unary {
                        op: SymUnaryOp::Await,
                        arg: arg_sym,
                    }),
                    next_g,
                )
            }
            Expr::Array(items) => self.compile_tuple_expr(items, path_guard),
            Expr::Object(props) => self.compile_object_expr(props, path_guard),
            Expr::Function(_) => self.compile_function_expr(expr_id, path_guard),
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
                    return (
                        self.intern_const(crate::ty::export_ty_nominal_ref(self.store, ty_id)),
                        path_guard,
                    );
                }
                self.has_opaque_return = true;
                (self.intern_const(ExportedTy::Unknown), path_guard)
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
                        let (s, _) = self.compile_expr(arg0, GuardId::FALSE);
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
                                let (s, _) = self.compile_expr(arg0, GuardId::FALSE);
                                return self.bdd.atom(GuardAtom::InNumDomain {
                                    sym: s,
                                    domain: NumDomain::all_ints(),
                                });
                            }
                            "isFinite" => {
                                let (s, _) = self.compile_expr(arg0, GuardId::FALSE);
                                return self.bdd.atom(GuardAtom::InNumDomain {
                                    sym: s,
                                    domain: NumDomain::finite(),
                                });
                            }
                            "isNaN" => {
                                let (s, _) = self.compile_expr(arg0, GuardId::FALSE);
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
                        let (recv, _) = self.compile_expr(*object, GuardId::FALSE);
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
                let (s, _) = self.compile_expr(expr_id, GuardId::FALSE);
                self.bdd.atom(GuardAtom::Truthy(s))
            }
            _ => {
                let (s, _) = self.compile_expr(expr_id, GuardId::FALSE);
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
                    let (s, _) = self.compile_expr(left, GuardId::FALSE);
                    let a = self.bdd.atom(GuardAtom::Nullish(s));
                    return if negated { self.bdd.not(a) } else { a };
                }
                if l_null {
                    let (s, _) = self.compile_expr(right, GuardId::FALSE);
                    let a = self.bdd.atom(GuardAtom::Nullish(s));
                    return if negated { self.bdd.not(a) } else { a };
                }
            }
        }

        if matches!(op, BinaryOp::Instanceof)
            && let Expr::Ident { ref_id } = &self.hir.exprs[right.0 as usize]
        {
            let nom_name = self.hir.references[ref_id.0 as usize].name.clone();
            let (s, _) = self.compile_expr(left, GuardId::FALSE);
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
            let (lhs, _) = self.compile_expr(left, GuardId::FALSE);
            let (rhs, _) = self.compile_expr(right, GuardId::FALSE);
            return self.bdd.atom(GuardAtom::RelCmp { mask, lhs, rhs });
        }

        let (s, _) = self.compile_expr(left, GuardId::FALSE);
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
        let (sym, _) = self.compile_expr(arg, GuardId::FALSE);
        let a = self.bdd.atom(GuardAtom::TypeOf { sym, tag });
        Some(if negated { self.bdd.not(a) } else { a })
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn compile_fn_summary_with_outer_tps(
    hir: &lyze_hir::HirUnit,
    store: &TypeStore,
    expr_types: &[TypeId],
    known_summaries: &FxHashMap<BindingId, Option<Arc<ExportedFnSummary>>>,
    external_summaries: &FxHashSet<BindingId>,
    existing_throw_messages: &HashMap<Box<str>, Box<str>>,
    fn_name: &str,
    func: &FunctionData,
    jsdoc_throws: &[TypeId],
    outer_prov_tps: &FxHashMap<BindingId, u8>,
) -> CompiledSummary {
    let mut compiler = SummaryCompiler::new(
        hir,
        store,
        expr_types,
        known_summaries,
        external_summaries,
        existing_throw_messages,
        fn_name,
        func,
        outer_prov_tps,
    );
    for (i, p) in func.params.iter().enumerate() {
        if let Some(def_expr) = p.default {
            let param_sym = compiler.intern_node(SymNode::Param(i as u16));
            let is_nullish = compiler.bdd.atom(GuardAtom::Nullish(param_sym));
            let not_nullish = compiler.bdd.not(is_nullish);
            let (def_sym, _) = compiler.compile_expr(def_expr, is_nullish);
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
        let (sym, ret_g) = compiler.compile_expr(expr_body, GuardId::TRUE);
        if !compiler.bdd.is_false(ret_g) {
            if let Some(pidx) = compiler.sym_param_index(sym) {
                compiler.contracts[pidx].escape = EscapeKind::ReturnAlias;
            }
            compiler.returns.push((ret_g, sym, Vec::new()));
            compiler.can_return = ret_g;
        }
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
