use lyze_hir::{BindingId, ExprId, StmtId};

use crate::heap::HeapFact;
use crate::summary::ExportedFnSummary;
use crate::ty::{Ty, TypeId, TypeStore};

use super::flow::AccessRoot;
use super::{FlowEnv, InferCtx};

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum EscapeHatchKind {
    EvalCall,
    NewFunction,
    WithStmt,
    SloppyNonStrict,
    PrototypeMutation,
    ProxyCreation,
    GradualDowncast,
    ImpureObjectCoercion,
    UncheckedIndexAccess,
    LatentNanUndischarged,
    ImpurePathNarrowing,
    UnestablishedClassField,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EscapeHatchRecord {
    pub kind: EscapeHatchKind,
    pub expr: Option<ExprId>,
    pub stmt: Option<StmtId>,
    pub detail: Box<str>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoopCertificate {
    pub stmt: StmtId,
    pub entry_bindings: Vec<(BindingId, TypeId)>,
    pub header_bindings: Vec<(BindingId, TypeId)>,
    pub backedge_reachable: bool,
    pub backedge_bindings: Vec<(BindingId, TypeId)>,
    pub header_paths: Vec<(Box<str>, TypeId)>,
    pub backedge_paths: Vec<(Box<str>, TypeId)>,
    pub header_array_nonempty: Vec<BindingId>,
    pub backedge_array_nonempty: Vec<BindingId>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CaptureCertificate {
    pub closure_expr: ExprId,
    pub binding: BindingId,
    pub captured_ty: TypeId,
    pub creation_ty: TypeId,
    pub all_writes_union_ty: TypeId,
    pub dominated_post_init: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TryCatchCertificate {
    pub stmt: StmtId,
    pub pre_try_bindings: Vec<(BindingId, TypeId)>,
    pub may_throw_join_bindings: Vec<(BindingId, TypeId)>,
    pub catch_entry_bindings: Vec<(BindingId, TypeId)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SummaryCertificate {
    pub fn_name: Box<str>,
    pub declared_or_inferred_ret: TypeId,
    pub summary_ret_union: TypeId,
    pub can_return_is_false: bool,
    pub has_normal_return_stmt: bool,
    pub guarded_throws_have_valid_bdd: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct UnitProofCertificate {
    pub loop_certificates: Vec<LoopCertificate>,
    pub capture_certificates: Vec<CaptureCertificate>,
    pub try_catch_certificates: Vec<TryCatchCertificate>,
    pub summary_certificates: Vec<SummaryCertificate>,
    pub escape_hatches: Vec<EscapeHatchRecord>,
}

fn canonical_path_key(path: &super::flow::AccessPath) -> Box<str> {
    let mut s = match &path.root {
        AccessRoot::This => "this".to_string(),
        AccessRoot::Binding(b) => format!("#{}", b.0),
        AccessRoot::Global(g) => format!("${g}"),
    };
    for prop in &path.props {
        s.push('.');
        s.push_str(prop);
    }
    s.into_boxed_str()
}

fn collect_nonempty_arrays(env: &FlowEnv) -> Vec<BindingId> {
    let mut out = Vec::new();
    for (idx, alloc_opt) in env.heap.binding_allocs.iter().enumerate() {
        if let Some(alloc) = alloc_opt
            && let Some(Some(HeapFact::Array(arr))) = env.heap.facts.get(alloc.0 as usize)
            && arr.dense
            && arr.min_len().is_some_and(|l| l >= 1.0)
        {
            out.push(BindingId(idx as u32));
        }
    }
    out
}

fn collect_path_narrowings(env: &FlowEnv) -> Vec<(Box<str>, TypeId)> {
    let mut out: Vec<(Box<str>, TypeId)> = env
        .path_narrowings
        .iter()
        .map(|(p, &ty)| (canonical_path_key(p), ty))
        .collect();
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

pub(super) fn stmts_contain_loop(hir: &lyze_hir::HirUnit, stmts: &[StmtId]) -> bool {
    let mut stack: Vec<StmtId> = stmts.to_vec();
    let mut steps = 0usize;
    while let Some(sid) = stack.pop() {
        steps += 1;
        if steps > 256 {
            return true;
        }
        let Some(stmt) = hir.stmts.get(sid.0 as usize) else {
            continue;
        };
        match stmt {
            lyze_hir::Stmt::While { .. }
            | lyze_hir::Stmt::DoWhile { .. }
            | lyze_hir::Stmt::For { .. }
            | lyze_hir::Stmt::ForIn { .. }
            | lyze_hir::Stmt::ForOf { .. }
            | lyze_hir::Stmt::Switch { .. } => return true,
            lyze_hir::Stmt::Block(inner) => stack.extend(inner.iter().copied()),
            lyze_hir::Stmt::If {
                consequent,
                alternate,
                ..
            } => {
                stack.push(*consequent);
                if let Some(alt) = alternate {
                    stack.push(*alt);
                }
            }
            lyze_hir::Stmt::Labeled { body, .. } => stack.push(*body),
            lyze_hir::Stmt::Try {
                block,
                catch_body,
                finally_body,
                ..
            } => {
                stack.extend(block.iter().copied());
                if let Some(cb) = catch_body {
                    stack.extend(cb.iter().copied());
                }
                if let Some(fb) = finally_body {
                    stack.extend(fb.iter().copied());
                }
            }
            _ => {}
        }
    }
    false
}

impl<'a> InferCtx<'a> {
    #[inline]
    pub(super) fn wants_proof_cert(&self) -> bool {
        self.options.emit_proof_cert || self.options.certified
    }

    pub(super) fn escape_hatches_len(&self) -> usize {
        self.proof_cert
            .as_ref()
            .map_or(0, |cert| cert.escape_hatches.len())
    }

    pub(super) fn truncate_escape_hatches(&mut self, len: usize) {
        if let Some(cert) = self.proof_cert.as_mut() {
            cert.escape_hatches.truncate(len);
        }
    }

    pub(super) fn record_escape_hatch(
        &mut self,
        kind: EscapeHatchKind,
        expr: Option<ExprId>,
        stmt: Option<StmtId>,
        detail: impl Into<Box<str>>,
    ) {
        if self.suppress_diagnostics {
            return;
        }
        if let Some(cert) = self.proof_cert.as_mut() {
            if cert
                .escape_hatches
                .iter()
                .any(|r| r.kind == kind && r.expr == expr && r.stmt == stmt)
            {
                return;
            }
            cert.escape_hatches.push(EscapeHatchRecord {
                kind,
                expr,
                stmt,
                detail: detail.into(),
            });
        }
    }

    pub(super) fn record_loop_certificate(
        &mut self,
        stmt: StmtId,
        entry_env: &FlowEnv,
        header_env: &FlowEnv,
        backedge_env: &FlowEnv,
        backedge_reachable: bool,
    ) {
        if !self.wants_proof_cert() || self.suppress_diagnostics {
            return;
        }
        let len = header_env
            .bindings
            .len()
            .min(entry_env.bindings.len())
            .min(backedge_env.bindings.len());
        let mut entry_bindings = Vec::new();
        let mut header_bindings = Vec::new();
        let mut backedge_bindings = Vec::new();
        for i in 0..len {
            let e_ty = entry_env.bindings[i];
            let h_ty = header_env.bindings[i];
            let b_ty = backedge_env.bindings[i];
            if e_ty != TypeStore::UNKNOWN
                || h_ty != TypeStore::UNKNOWN
                || b_ty != TypeStore::UNKNOWN
            {
                let bid = BindingId(i as u32);
                entry_bindings.push((bid, e_ty));
                header_bindings.push((bid, h_ty));
                if backedge_reachable {
                    backedge_bindings.push((bid, b_ty));
                }
            }
        }
        let header_paths = collect_path_narrowings(header_env);
        let backedge_paths = if backedge_reachable {
            collect_path_narrowings(backedge_env)
        } else {
            Vec::new()
        };
        let header_array_nonempty = collect_nonempty_arrays(header_env);
        let backedge_array_nonempty = if backedge_reachable {
            collect_nonempty_arrays(backedge_env)
        } else {
            Vec::new()
        };
        if let Some(cert) = self.proof_cert.as_mut() {
            cert.loop_certificates.push(LoopCertificate {
                stmt,
                entry_bindings,
                header_bindings,
                backedge_reachable,
                backedge_bindings,
                header_paths,
                backedge_paths,
                header_array_nonempty,
                backedge_array_nonempty,
            });
        }
    }

    pub(super) fn record_try_catch_certificate(
        &mut self,
        stmt: StmtId,
        pre_try: &FlowEnv,
        may_throw_join: &FlowEnv,
        catch_entry: &FlowEnv,
    ) {
        if !self.wants_proof_cert() || self.suppress_diagnostics {
            return;
        }
        let len = pre_try
            .bindings
            .len()
            .min(may_throw_join.bindings.len())
            .min(catch_entry.bindings.len());
        let mut pre_try_bindings = Vec::new();
        let mut may_throw_join_bindings = Vec::new();
        let mut catch_entry_bindings = Vec::new();
        for i in 0..len {
            let p_ty = pre_try.bindings[i];
            let j_ty = may_throw_join.bindings[i];
            let c_ty = catch_entry.bindings[i];
            if p_ty != TypeStore::UNKNOWN
                || j_ty != TypeStore::UNKNOWN
                || c_ty != TypeStore::UNKNOWN
            {
                let bid = BindingId(i as u32);
                pre_try_bindings.push((bid, p_ty));
                may_throw_join_bindings.push((bid, j_ty));
                catch_entry_bindings.push((bid, c_ty));
            }
        }
        if let Some(cert) = self.proof_cert.as_mut() {
            cert.try_catch_certificates.push(TryCatchCertificate {
                stmt,
                pre_try_bindings,
                may_throw_join_bindings,
                catch_entry_bindings,
            });
        }
    }

    pub(super) fn record_capture_certificates(
        &mut self,
        closure_expr: ExprId,
        func: &lyze_hir::FunctionData,
        creation_env: &FlowEnv,
    ) {
        if !self.wants_proof_cert() || self.suppress_diagnostics {
            return;
        }
        let mut param_set: rustc_hash::FxHashSet<BindingId> = rustc_hash::FxHashSet::default();
        for p in &func.params {
            if let Some(b) = p.binding {
                param_set.insert(b);
            }
        }
        let mut refs: Vec<BindingId> = Vec::new();
        let mut stmt_stack: Vec<StmtId> = func.body.clone();
        let mut expr_stack: Vec<ExprId> = func.expr_body.into_iter().collect();
        let mut steps = 0usize;
        while let Some(sid) = stmt_stack.pop() {
            steps += 1;
            if steps > 256 {
                break;
            }
            let Some(stmt) = self.hir.stmts.get(sid.0 as usize) else {
                continue;
            };
            match stmt {
                lyze_hir::Stmt::Expr(e) | lyze_hir::Stmt::Throw(e) => expr_stack.push(*e),
                lyze_hir::Stmt::Return(Some(e)) => expr_stack.push(*e),
                lyze_hir::Stmt::Block(ss) => stmt_stack.extend(ss.iter().copied()),
                lyze_hir::Stmt::If {
                    test,
                    consequent,
                    alternate,
                } => {
                    expr_stack.push(*test);
                    stmt_stack.push(*consequent);
                    if let Some(a) = alternate {
                        stmt_stack.push(*a);
                    }
                }
                lyze_hir::Stmt::VarDecl { declarators, .. } => {
                    for d in declarators {
                        if let Some(init) = d.init {
                            expr_stack.push(init);
                        }
                    }
                }
                _ => {}
            }
        }
        while let Some(eid) = expr_stack.pop() {
            steps += 1;
            if steps > 512 {
                break;
            }
            let Some(expr) = self.hir.exprs.get(eid.0 as usize) else {
                continue;
            };
            if let lyze_hir::Expr::Ident { ref_id } = expr
                && let Some(b) = self
                    .hir
                    .references
                    .get(ref_id.0 as usize)
                    .and_then(|r| r.resolved)
                && !param_set.contains(&b)
                && !refs.contains(&b)
            {
                refs.push(b);
            }
        }
        if refs.is_empty() {
            return;
        }
        let closure_env = self.closure_env(creation_env);
        let mut records = Vec::new();
        for b in refs {
            let bi = b.0 as usize;
            if bi >= creation_env.bindings.len() || bi >= closure_env.bindings.len() {
                continue;
            }
            let creation_ty = creation_env.bindings[bi];
            let captured_ty = closure_env.bindings[bi];
            if captured_ty == TypeStore::UNKNOWN {
                continue;
            }
            let mut all_writes = vec![creation_ty];
            for entry in &self.write_log {
                if entry.binding == b && entry.ty != TypeStore::UNKNOWN {
                    all_writes.push(entry.ty);
                }
            }
            let all_writes_union_ty = self.store.union(all_writes);
            let dominated_post_init = !self.reassigned_bindings.contains(&b)
                && !matches!(
                    self.binding_states.get(&b),
                    Some(super::lifecycle::BindingState::UninitPlaceholder(..))
                )
                && self.store.is_assignable(creation_ty, captured_ty);
            if self.store.is_assignable(creation_ty, captured_ty)
                && self.store.is_assignable(all_writes_union_ty, captured_ty)
            {
                records.push(CaptureCertificate {
                    closure_expr,
                    binding: b,
                    captured_ty,
                    creation_ty,
                    all_writes_union_ty,
                    dominated_post_init,
                });
            }
        }
        if !records.is_empty()
            && let Some(cert) = self.proof_cert.as_mut()
        {
            cert.capture_certificates.extend(records);
        }
    }

    pub(super) fn record_summary_certificate(
        &mut self,
        fn_name: &str,
        declared_or_inferred_ret: TypeId,
        summary: &ExportedFnSummary,
        has_normal_return_stmt: bool,
        has_loop_body: bool,
    ) {
        if !self.wants_proof_cert() || self.suppress_diagnostics {
            return;
        }
        let bdd_len = summary.bdd.nodes.len();
        let guarded_throws_have_valid_bdd = summary
            .throws
            .iter()
            .all(|gt| gt.guard.0 < 3 || (gt.guard.0 as usize - 3) < bdd_len);
        let can_return_is_false = summary.can_return == crate::summary::GuardId::FALSE;
        let summary_ret_union = if can_return_is_false {
            TypeStore::NEVER
        } else if summary.returns.is_empty() || summary.has_opaque_return || has_loop_body {
            TypeStore::UNKNOWN
        } else {
            let mut const_tys = Vec::new();
            let mut all_const = true;
            for &(_, sym_id, _) in &summary.returns {
                match summary.nodes.get(sym_id.0 as usize) {
                    Some(crate::summary::SymNode::Const(exp)) => {
                        const_tys.push(crate::ty::import_ty(&mut self.store, exp));
                    }
                    _ => {
                        all_const = false;
                        break;
                    }
                }
            }
            if all_const && !const_tys.is_empty() {
                self.store.union(const_tys)
            } else {
                TypeStore::UNKNOWN
            }
        };
        if matches!(
            self.store.get(declared_or_inferred_ret),
            Ty::Any | Ty::Dynamic(_) | Ty::Error
        ) {
            return;
        }
        if let Some(cert) = self.proof_cert.as_mut() {
            cert.summary_certificates.push(SummaryCertificate {
                fn_name: fn_name.into(),
                declared_or_inferred_ret,
                summary_ret_union,
                can_return_is_false,
                has_normal_return_stmt,
                guarded_throws_have_valid_bdd,
            });
        }
    }
}
