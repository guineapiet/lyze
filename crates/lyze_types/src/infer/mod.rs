mod call;
mod expr;
mod func;
mod heap_ops;
mod narrow;
mod stmt;
mod temporal;

use std::collections::{BTreeMap, HashMap, HashSet};

use lyze_hir::{
    AssignTarget, BindingId, Expr, ExprId, FunctionData, HirUnit, JsDocInfo, Pattern, Stmt,
    TypeExpr,
};

use crate::builtins::{Builtins, EnvKind, populate_builtins};
use crate::heap::HeapOverlay;
use crate::summary::{CallThrowInfo, ExportedFnSummary, HeapDelta};
use crate::ty::{ExportedTy, FnSig, ParamTy, Ty, TypeId, TypeStore, export_ty, import_ty};
use crate::type_expr::eval_type_expr;
use temporal::{HeapMutLogEntry, TemporalFrame, WriteLogEntry};

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum TypeDiagCode {
    PropertyNotFound,
    NotCallable,
    WrongArity,
    TypeMismatch,
    NullableAccess,
    FloatingPromise,
    ImpossibleComparison,
    AlwaysThrows,
    MayThrow,
}

impl TypeDiagCode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::PropertyNotFound => "property-not-found",
            Self::NotCallable => "not-callable",
            Self::WrongArity => "wrong-arity",
            Self::TypeMismatch => "type-mismatch",
            Self::NullableAccess => "nullable-access",
            Self::FloatingPromise => "floating-promise",
            Self::ImpossibleComparison => "impossible-comparison",
            Self::AlwaysThrows => "always-throws",
            Self::MayThrow => "may-throw",
        }
    }

    pub const fn is_warning(self) -> bool {
        matches!(
            self,
            Self::FloatingPromise | Self::ImpossibleComparison | Self::MayThrow
        )
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TypeDiagnostic {
    pub code: TypeDiagCode,
    pub expr: ExprId,
    pub message: String,
    pub help: Option<String>,
}

#[derive(Clone, Debug)]
pub struct InferOptions {
    pub strict: bool,
    pub env: EnvKind,
    pub external_globals: Vec<(Box<str>, ExportedTy)>,
    pub imported_types: Vec<(BindingId, ExportedTy)>,
}

impl Default for InferOptions {
    fn default() -> Self {
        Self {
            strict: false,
            env: EnvKind::Browser,
            external_globals: Vec::new(),
            imported_types: Vec::new(),
        }
    }
}

#[derive(Clone, Debug)]
pub struct UnitInferenceResult {
    pub store: TypeStore,
    pub expr_types: Vec<TypeId>,
    pub binding_types: Vec<TypeId>,
    pub binding_init_types: Vec<TypeId>,
    pub top_level_types: Vec<(Box<str>, ExportedTy)>,
    pub exports: Vec<(Box<str>, ExportedTy)>,
    pub diagnostics: Vec<TypeDiagnostic>,
    pub total_expr_count: u32,
    pub dynamic_expr_count: u32,
    pub unsupported_dts_count: u32,
    pub call_throws: HashMap<ExprId, CallThrowInfo>,
    pub call_rejects: HashMap<ExprId, Vec<Box<str>>>,
    pub throw_messages: HashMap<Box<str>, Box<str>>,
}

const MAX_LIFECYCLE_LITERALS: usize = 4;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct StoredPredicate {
    pub(super) expr_id: ExprId,
    pub(super) rev_stamps: Vec<(BindingId, u32)>,
}

#[derive(Clone, Debug)]
pub(super) struct FlowEnv {
    pub(super) bindings: Vec<TypeId>,
    pub(super) bind_rev: Vec<u32>,
    pub(super) member_narrowings: HashMap<(BindingId, Box<str>), TypeId>,
    pub(super) predicate_aliases: HashMap<BindingId, StoredPredicate>,
    pub(super) heap: HeapOverlay,
    pub(super) terminated: bool,
}

impl FlowEnv {
    pub(super) fn new(binding_count: usize, init: TypeId) -> Self {
        Self {
            bindings: vec![init; binding_count],
            bind_rev: vec![0; binding_count],
            member_narrowings: HashMap::new(),
            predicate_aliases: HashMap::new(),
            heap: HeapOverlay::new(binding_count),
            terminated: false,
        }
    }

    pub(super) fn get_binding(&self, id: BindingId) -> TypeId {
        self.bindings
            .get(id.0 as usize)
            .copied()
            .unwrap_or(TypeStore::UNKNOWN)
    }

    pub(super) fn get_rev(&self, id: BindingId) -> u32 {
        self.bind_rev.get(id.0 as usize).copied().unwrap_or(0)
    }

    pub(super) fn set_binding(&mut self, id: BindingId, ty: TypeId) {
        let idx = id.0 as usize;
        if let Some(slot) = self.bindings.get_mut(idx) {
            *slot = ty;
        }
        if let Some(rev) = self.bind_rev.get_mut(idx) {
            *rev = rev.wrapping_add(1);
        }
        self.member_narrowings.retain(|(b, _), _| *b != id);
        self.predicate_aliases.remove(&id);
    }

    pub(super) fn narrow_binding(&mut self, id: BindingId, ty: TypeId) {
        if let Some(slot) = self.bindings.get_mut(id.0 as usize) {
            *slot = ty;
        }
    }

    pub(super) fn narrow_member(&mut self, id: BindingId, prop: Box<str>, ty: TypeId) {
        self.member_narrowings.insert((id, prop), ty);
    }

    pub(super) fn get_member(&self, id: BindingId, prop: &str) -> Option<TypeId> {
        self.member_narrowings
            .iter()
            .find(|((b, p), _)| *b == id && &**p == prop)
            .map(|(_, &ty)| ty)
    }

    pub(super) fn join(&self, other: &FlowEnv, store: &mut TypeStore) -> FlowEnv {
        if self.terminated && !other.terminated {
            return other.clone();
        }
        if other.terminated && !self.terminated {
            return self.clone();
        }
        self.join_fields(other, store, self.terminated && other.terminated)
    }

    pub(super) fn join_ignoring_terminated(
        &self,
        other: &FlowEnv,
        store: &mut TypeStore,
    ) -> FlowEnv {
        self.join_fields(other, store, false)
    }

    fn join_fields(&self, other: &FlowEnv, store: &mut TypeStore, terminated: bool) -> FlowEnv {
        let len = self.bindings.len().min(other.bindings.len());
        let mut bindings = Vec::with_capacity(len);
        let mut bind_rev = Vec::with_capacity(len);
        for i in 0..len {
            let a = self.bindings[i];
            let b = other.bindings[i];
            bindings.push(if a == b { a } else { store.union([a, b]) });
            let ra = self.bind_rev.get(i).copied().unwrap_or(0);
            let rb = other.bind_rev.get(i).copied().unwrap_or(0);
            bind_rev.push(ra.max(rb));
        }
        let mut member_narrowings = HashMap::new();
        for (k, &va) in &self.member_narrowings {
            if let Some(&vb) = other.member_narrowings.get(k) {
                let joined = if va == vb { va } else { store.union([va, vb]) };
                member_narrowings.insert(k.clone(), joined);
            }
        }
        let mut predicate_aliases = HashMap::new();
        for (k, pa) in &self.predicate_aliases {
            if let Some(pb) = other.predicate_aliases.get(k)
                && pa == pb
            {
                predicate_aliases.insert(*k, pa.clone());
            }
        }
        let heap = self.heap.join(&other.heap, store);
        FlowEnv {
            bindings,
            bind_rev,
            member_narrowings,
            predicate_aliases,
            heap,
            terminated,
        }
    }
}

pub(super) struct InferCtx<'a> {
    pub(super) hir: &'a HirUnit,
    pub(super) options: &'a InferOptions,
    pub(super) store: TypeStore,
    pub(super) builtins: Builtins,
    pub(super) globals: HashMap<Box<str>, TypeId>,
    pub(super) expr_types: Vec<TypeId>,
    pub(super) base_binding_types: Vec<TypeId>,
    pub(super) init_binding_types: Vec<TypeId>,
    pub(super) class_instances: HashMap<BindingId, TypeId>,
    pub(super) class_ctors: HashMap<BindingId, TypeId>,
    pub(super) diagnostics: Vec<TypeDiagnostic>,
    pub(super) suppress_diagnostics: bool,
    pub(super) return_stack: Vec<Vec<TypeId>>,
    pub(super) return_expected_stack: Vec<Option<TypeId>>,
    pub(super) this_stack: Vec<TypeId>,
    pub(super) loop_break_envs: Vec<Vec<FlowEnv>>,
    pub(super) empty_obj_bindings: HashMap<BindingId, BTreeMap<Box<str>, TypeId>>,
    pub(super) empty_arr_bindings: HashMap<BindingId, Vec<TypeId>>,
    pub(super) seeded_imports: HashSet<BindingId>,
    pub(super) reassigned_bindings: HashSet<BindingId>,
    pub(super) unannotated_fn_bindings: HashSet<BindingId>,
    pub(super) default_export_ty: Option<TypeId>,
    pub(super) typedefs: HashMap<Box<str>, TypeExpr>,
    pub(super) jsdoc_map: HashMap<BindingId, &'a JsDocInfo>,
    pub(super) unsupported_dts_count: u32,
    pub(super) next_symbol_id: u32,
    pub(super) loop_thresholds: Vec<f64>,
    pub(super) fn_summaries: HashMap<BindingId, Option<Box<ExportedFnSummary>>>,
    pub(super) call_throws: HashMap<ExprId, CallThrowInfo>,
    pub(super) call_rejects: HashMap<ExprId, Vec<Box<str>>>,
    pub(super) expr_rejects: HashMap<ExprId, Vec<TypeId>>,
    pub(super) binding_rejects: HashMap<BindingId, Vec<TypeId>>,
    pub(super) throw_messages: HashMap<Box<str>, Box<str>>,
    pub(super) throws_stack: Vec<(Vec<TypeId>, bool)>,
    pub(super) in_expected_throw: bool,
    pub(super) in_try_catch_depth: u32,
    pub(super) in_entrypoint_callback: bool,
    pub(super) in_async_fn: bool,
    pub(super) write_log: Vec<WriteLogEntry>,
    pub(super) heap_mut_log: Vec<HeapMutLogEntry>,
    pub(super) temporal_stack: Vec<TemporalFrame>,
    pub(super) active_loop_vars: Vec<(BindingId, bool)>,
    pub(super) in_for_let_update: bool,
    pub(super) pending_expr_fact: Option<(ExprId, crate::heap::HeapFact)>,
    pub(super) pending_arm_deltas:
        HashMap<ExprId, (crate::heap::AllocId, Vec<(TypeId, HeapDelta)>)>,
    pub(super) class_init_fields: HashMap<BindingId, BTreeMap<Box<str>, TypeId>>,
}

pub fn infer_unit(hir: &HirUnit, options: &InferOptions) -> UnitInferenceResult {
    let mut store = TypeStore::new();
    let builtins = populate_builtins(&mut store, options.env);
    let mut globals = builtins.globals.clone();
    for (name, exp_ty) in &options.external_globals {
        let id = import_ty(&mut store, exp_ty);
        globals.insert(name.clone(), id);
    }

    let expr_len = hir.exprs.len();
    let bind_len = hir.bindings.len();

    let typedefs: HashMap<Box<str>, TypeExpr> = hir
        .typedefs
        .iter()
        .map(|td| (td.name.clone(), td.ty.clone()))
        .collect();
    let jsdoc_map: HashMap<BindingId, &JsDocInfo> = hir
        .binding_jsdoc
        .iter()
        .map(|(b, info)| (*b, info))
        .collect();

    let reassigned_bindings = collect_reassigned_bindings(hir);
    let loop_thresholds = collect_loop_thresholds(hir);

    let mut ctx = InferCtx {
        hir,
        options,
        store,
        builtins,
        globals,
        expr_types: vec![TypeStore::UNKNOWN; expr_len],
        base_binding_types: vec![TypeStore::UNKNOWN; bind_len],
        init_binding_types: vec![TypeStore::UNKNOWN; bind_len],
        class_instances: HashMap::new(),
        class_ctors: HashMap::new(),
        diagnostics: Vec::new(),
        suppress_diagnostics: false,
        return_stack: Vec::new(),
        return_expected_stack: Vec::new(),
        this_stack: Vec::new(),
        loop_break_envs: Vec::new(),
        empty_obj_bindings: HashMap::new(),
        empty_arr_bindings: HashMap::new(),
        seeded_imports: HashSet::new(),
        reassigned_bindings,
        unannotated_fn_bindings: HashSet::new(),
        default_export_ty: None,
        typedefs,
        jsdoc_map,
        unsupported_dts_count: 0,
        next_symbol_id: 1,
        loop_thresholds,
        fn_summaries: HashMap::new(),
        call_throws: HashMap::new(),
        call_rejects: HashMap::new(),
        expr_rejects: HashMap::new(),
        binding_rejects: HashMap::new(),
        throw_messages: HashMap::new(),
        throws_stack: Vec::new(),
        in_expected_throw: false,
        in_try_catch_depth: 0,
        in_entrypoint_callback: false,
        in_async_fn: false,
        write_log: Vec::new(),
        heap_mut_log: Vec::new(),
        temporal_stack: vec![TemporalFrame::default()],
        active_loop_vars: Vec::new(),
        in_for_let_update: false,
        pending_expr_fact: None,
        pending_arm_deltas: HashMap::new(),
        class_init_fields: HashMap::new(),
    };

    let init_ty = if options.strict {
        TypeStore::UNKNOWN
    } else {
        TypeStore::DYNAMIC_PARAM
    };
    let mut env = FlowEnv::new(bind_len, init_ty);

    for (binding_id, exp_ty) in &options.imported_types {
        let ty = import_ty(&mut ctx.store, exp_ty);
        ctx.define_binding_both(&mut env, *binding_id, ty);
        ctx.seeded_imports.insert(*binding_id);
    }

    ctx.predeclare_hoisted(&mut env);
    ctx.infer_stmt_list(&hir.root_stmts, &mut env);
    ctx.drain_temporal_frame();

    for i in 0..bind_len {
        if ctx.base_binding_types[i] == TypeStore::UNKNOWN {
            ctx.base_binding_types[i] = env.bindings[i];
        }
        if ctx.init_binding_types[i] == TypeStore::UNKNOWN {
            ctx.init_binding_types[i] = ctx.base_binding_types[i];
        }
    }

    let mut top_level_types = Vec::with_capacity(hir.top_level_decls.len());
    for decl in &hir.top_level_decls {
        let ty = env.get_binding(decl.binding);
        let exp = export_ty(&ctx.store, ty);
        top_level_types.push((decl.name.clone(), exp));
    }

    let exports = collect_unit_exports(
        hir,
        &env,
        &ctx.expr_types,
        &ctx.store,
        ctx.default_export_ty,
    );

    let mut total_expr_count = 0u32;
    let mut dynamic_expr_count = 0u32;
    let mut unsupported_dts_expr_count = 0u32;
    for &ty in &ctx.expr_types {
        total_expr_count += 1;
        if ctx.store.is_dynamic(ty) {
            dynamic_expr_count += 1;
        }
        if contains_unsupported_dts(&ctx.store, ty) {
            unsupported_dts_expr_count += 1;
        }
    }

    if hir.has_syntax_errors {
        ctx.diagnostics.clear();
    }

    UnitInferenceResult {
        store: ctx.store,
        expr_types: ctx.expr_types,
        binding_types: ctx.base_binding_types,
        binding_init_types: ctx.init_binding_types,
        top_level_types,
        exports,
        diagnostics: ctx.diagnostics,
        total_expr_count,
        dynamic_expr_count,
        unsupported_dts_count: ctx.unsupported_dts_count + unsupported_dts_expr_count,
        call_throws: ctx.call_throws,
        call_rejects: ctx.call_rejects,
        throw_messages: ctx.throw_messages,
    }
}

fn contains_unsupported_dts(store: &TypeStore, id: TypeId) -> bool {
    match store.get(id) {
        Ty::Dynamic(crate::ty::DynamicReason::UnsupportedDts) => true,
        Ty::Union(members) => members.iter().any(|&m| contains_unsupported_dts(store, m)),
        _ => false,
    }
}

fn collect_reassigned_bindings(hir: &HirUnit) -> HashSet<BindingId> {
    let mut reassigned = HashSet::new();
    for expr in &hir.exprs {
        match expr {
            Expr::Assign {
                target:
                    AssignTarget::Binding {
                        binding: Some(b), ..
                    },
                ..
            } => {
                reassigned.insert(*b);
            }
            Expr::Update {
                target: Some(b), ..
            } => {
                reassigned.insert(*b);
            }
            _ => {}
        }
    }
    reassigned
}

fn collect_loop_thresholds(hir: &HirUnit) -> Vec<f64> {
    let mut ts = vec![-1.0, 0.0, 1.0];
    for expr in &hir.exprs {
        if let Expr::Number(bits) = expr {
            let v = f64::from_bits(*bits);
            if v.is_finite() {
                ts.push(v);
            }
        }
    }
    ts.sort_by(|a, b| a.total_cmp(b));
    ts.dedup_by(|a, b| a.to_bits() == b.to_bits());
    ts
}

fn collect_pattern_exports(
    hir: &HirUnit,
    pattern: &Pattern,
    env: &FlowEnv,
    store: &TypeStore,
    out: &mut BTreeMap<Box<str>, ExportedTy>,
) {
    match pattern {
        Pattern::Ident(binding_id) => {
            if let Some(binding) = hir.bindings.get(binding_id.0 as usize) {
                let ty = env.get_binding(*binding_id);
                out.insert(binding.name.clone(), export_ty(store, ty));
            }
        }
        Pattern::Object { props, rest } => {
            for (_, sub, _) in props {
                collect_pattern_exports(hir, sub, env, store, out);
            }
            if let Some(rest_pat) = rest {
                collect_pattern_exports(hir, rest_pat, env, store, out);
            }
        }
        Pattern::Array { elements, rest } => {
            for (sub_opt, _) in elements {
                if let Some(sub) = sub_opt {
                    collect_pattern_exports(hir, sub, env, store, out);
                }
            }
            if let Some(rest_pat) = rest {
                collect_pattern_exports(hir, rest_pat, env, store, out);
            }
        }
        Pattern::Other => {}
    }
}

fn collect_unit_exports(
    hir: &HirUnit,
    env: &FlowEnv,
    expr_types: &[TypeId],
    store: &TypeStore,
    default_export_ty: Option<TypeId>,
) -> Vec<(Box<str>, ExportedTy)> {
    let mut map: BTreeMap<Box<str>, ExportedTy> = BTreeMap::new();
    for &stmt_id in &hir.root_stmts {
        match &hir.stmts[stmt_id.0 as usize] {
            Stmt::ExportNamed {
                source: None,
                specifiers,
                decl,
            } => {
                if let Some(d) = decl {
                    match &hir.stmts[d.0 as usize] {
                        Stmt::VarDecl { declarators, .. } => {
                            for declarator in declarators {
                                collect_pattern_exports(
                                    hir,
                                    &declarator.pattern,
                                    env,
                                    store,
                                    &mut map,
                                );
                            }
                        }
                        Stmt::FunctionDecl(func) => {
                            if let Some(b) = func.name
                                && let Some(binding) = hir.bindings.get(b.0 as usize)
                            {
                                map.insert(
                                    binding.name.clone(),
                                    export_ty(store, env.get_binding(b)),
                                );
                            }
                        }
                        Stmt::ClassDecl(class) => {
                            if let Some(b) = class.name
                                && let Some(binding) = hir.bindings.get(b.0 as usize)
                            {
                                map.insert(
                                    binding.name.clone(),
                                    export_ty(store, env.get_binding(b)),
                                );
                            }
                        }
                        _ => {}
                    }
                }
                for (_, exported, binding_opt) in specifiers {
                    if let Some(b) = binding_opt {
                        map.insert(exported.clone(), export_ty(store, env.get_binding(*b)));
                    }
                }
            }
            Stmt::ExportDefault { expr, decl } => {
                if let Some(e) = expr {
                    let ty = expr_types
                        .get(e.0 as usize)
                        .copied()
                        .unwrap_or(TypeStore::UNKNOWN);
                    map.insert("default".into(), export_ty(store, ty));
                } else if let Some(d) = decl {
                    match &hir.stmts[d.0 as usize] {
                        Stmt::FunctionDecl(func) => {
                            let ty = func
                                .name
                                .map(|b| env.get_binding(b))
                                .or(default_export_ty)
                                .unwrap_or(TypeStore::UNKNOWN);
                            map.insert("default".into(), export_ty(store, ty));
                        }
                        Stmt::ClassDecl(class) => {
                            let ty = class
                                .name
                                .map(|b| env.get_binding(b))
                                .or(default_export_ty)
                                .unwrap_or(TypeStore::UNKNOWN);
                            map.insert("default".into(), export_ty(store, ty));
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
    map.into_iter().collect()
}

impl<'a> InferCtx<'a> {
    pub(super) fn emit(
        &mut self,
        code: TypeDiagCode,
        expr: ExprId,
        message: String,
        help: Option<String>,
    ) {
        if self.hir.has_syntax_errors || self.suppress_diagnostics {
            return;
        }
        self.diagnostics.push(TypeDiagnostic {
            code,
            expr,
            message,
            help,
        });
    }

    pub(super) fn record_expr(&mut self, id: ExprId, ty: TypeId) -> TypeId {
        if let Some(slot) = self.expr_types.get_mut(id.0 as usize) {
            *slot = ty;
        }
        ty
    }

    pub(super) fn define_binding_both(&mut self, env: &mut FlowEnv, id: BindingId, ty: TypeId) {
        env.set_binding(id, ty);
        self.record_write(id, ty, false);
        let idx = id.0 as usize;
        if let Some(slot) = self.base_binding_types.get_mut(idx) {
            *slot = ty;
        }
        if let Some(slot) = self.init_binding_types.get_mut(idx) {
            *slot = ty;
        }
    }

    pub(super) fn assign_binding_both(&mut self, env: &mut FlowEnv, id: BindingId, ty: TypeId) {
        env.set_binding(id, ty);
        self.record_write(id, ty, self.in_for_let_update);
        let idx = id.0 as usize;
        if let Some(slot) = self.base_binding_types.get_mut(idx) {
            if *slot == TypeStore::UNKNOWN {
                *slot = ty;
            } else if *slot != ty {
                let joined = self.store.union([*slot, ty]);
                *slot = self.store.coalesce_literals(joined, MAX_LIFECYCLE_LITERALS);
            }
        }
    }

    pub(super) fn join_loop_backedge(&mut self, entry: &FlowEnv, back: &FlowEnv) -> FlowEnv {
        if back.terminated {
            return entry.clone();
        }
        let len = entry.bindings.len().min(back.bindings.len());
        let mut bindings = Vec::with_capacity(len);
        let mut bind_rev = Vec::with_capacity(len);
        for i in 0..len {
            let a = entry.bindings[i];
            let b = back.bindings[i];
            let joined = if a == b {
                a
            } else if let (Some(na), Some(nb)) =
                (self.store.as_num_domain(a), self.store.as_num_domain(b))
            {
                let widened_nd = na.widen_with_thresholds(&nb, &self.loop_thresholds);
                let widened = self.store.refined_number(widened_nd);
                if self.reassigned_bindings.contains(&BindingId(i as u32))
                    && let Some(slot) = self.base_binding_types.get_mut(i)
                    && *slot != TypeStore::UNKNOWN
                {
                    let lu = self.store.union([*slot, widened]);
                    *slot = self.store.coalesce_literals(lu, MAX_LIFECYCLE_LITERALS);
                }
                widened
            } else if let (Some(sa), Some(sb)) =
                (self.store.as_str_domain(a), self.store.as_str_domain(b))
            {
                let widened_sd = sa.widen(&sb);
                let widened = self.store.refined_string(widened_sd);
                if self.reassigned_bindings.contains(&BindingId(i as u32))
                    && let Some(slot) = self.base_binding_types.get_mut(i)
                    && *slot != TypeStore::UNKNOWN
                {
                    let lu = self.store.union([*slot, widened]);
                    *slot = self.store.coalesce_literals(lu, MAX_LIFECYCLE_LITERALS);
                }
                widened
            } else {
                let u = self.store.union([a, b]);
                let widened = self.store.widen_union_literals(u);
                if self.reassigned_bindings.contains(&BindingId(i as u32))
                    && let Some(slot) = self.base_binding_types.get_mut(i)
                    && *slot != TypeStore::UNKNOWN
                {
                    let lu = self.store.union([*slot, widened]);
                    *slot = self.store.coalesce_literals(lu, MAX_LIFECYCLE_LITERALS);
                }
                widened
            };
            bindings.push(joined);
            let ra = entry.bind_rev.get(i).copied().unwrap_or(0);
            let rb = back.bind_rev.get(i).copied().unwrap_or(0);
            bind_rev.push(ra.max(rb));
        }
        let mut member_narrowings = HashMap::new();
        for (k, &va) in &entry.member_narrowings {
            if let Some(&vb) = back.member_narrowings.get(k) {
                let joined = if va == vb {
                    va
                } else {
                    self.store.union([va, vb])
                };
                member_narrowings.insert(k.clone(), joined);
            }
        }
        let mut predicate_aliases = HashMap::new();
        for (k, pa) in &entry.predicate_aliases {
            if let Some(pb) = back.predicate_aliases.get(k)
                && pa == pb
            {
                predicate_aliases.insert(*k, pa.clone());
            }
        }
        let heap =
            entry
                .heap
                .join_loop_backedge(&back.heap, &mut self.store, &self.loop_thresholds);
        FlowEnv {
            bindings,
            bind_rev,
            member_narrowings,
            predicate_aliases,
            heap,
            terminated: false,
        }
    }

    pub(super) fn unannotated_param_ty(&self) -> TypeId {
        if self.options.strict {
            TypeStore::UNKNOWN
        } else {
            TypeStore::DYNAMIC_PARAM
        }
    }

    pub(super) fn eval_type(&mut self, expr: &TypeExpr) -> TypeId {
        eval_type_expr(
            &mut self.store,
            expr,
            &self.typedefs,
            &self.builtins,
            0,
            &mut self.unsupported_dts_count,
        )
    }

    pub(super) fn predeclare_hoisted(&mut self, env: &mut FlowEnv) {
        for &stmt_id in &self.hir.root_stmts {
            self.predeclare_stmt(stmt_id, env);
        }
    }

    fn predeclare_stmt(&mut self, stmt_id: lyze_hir::StmtId, env: &mut FlowEnv) {
        match &self.hir.stmts[stmt_id.0 as usize] {
            Stmt::FunctionDecl(func) => {
                if let Some(b) = func.name {
                    let jsdoc = self.jsdoc_map.get(&b).copied();
                    let sig = self.make_placeholder_fn_sig(func, jsdoc);
                    let has_doc_params = jsdoc.is_some_and(|j| !j.params.is_empty());
                    if !has_doc_params {
                        self.unannotated_fn_bindings.insert(b);
                    }
                    let ty = self.store.intern(Ty::Function(sig));
                    self.define_binding_both(env, b, ty);
                }
            }
            Stmt::ClassDecl(class) => {
                if let Some(b) = class.name {
                    let name = self.hir.bindings[b.0 as usize].name.clone();
                    let nom = self.store.new_nominal(name, None);
                    let inst = self.store.object_full(vec![], None, Some(nom));
                    self.store.set_nominal_instance_ty(nom, inst);
                    self.class_instances.insert(b, inst);
                    let ctor = self
                        .store
                        .intern(Ty::Function(FnSig::simple(vec![], None, inst)));
                    self.class_ctors.insert(b, ctor);
                    self.define_binding_both(env, b, ctor);
                }
            }
            Stmt::ExportNamed { decl: Some(d), .. } | Stmt::ExportDefault { decl: Some(d), .. } => {
                self.predeclare_stmt(*d, env);
            }
            _ => {}
        }
    }

    pub(super) fn make_placeholder_fn_sig(
        &mut self,
        func: &FunctionData,
        jsdoc: Option<&JsDocInfo>,
    ) -> FnSig {
        let mut params = Vec::new();
        let mut rest_param = None;
        for (i, p) in func.params.iter().enumerate() {
            let param_name = p
                .binding
                .map(|b| self.hir.bindings[b.0 as usize].name.clone())
                .unwrap_or_else(|| "_".into());
            let doc_param = jsdoc.and_then(|j| {
                j.params
                    .iter()
                    .find(|dp| dp.name == param_name)
                    .or_else(|| j.params.get(i))
            });
            let doc_ty = doc_param
                .and_then(|dp| dp.ty.as_ref())
                .map(|expr| self.eval_type(expr));
            let ty = doc_ty.unwrap_or_else(|| self.unannotated_param_ty());
            let is_rest = p.is_rest || doc_param.is_some_and(|dp| dp.is_rest);
            let is_optional = p.default.is_some() || doc_param.is_some_and(|dp| dp.optional);
            if is_rest {
                rest_param = Some(ty);
            } else {
                params.push(ParamTy {
                    name: param_name,
                    ty,
                    optional: is_optional,
                });
            }
        }
        let ret = if let Some(exp) = jsdoc
            .and_then(|j| j.returns.as_ref())
            .map(|e| self.eval_type(e))
        {
            if func.is_async {
                let inner = self.store.awaited(exp);
                self.store.promise(inner)
            } else {
                exp
            }
        } else {
            TypeStore::UNKNOWN
        };
        FnSig::simple(params, rest_param, ret)
    }

    pub(super) fn lookup_expr_rejects(&self, expr_id: ExprId) -> Vec<TypeId> {
        if let Some(rejs) = self.expr_rejects.get(&expr_id)
            && !rejs.is_empty()
        {
            return rejs.clone();
        }
        if let Expr::Ident { ref_id } = self.hir.exprs[expr_id.0 as usize]
            && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
            && let Some(rejs) = self.binding_rejects.get(&b)
        {
            return rejs.clone();
        }
        Vec::new()
    }

    pub(super) fn type_display_names(&self, tys: &[TypeId]) -> Vec<String> {
        let mut names: Vec<String> = tys
            .iter()
            .map(|&t| {
                if let Ty::Object(obj) = self.store.get(t)
                    && let Some(nom) = obj.nominal
                {
                    return self.store.nominal_name(nom).to_string();
                }
                self.store.display(t)
            })
            .collect();
        names.sort();
        names.dedup();
        names
    }

    pub(super) fn dedup_types_by_name(&self, mut tys: Vec<TypeId>) -> Vec<TypeId> {
        tys.sort_by_key(|&t| {
            if let Ty::Object(obj) = self.store.get(t)
                && let Some(nom) = obj.nominal
            {
                return self.store.nominal_name(nom).to_string();
            }
            self.store.display(t)
        });
        tys.dedup();
        tys
    }
}
