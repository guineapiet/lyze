mod call;
mod class;
mod dom;
mod exports;
mod expr;
mod flow;
mod func;
mod heap_ops;
mod narrow;
mod setup;
mod stmt;
mod temporal;

use std::collections::{BTreeMap, HashMap, HashSet};

use lyze_hir::{BindingId, Expr, ExprId, FunctionData, HirUnit, JsDocInfo, Stmt, TypeExpr};

use crate::builtins::{Builtins, EnvKind, populate_builtins};
use crate::summary::{CallThrowInfo, ExportedFnSummary, HeapDelta};
use crate::trace::{FlowEvent, FlowEventKind};
use crate::ty::{
    ArityMode, CallableTy, ExportArena, ExportedNominalDef, ExportedTy, FnCallKind, FnSig,
    NominalId, ParamTy, Ty, TypeId, TypeStore, export_ty, import_nominal_arena, import_ty,
};
use crate::type_expr::eval_type_expr;
use exports::{
    CjsExports, collect_loop_thresholds, collect_reassigned_bindings, collect_unit_exports,
    contains_unsupported_dts,
};
use flow::{FlowEnv, StoredPredicate};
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
    NanArithmetic,
    ConstReassign,
    ReadonlyAssign,
    SuperBeforeThis,
    PrivateAccess,
    JsDocPrivateAccess,
    ClassRequiresNew,
    NotConstructible,
    AbstractInstantiation,
    UnboundMethod,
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
            Self::NanArithmetic => "nan-arithmetic",
            Self::ConstReassign => "const-reassign",
            Self::ReadonlyAssign => "readonly-assign",
            Self::SuperBeforeThis => "super-before-this",
            Self::PrivateAccess | Self::JsDocPrivateAccess => "private-access",
            Self::ClassRequiresNew => "class-requires-new",
            Self::NotConstructible => "not-constructible",
            Self::AbstractInstantiation => "abstract-instantiation",
            Self::UnboundMethod => "unbound-method",
        }
    }

    pub const fn is_warning(self) -> bool {
        matches!(
            self,
            Self::FloatingPromise
                | Self::ImpossibleComparison
                | Self::MayThrow
                | Self::JsDocPrivateAccess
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

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HtmlDomContext {
    pub element_ids: Vec<(Box<str>, Box<str>, u32)>,
    pub script_index: u32,
    pub is_module_or_defer: bool,
}

#[derive(Clone, Debug)]
pub struct InferOptions {
    pub strict: bool,
    pub env: EnvKind,
    pub file_hash: u64,
    pub external_globals: Vec<(Box<str>, ExportedTy)>,
    pub imported_nominals: Vec<ExportedNominalDef>,
    pub imported_types: Vec<(BindingId, ExportedTy)>,
    pub cjs_requires: Vec<(Box<str>, ExportedTy)>,
    pub html_dom: Option<HtmlDomContext>,
    pub trace_flow: bool,
}

impl Default for InferOptions {
    fn default() -> Self {
        Self {
            strict: false,
            env: EnvKind::Browser,
            file_hash: 0,
            external_globals: Vec::new(),
            imported_nominals: Vec::new(),
            imported_types: Vec::new(),
            cjs_requires: Vec::new(),
            html_dom: None,
            trace_flow: false,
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
    pub exported_nominals: Vec<ExportedNominalDef>,
    pub diagnostics: Vec<TypeDiagnostic>,
    pub total_expr_count: u32,
    pub dynamic_expr_count: u32,
    pub unsupported_dts_count: u32,
    pub call_throws: HashMap<ExprId, CallThrowInfo>,
    pub call_rejects: HashMap<ExprId, Vec<Box<str>>>,
    pub throw_messages: HashMap<Box<str>, Box<str>>,
    pub flow_events: Vec<FlowEvent>,
}

const MAX_LIFECYCLE_LITERALS: usize = 4;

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
    pub(self) loop_break_envs: Vec<Vec<FlowEnv>>,
    pub(super) empty_arr_bindings: HashMap<BindingId, Vec<TypeId>>,
    pub(super) seeded_imports: HashSet<BindingId>,
    pub(super) reassigned_bindings: HashSet<BindingId>,
    pub(super) default_export_ty: Option<TypeId>,
    pub(super) cjs_default_export: Option<TypeId>,
    pub(super) cjs_default_export_binding: Option<BindingId>,
    pub(super) cjs_named_exports: HashMap<Box<str>, TypeId>,
    pub(super) cjs_named_export_bindings: HashMap<Box<str>, BindingId>,
    pub(super) cjs_requires: HashMap<Box<str>, ExportedTy>,
    pub(super) typedefs: HashMap<Box<str>, TypeExpr>,
    pub(super) jsdoc_map: HashMap<BindingId, &'a JsDocInfo>,
    pub(super) expr_jsdoc: HashMap<ExprId, &'a JsDocInfo>,
    pub(super) current_class_nominal: Vec<crate::ty::NominalId>,
    pub(super) super_parent_stack: Vec<Option<crate::ty::NominalId>>,
    pub(super) super_ctor_stack: Vec<Option<TypeId>>,
    pub(super) fn_ctor_bindings: HashSet<BindingId>,
    pub(super) next_def_idx: u32,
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
    pub(super) in_fn_depth: u32,
    pub(super) top_level_fn_decls: HashMap<BindingId, FunctionData>,
    pub(super) top_level_fn_order: Vec<BindingId>,
    pub(super) checked_top_level_fns: HashSet<BindingId>,
    pub(super) in_setup_fn_stack: HashSet<BindingId>,
    pub(super) setup_call_depth: u8,
    pub(super) setup_fn_writes: HashMap<BindingId, HashMap<BindingId, TypeId>>,
    pub(super) uninit_or_placeholder_bindings: HashSet<BindingId>,
    pub(super) flow_events: Vec<FlowEvent>,
    pub(super) current_narrow_cond: Option<(Option<ExprId>, Box<str>)>,
}

pub fn infer_unit(hir: &HirUnit, options: &InferOptions) -> UnitInferenceResult {
    let mut store = TypeStore::new();
    let builtins = populate_builtins(&mut store, options.env);
    let mut globals = builtins.globals.clone();
    if !options.strict
        && let Some(dom) = &options.html_dom
    {
        for (id, tag, _) in &dom.element_ids {
            if dom::is_valid_js_ident(id) && !globals.contains_key(id.as_ref()) {
                let iface = dom::html_tag_to_interface_name(tag);
                let ty = crate::stdlib_bridge::ensure_stdlib_nominal(&mut store, iface);
                globals.insert(id.clone(), ty);
            }
        }
    }
    import_nominal_arena(&mut store, &options.imported_nominals);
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
    let expr_jsdoc: HashMap<ExprId, &JsDocInfo> =
        hir.expr_jsdoc.iter().map(|(e, info)| (*e, info)).collect();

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
        empty_arr_bindings: HashMap::new(),
        seeded_imports: HashSet::new(),
        reassigned_bindings,
        default_export_ty: None,
        cjs_default_export: None,
        cjs_default_export_binding: None,
        cjs_named_exports: HashMap::new(),
        cjs_named_export_bindings: HashMap::new(),
        cjs_requires: options.cjs_requires.iter().cloned().collect(),
        typedefs,
        jsdoc_map,
        expr_jsdoc,
        current_class_nominal: Vec::new(),
        super_parent_stack: Vec::new(),
        super_ctor_stack: Vec::new(),
        fn_ctor_bindings: HashSet::new(),
        next_def_idx: 0,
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
        in_fn_depth: 0,
        top_level_fn_decls: HashMap::new(),
        top_level_fn_order: Vec::new(),
        checked_top_level_fns: HashSet::new(),
        in_setup_fn_stack: HashSet::new(),
        setup_call_depth: 0,
        setup_fn_writes: HashMap::new(),
        uninit_or_placeholder_bindings: HashSet::new(),
        flow_events: Vec::new(),
        current_narrow_cond: None,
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
    ctx.collect_top_level_fn_decls(&hir.root_stmts);
    ctx.infer_root_stmt_list(&hir.root_stmts, &mut env);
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

    let cjs_exports = CjsExports {
        default_ty: ctx.cjs_default_export,
        default_binding: ctx.cjs_default_export_binding,
        named_tys: ctx.cjs_named_exports,
        named_bindings: ctx.cjs_named_export_bindings,
    };
    let mut arena = ExportArena::default();
    let exports = collect_unit_exports(
        hir,
        &env,
        &ctx.expr_types,
        &ctx.store,
        ctx.default_export_ty,
        &cjs_exports,
        &mut arena,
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
        exported_nominals: arena.nominals,
        diagnostics: ctx.diagnostics,
        total_expr_count,
        dynamic_expr_count,
        unsupported_dts_count: ctx.unsupported_dts_count + unsupported_dts_expr_count,
        call_throws: ctx.call_throws,
        call_rejects: ctx.call_rejects,
        throw_messages: ctx.throw_messages,
        flow_events: ctx.flow_events,
    }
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

    pub(super) fn trace_event(
        &mut self,
        binding: Option<BindingId>,
        expr: Option<ExprId>,
        kind: FlowEventKind,
        ty: TypeId,
    ) {
        if !self.options.trace_flow {
            return;
        }
        let binding_name = binding.map(|b| self.hir.bindings[b.0 as usize].name.clone());
        let ty_str = self.store.display(ty).into_boxed_str();
        self.flow_events.push(FlowEvent {
            binding,
            binding_name,
            expr,
            kind,
            ty: ty_str,
        });
    }

    pub(super) fn record_expr(&mut self, id: ExprId, ty: TypeId) -> TypeId {
        if let Some(slot) = self.expr_types.get_mut(id.0 as usize) {
            *slot = ty;
        }
        ty
    }

    pub(self) fn define_binding_both(&mut self, env: &mut FlowEnv, id: BindingId, ty: TypeId) {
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

    pub(self) fn assign_binding_both(&mut self, env: &mut FlowEnv, id: BindingId, ty: TypeId) {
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

    pub(super) fn unannotated_param_ty(&self) -> TypeId {
        if self.options.strict {
            TypeStore::UNKNOWN
        } else {
            TypeStore::DYNAMIC_PARAM
        }
    }

    pub(super) fn placeholder_ty(&self) -> TypeId {
        if self.options.strict {
            TypeStore::UNKNOWN
        } else {
            TypeStore::DYNAMIC_UNRESOLVED
        }
    }

    pub(super) fn normalize_value_ty(&self, id: TypeId) -> TypeId {
        if matches!(self.store.get(id), Ty::Void) {
            TypeStore::UNDEFINED
        } else {
            id
        }
    }

    pub(super) fn alloc_module_nominal(
        &mut self,
        name: impl Into<Box<str>>,
        parent: Option<NominalId>,
    ) -> NominalId {
        let idx = self.next_def_idx;
        self.next_def_idx = self.next_def_idx.saturating_add(1);
        self.store
            .new_module_nominal(self.options.file_hash, idx, name, parent)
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

    pub(self) fn predeclare_hoisted(&mut self, env: &mut FlowEnv) {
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
                    let ty = self.store.function(sig);
                    self.define_binding_both(env, b, ty);
                }
            }
            Stmt::ClassDecl(class) => {
                if let Some(b) = class.name {
                    let name = self.hir.bindings[b.0 as usize].name.clone();
                    let is_abstract = self.jsdoc_map.get(&b).is_some_and(|j| j.is_abstract);
                    let nom = self.alloc_module_nominal(name, None);
                    let inst = self.store.object_full(vec![], None, Some(nom));
                    self.store.set_nominal_instance_ty(nom, inst);
                    self.class_instances.insert(b, inst);
                    let mut ctor_sig = FnSig::simple(vec![], None, inst);
                    ctor_sig.arity = ArityMode::PlainJs;
                    ctor_sig.call_kind = FnCallKind::ClassCtor { is_abstract };
                    let ctor = self.store.callable(CallableTy {
                        call_sigs: Vec::new(),
                        ctor_sigs: vec![ctor_sig],
                        is_abstract_ctor: is_abstract,
                        static_props: Vec::new(),
                        prototype_ty: Some(inst),
                        nominal: Some(nom),
                        open: !self.options.strict,
                    });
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
            self.placeholder_ty()
        };
        let mut sig = FnSig::simple(params, rest_param, ret);
        sig.arity = if jsdoc.is_some_and(|j| !j.params.is_empty()) {
            ArityMode::Declared
        } else {
            ArityMode::PlainJs
        };
        sig.call_kind = if func.is_arrow || func.is_async {
            FnCallKind::NonConstructible
        } else {
            FnCallKind::Function
        };
        sig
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
