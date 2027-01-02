mod bindings;
mod call;
mod certified;
mod class;
mod diag;
mod dom;
mod dom_selector;
mod exports;
mod expr;
mod flow;
mod func;
mod func_params;
mod func_summary;
mod heap_ops;
mod lifecycle;
mod narrow;
mod proof_cert;
mod stmt;
mod summary_assign;

use std::collections::{BTreeMap, HashMap};

use rustc_hash::{FxHashMap, FxHashSet};

use lyze_hir::{BindingId, ExprId, HirUnit, JsDocInfo, TypeExpr};

use crate::builtins::{Builtins, EnvKind, populate_builtins};
use crate::summary::{CallThrowInfo, ExportedFnSummary, HeapDelta};
use crate::trace::{FlowEvent, FlowEventKind};
use crate::ty::{
    ExportArena, ExportedNominalDef, ExportedTy, NominalId, Ty, TypeId, TypeStore, export_ty,
    import_nominal_arena, import_ty,
};
use crate::type_expr::{TypeDefEntry, TypeDefMap, eval_type_expr_full};
use exports::{
    CjsExports, collect_loop_thresholds, collect_reassigned_bindings, collect_unit_exports,
    contains_unsupported_dts, merge_props_onto_type,
};
use flow::{FlowEnv, StoredPredicate};
use lifecycle::{BindingState, HeapMutLogEntry, LifecycleFrame, WriteLogEntry};

pub use diag::{TypeDiagCode, TypeDiagnostic};
pub use proof_cert::{
    CaptureCertificate, EscapeHatchKind, EscapeHatchRecord, LoopCertificate, SummaryCertificate,
    TryCatchCertificate, UnitProofCertificate,
};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HtmlDomContext {
    pub element_ids: Vec<(Box<str>, Box<str>, u32)>,
    pub dom_elements: Vec<lyze_hir::HtmlDomElement>,
    pub script_index: u32,
    pub is_module_or_defer: bool,
    pub has_later_scripts: bool,
}

#[derive(Clone, Debug)]
pub struct InferOptions {
    pub strict: bool,
    pub strict_null: bool,
    pub strict_throws: bool,
    pub certified: bool,
    pub emit_proof_cert: bool,
    pub env: EnvKind,
    pub file_hash: u64,
    pub external_globals: Vec<(Box<str>, ExportedTy)>,
    pub window_globals: Vec<(Box<str>, ExportedTy)>,
    pub imported_nominals: Vec<std::sync::Arc<ExportedNominalDef>>,
    pub imported_types: Vec<(BindingId, ExportedTy)>,
    pub imported_regexes: Vec<(BindingId, Box<str>, Box<str>)>,
    pub cjs_requires: Vec<(Box<str>, ExportedTy)>,
    pub jsdoc_imports: Vec<(Box<str>, Option<Box<str>>, ExportedTy)>,
    pub html_dom: Option<HtmlDomContext>,
    pub trace_flow: bool,
    pub interface_only: bool,
    pub export_top_level: bool,
    pub export_module: bool,
}

impl InferOptions {
    pub fn strict_null(&self) -> bool {
        self.strict || self.strict_null
    }
}

impl Default for InferOptions {
    fn default() -> Self {
        Self {
            strict: false,
            strict_null: false,
            strict_throws: false,
            certified: false,
            emit_proof_cert: false,
            env: EnvKind::Browser,
            file_hash: 0,
            external_globals: Vec::new(),
            window_globals: Vec::new(),
            imported_nominals: Vec::new(),
            imported_types: Vec::new(),
            imported_regexes: Vec::new(),
            cjs_requires: Vec::new(),
            jsdoc_imports: Vec::new(),
            html_dom: None,
            trace_flow: false,
            interface_only: false,
            export_top_level: true,
            export_module: true,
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
    pub window_globals: Vec<(Box<str>, ExportedTy)>,
    pub exports: Vec<(Box<str>, ExportedTy)>,
    pub exported_nominals: Vec<std::sync::Arc<ExportedNominalDef>>,
    pub exported_regexes: Vec<(Box<str>, Box<str>, Box<str>)>,
    pub diagnostics: Vec<TypeDiagnostic>,
    pub total_expr_count: u32,
    pub dynamic_expr_count: u32,
    pub unsupported_dts_count: u32,
    pub call_throws: HashMap<ExprId, CallThrowInfo>,
    pub call_rejects: HashMap<ExprId, Vec<Box<str>>>,
    pub throw_messages: HashMap<Box<str>, Box<str>>,
    pub flow_events: Vec<FlowEvent>,
    pub proof_cert: Option<UnitProofCertificate>,
}

const MAX_LIFECYCLE_LITERALS: usize = 4;

type MethodThisWritesMap = FxHashMap<Box<str>, Option<FxHashSet<Box<str>>>>;

pub(super) type ClassMethodJsDocs = (Vec<Box<str>>, Vec<(Box<str>, lyze_hir::JsDocInfo)>);

pub(super) struct InferCtx<'a> {
    pub(super) hir: &'a HirUnit,
    pub(super) options: &'a InferOptions,
    pub(super) store: TypeStore,
    pub(super) builtins: Builtins,
    pub(super) globals: HashMap<Box<str>, TypeId>,
    pub(super) expr_types: Vec<TypeId>,
    pub(super) base_binding_types: Vec<TypeId>,
    pub(super) init_binding_types: Vec<TypeId>,
    pub(super) class_instances: FxHashMap<BindingId, TypeId>,
    pub(super) class_ctors: FxHashMap<BindingId, TypeId>,
    pub(super) lexical_types: FxHashMap<Box<str>, TypeId>,
    pub(super) diagnostics: Vec<TypeDiagnostic>,
    pub(super) suppress_diagnostics: bool,
    pub(super) return_stack: Vec<Vec<TypeId>>,
    pub(super) return_expected_stack: Vec<Option<TypeId>>,
    pub(super) yield_expected_stack: Vec<Option<TypeId>>,
    pub(super) yielded_stack: Vec<Vec<TypeId>>,
    pub(super) in_generator_fn: bool,
    pub(super) this_stack: Vec<TypeId>,
    pub(self) loop_break_envs: Vec<Vec<FlowEnv>>,
    pub(self) labeled_break_envs: FxHashMap<Box<str>, Vec<FlowEnv>>,
    pub(super) empty_arr_bindings: FxHashMap<BindingId, Vec<TypeId>>,
    pub(super) empty_arr_fields: FxHashSet<(crate::ty::NominalId, Box<str>)>,
    pub(super) empty_arr_obj_props: FxHashSet<(BindingId, Box<str>)>,
    pub(super) oob_undef_bindings: FxHashSet<BindingId>,
    pub(super) binding_regex: FxHashMap<BindingId, (Box<str>, Box<str>)>,
    pub(super) seeded_imports: FxHashSet<BindingId>,
    pub(super) reassigned_bindings: FxHashSet<BindingId>,
    pub(super) default_export_ty: Option<TypeId>,
    pub(super) cjs_default_export: Option<TypeId>,
    pub(super) cjs_default_export_binding: Option<BindingId>,
    pub(super) cjs_named_exports: FxHashMap<Box<str>, TypeId>,
    pub(super) cjs_named_export_bindings: FxHashMap<Box<str>, BindingId>,
    pub(super) cjs_requires: FxHashMap<Box<str>, ExportedTy>,
    pub(super) typedefs: TypeDefMap,
    pub(super) jsdoc_map: FxHashMap<BindingId, &'a JsDocInfo>,
    pub(super) annotated_var_types: FxHashMap<BindingId, TypeId>,
    pub(super) expr_jsdoc: FxHashMap<ExprId, &'a JsDocInfo>,
    pub(super) current_class_nominal: Vec<crate::ty::NominalId>,
    pub(super) method_mutated_this_fields_stack: Vec<MethodThisWritesMap>,
    pub(super) super_parent_stack: Vec<Option<crate::ty::NominalId>>,
    pub(super) super_ctor_stack: Vec<Option<TypeId>>,
    pub(super) fn_ctor_bindings: FxHashSet<BindingId>,
    pub(super) next_def_idx: u32,
    pub(super) unsupported_dts_count: u32,
    pub(super) next_symbol_id: u32,
    pub(super) loop_thresholds: Vec<f64>,
    pub(super) fn_summaries: FxHashMap<BindingId, Option<std::sync::Arc<ExportedFnSummary>>>,
    pub(super) external_fn_summaries: FxHashSet<BindingId>,
    pub(super) call_throws: HashMap<ExprId, CallThrowInfo>,
    pub(super) call_rejects: HashMap<ExprId, Vec<Box<str>>>,
    pub(super) expr_rejects: FxHashMap<ExprId, Vec<TypeId>>,
    pub(super) binding_rejects: FxHashMap<BindingId, Vec<TypeId>>,
    pub(super) throw_messages: HashMap<Box<str>, Box<str>>,
    pub(super) throws_stack: Vec<(Vec<TypeId>, bool)>,
    pub(super) declared_throws_stack: Vec<Vec<TypeId>>,
    pub(super) local_type_stack: Vec<FxHashMap<Box<str>, TypeId>>,
    pub(super) template_bounds_stack: Vec<Vec<(u8, Option<TypeId>)>>,
    pub(super) class_method_jsdocs: FxHashMap<crate::ty::NominalId, ClassMethodJsDocs>,
    pub(super) in_expected_throw: bool,
    pub(super) in_try_catch_depth: u32,
    pub(super) in_entrypoint_callback: bool,
    pub(super) in_async_fn: bool,
    pub(super) write_log: Vec<WriteLogEntry>,
    pub(super) heap_mut_log: Vec<HeapMutLogEntry>,
    pub(super) lifecycle_frames: Vec<LifecycleFrame>,
    pub(super) active_loop_vars: Vec<(BindingId, bool)>,
    pub(super) in_for_let_update: bool,
    pub(super) pending_expr_fact: Option<(ExprId, crate::heap::HeapFact)>,
    pub(super) pending_arm_deltas:
        FxHashMap<ExprId, (crate::heap::AllocId, Vec<(TypeId, HeapDelta)>)>,
    pub(super) class_init_fields: FxHashMap<BindingId, BTreeMap<Box<str>, TypeId>>,
    pub(super) class_param_truthy_non_null_fields: FxHashMap<BindingId, Vec<(u8, Box<str>)>>,
    pub(super) in_fn_depth: u32,
    pub(super) branch_depth: u32,
    pub(super) cond_eval_depth: u32,
    pub(super) probe_eval_depth: u32,
    pub(super) param_demand_stack: Vec<func::ParamDemandFrame>,
    pub(super) chain_demand_stack: Vec<func::ChainDemandFrame>,
    pub(super) inferred_fn_tys: FxHashMap<BindingId, TypeId>,
    pub(super) in_setup_fn_stack: FxHashSet<BindingId>,
    pub(super) setup_call_depth: u8,
    pub(super) binding_states: FxHashMap<BindingId, BindingState>,
    pub(super) promoted_bindings: FxHashSet<BindingId>,
    pub(super) explicit_nullish_writes: FxHashSet<BindingId>,
    pub(super) flow_events: Vec<FlowEvent>,
    pub(super) proof_cert: Option<UnitProofCertificate>,
    pub(super) current_narrow_cond: Option<(Option<ExprId>, Box<str>)>,
    pub(super) prefer_open_dom_collision: bool,
    pub(super) poly_tp_offset: u8,
    pub(super) provisional_outer_param_tps: FxHashMap<BindingId, u8>,
    pub(super) unpopulated_map_probe_allocs: FxHashSet<crate::heap::AllocId>,
    pub(super) unannotated_arr_lit_bindings: FxHashSet<BindingId>,
    pub(super) expr_html_dom_matches: FxHashMap<ExprId, Vec<u32>>,
    pub(super) binding_html_dom_matches: FxHashMap<BindingId, Vec<u32>>,
    pub(in crate::infer) local_fn_call_args: FxHashMap<BindingId, Vec<lifecycle::LocalFnCallSite>>,
    pub(super) specialized_local_fns: FxHashSet<BindingId>,
}

pub fn infer_unit(hir: &HirUnit, options: &InferOptions) -> UnitInferenceResult {
    let mut store = TypeStore::new();
    store.set_strict_mode(options.strict_null());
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

    let typedefs: TypeDefMap = hir
        .typedefs
        .iter()
        .map(|td| {
            (
                td.name.clone(),
                TypeDefEntry {
                    ty: td.ty.clone(),
                    templates: td.templates.clone(),
                },
            )
        })
        .collect();
    let jsdoc_map: FxHashMap<BindingId, &JsDocInfo> = hir
        .binding_jsdoc
        .iter()
        .map(|(b, info)| (*b, info))
        .collect();
    let expr_jsdoc: FxHashMap<ExprId, &JsDocInfo> =
        hir.expr_jsdoc.iter().map(|(e, info)| (*e, info)).collect();

    let reassigned_bindings = collect_reassigned_bindings(hir);
    let loop_thresholds = collect_loop_thresholds(hir);

    let has_dom_value_usage = hir.references.iter().any(|r| {
        r.resolved.is_none()
            && matches!(
                r.name.as_ref(),
                "document"
                    | "window"
                    | "HTMLElement"
                    | "Element"
                    | "Node"
                    | "SVGElement"
                    | "Document"
                    | "Window"
                    | "customElements"
                    | "MutationObserver"
                    | "TreeWalker"
                    | "NodeIterator"
                    | "Range"
                    | "Selection"
            )
    });
    let prefer_open_dom_collision =
        hir.is_module && options.html_dom.is_none() && !has_dom_value_usage;

    let mut ctx = InferCtx {
        hir,
        options,
        store,
        builtins,
        globals,
        expr_types: vec![TypeStore::UNKNOWN; expr_len],
        base_binding_types: vec![TypeStore::UNKNOWN; bind_len],
        init_binding_types: vec![TypeStore::UNKNOWN; bind_len],
        class_instances: FxHashMap::default(),
        class_ctors: FxHashMap::default(),
        lexical_types: FxHashMap::default(),
        diagnostics: Vec::new(),
        suppress_diagnostics: options.interface_only,
        return_stack: Vec::new(),
        return_expected_stack: Vec::new(),
        yield_expected_stack: Vec::new(),
        yielded_stack: Vec::new(),
        in_generator_fn: false,
        this_stack: Vec::new(),
        loop_break_envs: Vec::new(),
        labeled_break_envs: FxHashMap::default(),
        empty_arr_bindings: FxHashMap::default(),
        empty_arr_fields: FxHashSet::default(),
        empty_arr_obj_props: FxHashSet::default(),
        oob_undef_bindings: FxHashSet::default(),
        binding_regex: FxHashMap::default(),
        seeded_imports: FxHashSet::default(),
        reassigned_bindings,
        default_export_ty: None,
        cjs_default_export: None,
        cjs_default_export_binding: None,
        cjs_named_exports: FxHashMap::default(),
        cjs_named_export_bindings: FxHashMap::default(),
        cjs_requires: options.cjs_requires.iter().cloned().collect(),
        typedefs,
        jsdoc_map,
        annotated_var_types: FxHashMap::default(),
        expr_jsdoc,
        current_class_nominal: Vec::new(),
        method_mutated_this_fields_stack: Vec::new(),
        super_parent_stack: Vec::new(),
        super_ctor_stack: Vec::new(),
        fn_ctor_bindings: FxHashSet::default(),
        next_def_idx: 0,
        unsupported_dts_count: 0,
        next_symbol_id: 1,
        loop_thresholds,
        fn_summaries: FxHashMap::default(),
        external_fn_summaries: FxHashSet::default(),
        call_throws: HashMap::new(),
        call_rejects: HashMap::new(),
        expr_rejects: FxHashMap::default(),
        binding_rejects: FxHashMap::default(),
        throw_messages: HashMap::new(),
        throws_stack: Vec::new(),
        declared_throws_stack: Vec::new(),
        local_type_stack: Vec::new(),
        template_bounds_stack: Vec::new(),
        class_method_jsdocs: FxHashMap::default(),
        in_expected_throw: false,
        in_try_catch_depth: 0,
        in_entrypoint_callback: false,
        in_async_fn: false,
        write_log: Vec::new(),
        heap_mut_log: Vec::new(),
        lifecycle_frames: vec![LifecycleFrame {
            is_module_root: true,
            ..LifecycleFrame::default()
        }],
        active_loop_vars: Vec::new(),
        in_for_let_update: false,
        pending_expr_fact: None,
        pending_arm_deltas: FxHashMap::default(),
        class_init_fields: FxHashMap::default(),
        class_param_truthy_non_null_fields: FxHashMap::default(),
        in_fn_depth: 0,
        branch_depth: 0,
        cond_eval_depth: 0,
        probe_eval_depth: 0,
        param_demand_stack: Vec::new(),
        chain_demand_stack: Vec::new(),
        inferred_fn_tys: FxHashMap::default(),
        in_setup_fn_stack: FxHashSet::default(),
        setup_call_depth: 0,
        binding_states: FxHashMap::default(),
        promoted_bindings: FxHashSet::default(),
        explicit_nullish_writes: FxHashSet::default(),
        flow_events: Vec::new(),
        proof_cert: (options.emit_proof_cert || options.certified)
            .then(UnitProofCertificate::default),
        current_narrow_cond: None,
        prefer_open_dom_collision,
        poly_tp_offset: 0,
        provisional_outer_param_tps: FxHashMap::default(),
        unpopulated_map_probe_allocs: FxHashSet::default(),
        unannotated_arr_lit_bindings: FxHashSet::default(),
        expr_html_dom_matches: FxHashMap::default(),
        binding_html_dom_matches: FxHashMap::default(),
        local_fn_call_args: FxHashMap::default(),
        specialized_local_fns: FxHashSet::default(),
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
        ctx.record_callable_binding_summary(*binding_id, ty);
        ctx.seeded_imports.insert(*binding_id);
        ctx.external_fn_summaries.insert(*binding_id);
    }
    for (binding_id, pattern, flags) in &options.imported_regexes {
        ctx.binding_regex
            .insert(*binding_id, (pattern.clone(), flags.clone()));
    }

    if !options.window_globals.is_empty() {
        for win_name in ["window", "globalThis", "self"] {
            if let Some(&base_ty) = ctx.globals.get(win_name) {
                let mut extra_props = Vec::new();
                for (name, exp_ty) in &options.window_globals {
                    let ty = import_ty(&mut ctx.store, exp_ty);
                    extra_props.push(crate::ty::PropTy {
                        name: name.clone(),
                        ty,
                        optional: false,
                        readonly: false,
                        visibility: crate::ty::PropVisibility::Public,
                    });
                }
                let merged = merge_props_onto_type(&mut ctx.store, base_ty, extra_props);
                ctx.globals.insert(win_name.into(), merged);
            }
        }
    }

    ctx.check_certified_unit_envelope();
    ctx.predeclare_hoisted(&mut env);
    ctx.infer_root_stmt_list(&hir.root_stmts, &mut env);
    ctx.drain_lifecycle_frame(Some(&mut env));

    for i in 0..bind_len {
        if ctx.base_binding_types[i] == TypeStore::UNKNOWN {
            ctx.base_binding_types[i] = env.bindings[i];
        }
        if ctx.init_binding_types[i] == TypeStore::UNKNOWN {
            ctx.init_binding_types[i] = ctx.base_binding_types[i];
        }
    }

    let top_level_types = if options.export_top_level {
        let mut out = Vec::with_capacity(hir.top_level_decls.len());
        for decl in &hir.top_level_decls {
            let ty = env.get_binding(decl.binding);
            let exp = export_ty(&ctx.store, ty);
            out.push((decl.name.clone(), exp));
        }
        out
    } else {
        Vec::new()
    };

    let window_globals = if options.export_top_level {
        exports::collect_window_globals(hir, &ctx.store, &ctx.expr_types)
    } else {
        Vec::new()
    };

    let (exports, exported_nominals, exported_regexes) = if options.export_module {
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
        let exported_regexes = exports::collect_regex_exports(hir, &ctx.binding_regex);
        (exports, arena.nominals, exported_regexes)
    } else {
        (Vec::new(), Vec::new(), Vec::new())
    };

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
        window_globals,
        exports,
        exported_nominals,
        exported_regexes,
        diagnostics: ctx.diagnostics,
        total_expr_count,
        dynamic_expr_count,
        unsupported_dts_count: ctx.unsupported_dts_count + unsupported_dts_expr_count,
        call_throws: ctx.call_throws,
        call_rejects: ctx.call_rejects,
        throw_messages: ctx.throw_messages,
        flow_events: ctx.flow_events,
        proof_cert: ctx.proof_cert,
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
        if self
            .diagnostics
            .iter()
            .any(|d| d.code == code && d.expr == expr && d.message == message)
        {
            return;
        }
        self.diagnostics.push(TypeDiagnostic {
            code,
            expr,
            binding: None,
            message,
            help,
        });
    }

    pub(super) fn emit_binding(
        &mut self,
        code: TypeDiagCode,
        binding: BindingId,
        expr: ExprId,
        message: String,
        help: Option<String>,
    ) {
        if self.suppress_diagnostics {
            return;
        }
        self.diagnostics.push(TypeDiagnostic {
            code,
            expr,
            binding: Some(binding),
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
        if !self.options.trace_flow || self.suppress_diagnostics {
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

    pub(super) fn format_nullable_access(&self, subject: &str, ty: TypeId) -> String {
        let full = self.store.display(ty);
        if full.len() > 60
            && let Ty::Union(members) = self.store.get(ty)
        {
            let has_null = members
                .iter()
                .any(|&m| matches!(self.store.get(m), Ty::Null));
            let has_undef = members
                .iter()
                .any(|&m| matches!(self.store.get(m), Ty::Undefined));
            return match (has_null, has_undef) {
                (true, true) => format!("{subject} is possibly `null` or `undefined`"),
                (true, false) => format!("{subject} is possibly `null`"),
                (false, true) => format!("{subject} is possibly `undefined`"),
                (false, false) => format!("{subject} is possibly `{full}`"),
            };
        }
        format!("{subject} is possibly `{full}`")
    }

    pub(super) fn record_expr(&mut self, id: ExprId, ty: TypeId) -> TypeId {
        if let Some(slot) = self.expr_types.get_mut(id.0 as usize) {
            *slot = ty;
        }
        ty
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

    pub(super) fn push_template_scope(&mut self, templates: &[Box<str>]) {
        if templates.is_empty() {
            return;
        }
        let mut map = FxHashMap::default();
        for (idx, name) in templates.iter().enumerate() {
            let tp = self.store.intern(Ty::TypeParam(idx as u8));
            map.insert(name.clone(), tp);
        }
        self.local_type_stack.push(map);
    }

    pub(super) fn push_template_scope_with_defs(
        &mut self,
        templates: &[Box<str>],
        defs: &[lyze_hir::JsDocTemplateDecl],
    ) {
        let saved: Vec<(u8, Option<TypeId>)> = (0..templates.len())
            .map(|idx| (idx as u8, self.store.type_param_bound(idx as u8)))
            .collect();
        self.template_bounds_stack.push(saved);
        self.push_template_scope(templates);
        for (idx, def) in defs.iter().enumerate() {
            if let Some(constraint) = &def.constraint {
                let bound = self.eval_type(constraint);
                if !matches!(
                    self.store.get(bound),
                    Ty::Unknown | Ty::Any | Ty::Dynamic(_)
                ) {
                    self.store.set_type_param_bound(idx as u8, bound);
                }
            }
        }
    }

    pub(super) fn pop_template_scope(&mut self, templates: &[Box<str>]) {
        if let Some(saved) = self.template_bounds_stack.pop() {
            for (idx, prev) in saved {
                if let Some(bound) = prev {
                    self.store.set_type_param_bound(idx, bound);
                } else {
                    self.store.remove_type_param_bound(idx);
                }
            }
        } else {
            for idx in 0..templates.len() {
                self.store.remove_type_param_bound(idx as u8);
            }
        }
        if !templates.is_empty() {
            self.local_type_stack.pop();
        }
    }

    pub(super) fn eval_type(&mut self, expr: &TypeExpr) -> TypeId {
        let this_nom = self.current_class_nominal.last().copied();
        if self.local_type_stack.is_empty() && this_nom.is_none() {
            return eval_type_expr_full(
                &mut self.store,
                expr,
                &self.typedefs,
                &self.builtins,
                Some(&self.lexical_types),
                Some(&self.options.jsdoc_imports),
                self.prefer_open_dom_collision,
                0,
                &mut self.unsupported_dts_count,
            );
        }
        let mut merged = self.lexical_types.clone();
        if let Some(nom) = this_nom {
            let thin_this =
                self.store
                    .object_with_init(Vec::new(), None, None, Some(nom), Vec::new(), true);
            merged.insert("this".into(), thin_this);
        }
        for frame in &self.local_type_stack {
            for (k, &v) in frame {
                merged.insert(k.clone(), v);
            }
        }
        eval_type_expr_full(
            &mut self.store,
            expr,
            &self.typedefs,
            &self.builtins,
            Some(&merged),
            Some(&self.options.jsdoc_imports),
            self.prefer_open_dom_collision,
            0,
            &mut self.unsupported_dts_count,
        )
    }

    pub(super) fn is_declared_thrown(&self, err_ty: TypeId) -> bool {
        self.declared_throws_stack.iter().any(|frame| {
            frame
                .iter()
                .any(|&decl| self.store.is_assignable(err_ty, decl))
        })
    }

    pub(super) fn filter_undeclared_throws(&self, throws: &[TypeId]) -> Vec<TypeId> {
        throws
            .iter()
            .copied()
            .filter(|&t| !self.is_declared_thrown(t))
            .collect()
    }
}
