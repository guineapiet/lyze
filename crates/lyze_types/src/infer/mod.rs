mod call;
mod expr;
mod func;
mod narrow;
mod stmt;

use std::collections::{BTreeMap, HashMap, HashSet};

use lyze_hir::{
    AssignTarget, BindingId, Expr, ExprId, FunctionData, HirUnit, JsDocInfo, Pattern, Stmt,
    TypeExpr,
};

use crate::builtins::{Builtins, EnvKind, populate_builtins};
use crate::ty::{ExportedTy, FnSig, ParamTy, Ty, TypeId, TypeStore, export_ty, import_ty};
use crate::type_expr::eval_type_expr;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum TypeDiagCode {
    PropertyNotFound,
    NotCallable,
    WrongArity,
    TypeMismatch,
    NullableAccess,
    FloatingPromise,
    ImpossibleComparison,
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
        }
    }

    pub const fn is_warning(self) -> bool {
        matches!(self, Self::FloatingPromise | Self::ImpossibleComparison)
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
    pub top_level_types: Vec<(Box<str>, ExportedTy)>,
    pub exports: Vec<(Box<str>, ExportedTy)>,
    pub diagnostics: Vec<TypeDiagnostic>,
    pub total_expr_count: u32,
    pub dynamic_expr_count: u32,
    pub unsupported_dts_count: u32,
}

#[derive(Clone, Debug)]
pub(super) struct FlowEnv {
    pub(super) bindings: Vec<TypeId>,
    pub(super) member_narrowings: HashMap<(BindingId, Box<str>), TypeId>,
    pub(super) terminated: bool,
}

impl FlowEnv {
    pub(super) fn new(binding_count: usize, init: TypeId) -> Self {
        Self {
            bindings: vec![init; binding_count],
            member_narrowings: HashMap::new(),
            terminated: false,
        }
    }

    pub(super) fn get_binding(&self, id: BindingId) -> TypeId {
        self.bindings
            .get(id.0 as usize)
            .copied()
            .unwrap_or(TypeStore::UNKNOWN)
    }

    pub(super) fn set_binding(&mut self, id: BindingId, ty: TypeId) {
        if let Some(slot) = self.bindings.get_mut(id.0 as usize) {
            *slot = ty;
        }
        self.member_narrowings.retain(|(b, _), _| *b != id);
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
        let len = self.bindings.len().min(other.bindings.len());
        let mut bindings = Vec::with_capacity(len);
        for i in 0..len {
            let a = self.bindings[i];
            let b = other.bindings[i];
            bindings.push(if a == b { a } else { store.union([a, b]) });
        }
        let mut member_narrowings = HashMap::new();
        for (k, &va) in &self.member_narrowings {
            if let Some(&vb) = other.member_narrowings.get(k) {
                let joined = if va == vb { va } else { store.union([va, vb]) };
                member_narrowings.insert(k.clone(), joined);
            }
        }
        FlowEnv {
            bindings,
            member_narrowings,
            terminated: self.terminated && other.terminated,
        }
    }

    pub(super) fn join_ignoring_terminated(
        &self,
        other: &FlowEnv,
        store: &mut TypeStore,
    ) -> FlowEnv {
        let len = self.bindings.len().min(other.bindings.len());
        let mut bindings = Vec::with_capacity(len);
        for i in 0..len {
            let a = self.bindings[i];
            let b = other.bindings[i];
            bindings.push(if a == b { a } else { store.union([a, b]) });
        }
        let mut member_narrowings = HashMap::new();
        for (k, &va) in &self.member_narrowings {
            if let Some(&vb) = other.member_narrowings.get(k) {
                let joined = if va == vb { va } else { store.union([va, vb]) };
                member_narrowings.insert(k.clone(), joined);
            }
        }
        FlowEnv {
            bindings,
            member_narrowings,
            terminated: false,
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

    let mut ctx = InferCtx {
        hir,
        options,
        store,
        builtins,
        globals,
        expr_types: vec![TypeStore::UNKNOWN; expr_len],
        base_binding_types: vec![TypeStore::UNKNOWN; bind_len],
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

    for i in 0..bind_len {
        if ctx.base_binding_types[i] == TypeStore::UNKNOWN {
            ctx.base_binding_types[i] = env.bindings[i];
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
        top_level_types,
        exports,
        diagnostics: ctx.diagnostics,
        total_expr_count,
        dynamic_expr_count,
        unsupported_dts_count: ctx.unsupported_dts_count + unsupported_dts_expr_count,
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
            Expr::Update { target: Some(b) } => {
                reassigned.insert(*b);
            }
            _ => {}
        }
    }
    reassigned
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
        if let Some(slot) = self.base_binding_types.get_mut(id.0 as usize) {
            *slot = ty;
        }
    }

    pub(super) fn assign_binding_both(&mut self, env: &mut FlowEnv, id: BindingId, ty: TypeId) {
        env.set_binding(id, ty);
        if let Some(slot) = self.base_binding_types.get_mut(id.0 as usize) {
            if *slot == TypeStore::UNKNOWN {
                *slot = ty;
            } else if *slot != ty {
                *slot = self.store.union([*slot, ty]);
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
                    let ctor = self.store.intern(Ty::Function(FnSig {
                        params: vec![],
                        rest_param: None,
                        ret: inst,
                    }));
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
        FnSig {
            params,
            rest_param,
            ret,
        }
    }
}
