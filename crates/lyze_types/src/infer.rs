use std::collections::{BTreeMap, HashMap, HashSet};

use lyze_hir::{
    ArrayItem, AssignOp, AssignTarget, BinaryOp, BindingId, BindingKind, ClassData, Expr, ExprId,
    FunctionData, HirUnit, JsDocInfo, LogicalOp, ObjectProp, Pattern, Stmt, StmtId, TypeExpr,
    UnaryOp,
};

use crate::builtins::{Builtins, EnvKind, lookup_member_on_type, populate_builtins};
use crate::ty::{ExportedTy, FnSig, ParamTy, PropTy, Ty, TypeId, TypeStore, export_ty, import_ty};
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
struct FlowEnv {
    bindings: Vec<TypeId>,
    member_narrowings: HashMap<(BindingId, Box<str>), TypeId>,
    terminated: bool,
}

impl FlowEnv {
    fn new(binding_count: usize, init: TypeId) -> Self {
        Self {
            bindings: vec![init; binding_count],
            member_narrowings: HashMap::new(),
            terminated: false,
        }
    }

    fn get_binding(&self, id: BindingId) -> TypeId {
        self.bindings
            .get(id.0 as usize)
            .copied()
            .unwrap_or(TypeStore::UNKNOWN)
    }

    fn set_binding(&mut self, id: BindingId, ty: TypeId) {
        if let Some(slot) = self.bindings.get_mut(id.0 as usize) {
            *slot = ty;
        }
        self.member_narrowings.retain(|(b, _), _| *b != id);
    }

    fn narrow_binding(&mut self, id: BindingId, ty: TypeId) {
        if let Some(slot) = self.bindings.get_mut(id.0 as usize) {
            *slot = ty;
        }
    }

    fn narrow_member(&mut self, id: BindingId, prop: Box<str>, ty: TypeId) {
        self.member_narrowings.insert((id, prop), ty);
    }

    fn get_member(&self, id: BindingId, prop: &str) -> Option<TypeId> {
        self.member_narrowings
            .iter()
            .find(|((b, p), _)| *b == id && &**p == prop)
            .map(|(_, &ty)| ty)
    }

    fn join(&self, other: &FlowEnv, store: &mut TypeStore) -> FlowEnv {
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
}

const VALID_TYPEOF_STRINGS: &[&str] = &[
    "string",
    "number",
    "boolean",
    "bigint",
    "symbol",
    "undefined",
    "object",
    "function",
];

struct InferCtx<'a> {
    hir: &'a HirUnit,
    options: &'a InferOptions,
    store: TypeStore,
    builtins: Builtins,
    globals: HashMap<Box<str>, TypeId>,
    expr_types: Vec<TypeId>,
    base_binding_types: Vec<TypeId>,
    class_instances: HashMap<BindingId, TypeId>,
    class_ctors: HashMap<BindingId, TypeId>,
    diagnostics: Vec<TypeDiagnostic>,
    return_stack: Vec<Vec<TypeId>>,
    return_expected_stack: Vec<Option<TypeId>>,
    this_stack: Vec<TypeId>,
    empty_obj_bindings: HashMap<BindingId, BTreeMap<Box<str>, TypeId>>,
    empty_arr_bindings: HashMap<BindingId, Vec<TypeId>>,
    seeded_imports: HashSet<BindingId>,
    default_export_ty: Option<TypeId>,
    typedefs: HashMap<Box<str>, TypeExpr>,
    jsdoc_map: HashMap<BindingId, &'a JsDocInfo>,
    unsupported_dts_count: u32,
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
        return_stack: Vec::new(),
        return_expected_stack: Vec::new(),
        this_stack: Vec::new(),
        empty_obj_bindings: HashMap::new(),
        empty_arr_bindings: HashMap::new(),
        seeded_imports: HashSet::new(),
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
        ctx.set_binding_both(&mut env, *binding_id, ty);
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
    for &ty in &ctx.expr_types {
        total_expr_count += 1;
        if ctx.store.is_dynamic(ty) {
            dynamic_expr_count += 1;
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
        unsupported_dts_count: ctx.unsupported_dts_count,
    }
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
        Pattern::Object(props) => {
            for (_, sub, _) in props {
                collect_pattern_exports(hir, sub, env, store, out);
            }
        }
        Pattern::Array(items) => {
            for (sub_opt, _) in items {
                if let Some(sub) = sub_opt {
                    collect_pattern_exports(hir, sub, env, store, out);
                }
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
    fn emit(&mut self, code: TypeDiagCode, expr: ExprId, message: String, help: Option<String>) {
        if self.hir.has_syntax_errors {
            return;
        }
        self.diagnostics.push(TypeDiagnostic {
            code,
            expr,
            message,
            help,
        });
    }

    fn record_expr(&mut self, id: ExprId, ty: TypeId) -> TypeId {
        if let Some(slot) = self.expr_types.get_mut(id.0 as usize) {
            *slot = ty;
        }
        ty
    }

    fn set_binding_both(&mut self, env: &mut FlowEnv, id: BindingId, ty: TypeId) {
        env.set_binding(id, ty);
        if let Some(slot) = self.base_binding_types.get_mut(id.0 as usize) {
            *slot = ty;
        }
    }

    fn unannotated_param_ty(&self) -> TypeId {
        if self.options.strict {
            TypeStore::UNKNOWN
        } else {
            TypeStore::DYNAMIC_PARAM
        }
    }

    fn predeclare_hoisted(&mut self, env: &mut FlowEnv) {
        for &stmt_id in &self.hir.root_stmts {
            match &self.hir.stmts[stmt_id.0 as usize] {
                Stmt::FunctionDecl(func) => {
                    if let Some(b) = func.name {
                        let sig = self.make_placeholder_fn_sig(func);
                        let ty = self.store.intern(Ty::Function(sig));
                        self.set_binding_both(env, b, ty);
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
                        self.set_binding_both(env, b, ctor);
                    }
                }
                _ => {}
            }
        }
    }

    fn make_placeholder_fn_sig(&self, func: &FunctionData) -> FnSig {
        let mut params = Vec::new();
        let mut rest_param = None;
        for p in &func.params {
            let ty = self.unannotated_param_ty();
            if p.is_rest {
                rest_param = Some(ty);
            } else {
                let name = p
                    .binding
                    .map(|b| self.hir.bindings[b.0 as usize].name.clone())
                    .unwrap_or_else(|| "_".into());
                params.push(ParamTy {
                    name,
                    ty,
                    optional: p.default.is_some(),
                });
            }
        }
        FnSig {
            params,
            rest_param,
            ret: TypeStore::UNKNOWN,
        }
    }

    fn infer_stmt_list(&mut self, stmts: &[StmtId], env: &mut FlowEnv) {
        for &stmt_id in stmts {
            if let Stmt::FunctionDecl(func) = &self.hir.stmts[stmt_id.0 as usize]
                && let Some(b) = func.name
                && matches!(
                    self.store.get(env.get_binding(b)),
                    Ty::Unknown | Ty::Dynamic(_)
                )
            {
                let sig = self.make_placeholder_fn_sig(func);
                let ty = self.store.intern(Ty::Function(sig));
                self.set_binding_both(env, b, ty);
            }
        }
        for &stmt_id in stmts {
            if env.terminated {
                break;
            }
            self.infer_stmt(stmt_id, env);
        }
    }

    fn infer_stmt(&mut self, stmt_id: StmtId, env: &mut FlowEnv) {
        let stmt = self.hir.stmts[stmt_id.0 as usize].clone();
        match stmt {
            Stmt::Expr(expr_id) => {
                let ty = self.infer_expr(expr_id, env, None);
                if self.store.is_promise(ty) && !self.is_ignored_promise_expr(expr_id) {
                    self.emit(
                        TypeDiagCode::FloatingPromise,
                        expr_id,
                        format!(
                            "Promise of type `{}` is not awaited or handled",
                            self.store.display(ty)
                        ),
                        Some("Add `await` or attach `.catch(...)`".to_string()),
                    );
                }
            }
            Stmt::VarDecl { declarators, kind } => {
                let is_const = kind == BindingKind::Const;
                for decl in declarators {
                    let jsdoc = match &decl.pattern {
                        Pattern::Ident(b) => self.jsdoc_map.get(b).copied(),
                        _ => None,
                    };
                    let annotated_ty = jsdoc
                        .and_then(|j| j.type_ann.as_ref())
                        .map(|expr| self.eval_type(expr));

                    let init_ty = if let Some(init_expr) = decl.init {
                        if let Some(j) = jsdoc
                            && (!j.params.is_empty() || j.returns.is_some())
                            && let Expr::Function(func) =
                                self.hir.exprs[init_expr.0 as usize].clone()
                        {
                            let fn_ty = self.infer_function(&func, env, None, Some(j));
                            self.expr_types[init_expr.0 as usize] = fn_ty;
                            fn_ty
                        } else {
                            let raw = self.infer_expr(init_expr, env, None);
                            if is_const {
                                if matches!(decl.pattern, Pattern::Ident(_)) {
                                    raw
                                } else {
                                    self.store.widen_union_literals(raw)
                                }
                            } else {
                                self.store.widen_union_literals(raw)
                            }
                        }
                    } else {
                        TypeStore::UNDEFINED
                    };

                    let final_ty = if let Some(expected_ty) = annotated_ty {
                        if let Some(init_expr) = decl.init
                            && !self.store.is_assignable(init_ty, expected_ty)
                        {
                            self.emit(
                                TypeDiagCode::TypeMismatch,
                                init_expr,
                                format!(
                                    "Type `{}` is not assignable to `{}`",
                                    self.store.display(init_ty),
                                    self.store.display(expected_ty)
                                ),
                                None,
                            );
                        }
                        expected_ty
                    } else {
                        init_ty
                    };

                    if let (Pattern::Ident(b), Some(init_expr)) = (&decl.pattern, decl.init) {
                        match &self.hir.exprs[init_expr.0 as usize] {
                            Expr::Object(props) if props.is_empty() => {
                                self.empty_obj_bindings.insert(*b, BTreeMap::new());
                            }
                            Expr::Array(items) if items.is_empty() => {
                                self.empty_arr_bindings.insert(*b, Vec::new());
                            }
                            _ => {}
                        }
                    }

                    self.bind_pattern(&decl.pattern, final_ty, env, is_const);
                }
            }
            Stmt::Block(stmts) => {
                self.infer_stmt_list(&stmts, env);
            }
            Stmt::If {
                test,
                consequent,
                alternate,
            } => {
                let _ = self.infer_expr(test, env, None);
                let mut then_env = env.clone();
                let mut else_env = env.clone();
                self.apply_condition_narrowing(test, true, &mut then_env);
                self.apply_condition_narrowing(test, false, &mut else_env);

                self.infer_stmt(consequent, &mut then_env);
                if let Some(alt) = alternate {
                    self.infer_stmt(alt, &mut else_env);
                }
                *env = then_env.join(&else_env, &mut self.store);
            }
            Stmt::Switch {
                discriminant,
                cases,
            } => {
                let disc_ty = self.infer_expr(discriminant, env, None);
                let disc_target = self.extract_binding_or_member(discriminant);
                let mut branch_envs = Vec::new();
                let mut covered_lits = Vec::new();
                let mut has_default = false;

                for case in &cases {
                    let mut case_env = env.clone();
                    if let Some(test_expr) = case.test {
                        let test_ty = self.infer_expr(test_expr, &mut case_env, None);
                        if self.store.is_disjoint(disc_ty, test_ty) {
                            self.emit(
                                TypeDiagCode::ImpossibleComparison,
                                test_expr,
                                format!(
                                    "Switch case of type `{}` can never match `{}`",
                                    self.store.display(test_ty),
                                    self.store.display(disc_ty)
                                ),
                                None,
                            );
                        }
                        if let Some(target) = &disc_target {
                            self.apply_equality_narrowing(target, test_ty, true, &mut case_env);
                        }
                        covered_lits.push(test_ty);
                    } else {
                        has_default = true;
                        if let Some(target) = &disc_target {
                            for &cov in &covered_lits {
                                self.apply_equality_narrowing(target, cov, false, &mut case_env);
                            }
                        }
                    }
                    self.infer_stmt_list(&case.stmts, &mut case_env);
                    branch_envs.push(case_env);
                }

                if !branch_envs.is_empty() {
                    let mut merged = if has_default {
                        branch_envs.remove(0)
                    } else {
                        env.clone()
                    };
                    for b_env in branch_envs {
                        merged = merged.join(&b_env, &mut self.store);
                    }
                    *env = merged;
                }
            }
            Stmt::While { test, body } => {
                let mut loop_env = env.clone();
                for _ in 0..2 {
                    let _ = self.infer_expr(test, &mut loop_env, None);
                    let mut body_env = loop_env.clone();
                    self.apply_condition_narrowing(test, true, &mut body_env);
                    self.infer_stmt(body, &mut body_env);
                    let joined = loop_env.join(&body_env, &mut self.store);
                    if joined.bindings == loop_env.bindings {
                        break;
                    }
                    loop_env = joined;
                }
                self.apply_condition_narrowing(test, false, &mut loop_env);
                *env = loop_env;
            }
            Stmt::DoWhile { body, test } => {
                let mut loop_env = env.clone();
                for _ in 0..2 {
                    self.infer_stmt(body, &mut loop_env);
                    let _ = self.infer_expr(test, &mut loop_env, None);
                    let joined = env.join(&loop_env, &mut self.store);
                    if joined.bindings == loop_env.bindings {
                        break;
                    }
                    loop_env = joined;
                }
                *env = loop_env;
            }
            Stmt::For {
                init,
                test,
                update,
                body,
            } => {
                if let Some(init_stmt) = init {
                    self.infer_stmt(init_stmt, env);
                }
                let mut loop_env = env.clone();
                for _ in 0..2 {
                    if let Some(t) = test {
                        let _ = self.infer_expr(t, &mut loop_env, None);
                    }
                    let mut body_env = loop_env.clone();
                    if let Some(t) = test {
                        self.apply_condition_narrowing(t, true, &mut body_env);
                    }
                    self.infer_stmt(body, &mut body_env);
                    if let Some(u) = update {
                        let _ = self.infer_expr(u, &mut body_env, None);
                    }
                    let joined = loop_env.join(&body_env, &mut self.store);
                    if joined.bindings == loop_env.bindings {
                        break;
                    }
                    loop_env = joined;
                }
                if let Some(t) = test {
                    self.apply_condition_narrowing(t, false, &mut loop_env);
                }
                *env = loop_env;
            }
            Stmt::ForIn {
                binding,
                right,
                body,
            } => {
                let _ = self.infer_expr(right, env, None);
                if let Some(b) = binding {
                    self.set_binding_both(env, b, TypeStore::STRING);
                }
                self.infer_stmt(body, env);
            }
            Stmt::ForOf {
                binding,
                right,
                body,
                ..
            } => {
                let r_ty = self.infer_expr(right, env, None);
                let elem_ty = match self.store.get(r_ty).clone() {
                    Ty::Array(e) => e,
                    Ty::Tuple(items) => self.store.union(items),
                    Ty::String | Ty::StringLiteral(_) => TypeStore::STRING,
                    Ty::Set(v) => v,
                    Ty::Any | Ty::Dynamic(_) | Ty::Error => r_ty,
                    _ => TypeStore::UNKNOWN,
                };
                if let Some(b) = binding {
                    self.set_binding_both(env, b, elem_ty);
                }
                self.infer_stmt(body, env);
            }
            Stmt::Return(expr_opt) => {
                let ty = if let Some(expr_id) = expr_opt {
                    self.infer_expr(expr_id, env, None)
                } else {
                    TypeStore::VOID
                };
                if let Some(Some(expected)) = self.return_expected_stack.last().copied()
                    && !self.store.is_assignable(ty, expected)
                    && let Some(expr_id) = expr_opt
                {
                    self.emit(
                        TypeDiagCode::TypeMismatch,
                        expr_id,
                        format!(
                            "Type `{}` is not assignable to return type `{}`",
                            self.store.display(ty),
                            self.store.display(expected)
                        ),
                        None,
                    );
                }
                if let Some(frame) = self.return_stack.last_mut() {
                    frame.push(ty);
                }
                env.terminated = true;
            }
            Stmt::Throw(expr_id) => {
                let _ = self.infer_expr(expr_id, env, None);
                env.terminated = true;
            }
            Stmt::Break | Stmt::Continue => {
                env.terminated = true;
            }
            Stmt::Try {
                block,
                catch_param,
                catch_body,
                finally_body,
            } => {
                let mut try_env = env.clone();
                self.infer_stmt_list(&block, &mut try_env);
                if let Some(cb) = catch_body {
                    let mut catch_env = env.clone();
                    if let Some(cp) = catch_param {
                        self.set_binding_both(&mut catch_env, cp, TypeStore::UNKNOWN);
                    }
                    self.infer_stmt_list(&cb, &mut catch_env);
                    *env = try_env.join(&catch_env, &mut self.store);
                } else {
                    *env = try_env;
                }
                if let Some(fb) = finally_body {
                    self.infer_stmt_list(&fb, env);
                }
            }
            Stmt::FunctionDecl(func) => {
                let jsdoc = func.name.and_then(|b| self.jsdoc_map.get(&b).copied());
                let ty = self.infer_function(&func, env, None, jsdoc);
                if let Some(b) = func.name {
                    self.set_binding_both(env, b, ty);
                }
            }
            Stmt::ClassDecl(class) => {
                let ctor_ty = self.infer_class(&class, env);
                if let Some(b) = class.name {
                    self.set_binding_both(env, b, ctor_ty);
                }
            }
            Stmt::ImportDecl { specifiers, .. } => {
                for spec in specifiers {
                    if !self.seeded_imports.contains(&spec.local) {
                        self.set_binding_both(env, spec.local, TypeStore::DYNAMIC_PARAM);
                    }
                }
            }
            Stmt::ExportNamed { decl, .. } => {
                if let Some(d) = decl {
                    self.infer_stmt(d, env);
                }
            }
            Stmt::ExportDefault { expr, decl } => {
                if let Some(e) = expr {
                    let ty = self.infer_expr(e, env, None);
                    self.default_export_ty = Some(ty);
                }
                if let Some(d) = decl {
                    let decl_stmt = self.hir.stmts[d.0 as usize].clone();
                    match decl_stmt {
                        Stmt::FunctionDecl(func) => {
                            let jsdoc = func.name.and_then(|b| self.jsdoc_map.get(&b).copied());
                            let ty = self.infer_function(&func, env, None, jsdoc);
                            if let Some(b) = func.name {
                                self.set_binding_both(env, b, ty);
                            }
                            self.default_export_ty = Some(ty);
                        }
                        Stmt::ClassDecl(class) => {
                            let ctor_ty = self.infer_class(&class, env);
                            if let Some(b) = class.name {
                                self.set_binding_both(env, b, ctor_ty);
                            }
                            self.default_export_ty = Some(ctor_ty);
                        }
                        _ => self.infer_stmt(d, env),
                    }
                }
            }
            Stmt::ExportAll { .. } | Stmt::Empty => {}
        }
    }

    fn is_ignored_promise_expr(&self, expr_id: ExprId) -> bool {
        match &self.hir.exprs[expr_id.0 as usize] {
            Expr::Unary {
                op: UnaryOp::Void, ..
            }
            | Expr::Assign { .. } => true,
            Expr::Call { callee, .. } => matches!(
                &self.hir.exprs[callee.0 as usize],
                Expr::Member { prop, .. } if &**prop == "catch"
            ),
            _ => false,
        }
    }

    fn bind_pattern(&mut self, pattern: &Pattern, ty: TypeId, env: &mut FlowEnv, is_const: bool) {
        match pattern {
            Pattern::Ident(b) => {
                let final_ty = if is_const {
                    ty
                } else {
                    self.store.widen_union_literals(ty)
                };
                self.set_binding_both(env, *b, final_ty);
            }
            Pattern::Object(entries) => {
                for (key, sub_pat, default_expr) in entries {
                    let mut prop_ty = lookup_member_on_type(&mut self.store, ty, key)
                        .unwrap_or(TypeStore::UNKNOWN);
                    if let Some(def) = default_expr {
                        let def_ty = self.infer_expr(*def, env, None);
                        let stripped = self.store.remove_undefined(prop_ty);
                        let widened_def = self.store.widen_union_literals(def_ty);
                        prop_ty = self.store.union([stripped, widened_def]);
                    }
                    self.bind_pattern(sub_pat, prop_ty, env, is_const);
                }
            }
            Pattern::Array(items) => {
                for (i, (sub_pat_opt, default_expr)) in items.iter().enumerate() {
                    let mut elem_ty = match self.store.get(ty).clone() {
                        Ty::Tuple(elems) => elems.get(i).copied().unwrap_or(TypeStore::UNDEFINED),
                        Ty::Array(e) => e,
                        Ty::Any | Ty::Dynamic(_) | Ty::Error => ty,
                        _ => TypeStore::UNKNOWN,
                    };
                    if let Some(def) = default_expr {
                        let def_ty = self.infer_expr(*def, env, None);
                        let stripped = self.store.remove_undefined(elem_ty);
                        let widened_def = self.store.widen_union_literals(def_ty);
                        elem_ty = self.store.union([stripped, widened_def]);
                    }
                    if let Some(sub_pat) = sub_pat_opt {
                        self.bind_pattern(sub_pat, elem_ty, env, is_const);
                    }
                }
            }
            Pattern::Other => {}
        }
    }

    fn closure_env(&self, env: &FlowEnv) -> FlowEnv {
        let mut captured = env.clone();
        for (i, binding) in self.hir.bindings.iter().enumerate() {
            if !matches!(binding.kind, BindingKind::Const)
                && let Some(&base_ty) = self.base_binding_types.get(i)
                && base_ty != TypeStore::UNKNOWN
            {
                captured.bindings[i] = base_ty;
            }
        }
        captured.member_narrowings.retain(|(b, _), _| {
            self.hir
                .bindings
                .get(b.0 as usize)
                .is_some_and(|info| info.kind == BindingKind::Const)
        });
        captured.terminated = false;
        captured
    }

    fn eval_type(&mut self, expr: &TypeExpr) -> TypeId {
        eval_type_expr(
            &mut self.store,
            expr,
            &self.typedefs,
            &self.builtins,
            0,
            &mut self.unsupported_dts_count,
        )
    }

    fn infer_function(
        &mut self,
        func: &FunctionData,
        env: &FlowEnv,
        contextual_sig: Option<&FnSig>,
        jsdoc: Option<&JsDocInfo>,
    ) -> TypeId {
        let mut fn_env = self.closure_env(env);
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

            let ctx_ty = doc_ty
                .or_else(|| contextual_sig.and_then(|s| s.params.get(i).map(|cp| cp.ty)))
                .or_else(|| contextual_sig.and_then(|s| s.rest_param));
            let base_ty = ctx_ty.unwrap_or_else(|| self.unannotated_param_ty());
            let is_optional = p.default.is_some() || doc_param.is_some_and(|dp| dp.optional);
            let param_ty = if let Some(def_expr) = p.default {
                let def_ty = self.infer_expr(def_expr, &mut fn_env, None);
                let widened = self.store.widen_union_literals(def_ty);
                if matches!(self.store.get(base_ty), Ty::Unknown | Ty::Dynamic(_)) {
                    widened
                } else {
                    self.store.union([base_ty, widened])
                }
            } else {
                base_ty
            };

            if let Some(b) = p.binding {
                let bound_ty = if p.is_rest {
                    self.store.array(param_ty)
                } else {
                    param_ty
                };
                self.set_binding_both(&mut fn_env, b, bound_ty);
            }

            if p.is_rest {
                rest_param = Some(param_ty);
            } else {
                params.push(ParamTy {
                    name: param_name,
                    ty: param_ty,
                    optional: is_optional,
                });
            }
        }

        let expected_ret = jsdoc
            .and_then(|j| j.returns.as_ref())
            .map(|expr| self.eval_type(expr));

        self.return_stack.push(Vec::new());
        self.return_expected_stack.push(expected_ret);
        if let Some(expr_body) = func.expr_body {
            let ty = self.infer_expr(expr_body, &mut fn_env, None);
            if let Some(exp) = expected_ret
                && !self.store.is_assignable(ty, exp)
            {
                self.emit(
                    TypeDiagCode::TypeMismatch,
                    expr_body,
                    format!(
                        "Type `{}` is not assignable to return type `{}`",
                        self.store.display(ty),
                        self.store.display(exp)
                    ),
                    None,
                );
            }
            if let Some(frame) = self.return_stack.last_mut() {
                frame.push(ty);
            }
        } else {
            self.infer_stmt_list(&func.body, &mut fn_env);
        }
        self.return_expected_stack.pop();
        let returns = self.return_stack.pop().unwrap_or_default();

        let raw_ret = if let Some(exp) = expected_ret {
            exp
        } else if returns.is_empty() {
            TypeStore::VOID
        } else {
            let widened: Vec<TypeId> = returns
                .into_iter()
                .map(|r| self.store.widen_union_literals(r))
                .collect();
            self.store.union(widened)
        };
        let ret = if func.is_async {
            let inner = self.store.awaited(raw_ret);
            self.store.promise(inner)
        } else {
            raw_ret
        };

        self.store.intern(Ty::Function(FnSig {
            params,
            rest_param,
            ret,
        }))
    }

    fn infer_class(&mut self, class: &ClassData, env: &mut FlowEnv) -> TypeId {
        let name = class
            .name
            .map(|b| self.hir.bindings[b.0 as usize].name.clone())
            .unwrap_or_else(|| "AnonymousClass".into());

        let parent_nom = class.super_class.and_then(|sc_expr| {
            let sc_ty = self.infer_expr(sc_expr, env, None);
            if let Expr::Ident { ref_id } = self.hir.exprs[sc_expr.0 as usize]
                && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                && let Some(&inst) = self.class_instances.get(&b)
                && let Ty::Object(obj) = self.store.get(inst)
            {
                return obj.nominal;
            }
            if let Ty::Function(sig) = self.store.get(sc_ty)
                && let Ty::Object(obj) = self.store.get(sig.ret)
            {
                return obj.nominal;
            }
            None
        });

        let nom = if let Some(b) = class.name
            && let Some(&inst) = self.class_instances.get(&b)
            && let Ty::Object(obj) = self.store.get(inst)
            && let Some(existing) = obj.nominal
        {
            existing
        } else {
            self.store.new_nominal(name, parent_nom)
        };

        let mut instance_props: BTreeMap<Box<str>, TypeId> = BTreeMap::new();
        let mut static_props: BTreeMap<Box<str>, TypeId> = BTreeMap::new();

        if let Some(p_nom) = parent_nom
            && let Some(p_inst) = self.store.nominal_instance_ty(p_nom)
            && let Ty::Object(p_obj) = self.store.get(p_inst)
        {
            for p in &p_obj.properties {
                instance_props.insert(p.name.clone(), p.ty);
            }
        }

        for field in &class.fields {
            let field_ty = if let Some(init) = field.init {
                let raw = self.infer_expr(init, env, None);
                self.store.widen_union_literals(raw)
            } else {
                TypeStore::UNDEFINED
            };
            if field.is_static {
                static_props.insert(field.name.clone(), field_ty);
            } else {
                instance_props.insert(field.name.clone(), field_ty);
            }
        }

        let seed_inst = self.store.build_object_from_map(
            instance_props
                .iter()
                .map(|(k, &v)| (k.clone(), (v, false)))
                .collect(),
            Some(nom),
        );
        self.store.set_nominal_instance_ty(nom, seed_inst);

        let mut ctor_params = Vec::new();
        let mut ctor_rest = None;
        if let Some(ctor) = &class.constructor {
            self.this_stack.push(seed_inst);
            let mut ctor_env = self.closure_env(env);
            for p in &ctor.params {
                let pt = self.unannotated_param_ty();
                if let Some(b) = p.binding {
                    let bt = if p.is_rest { self.store.array(pt) } else { pt };
                    self.set_binding_both(&mut ctor_env, b, bt);
                }
                if p.is_rest {
                    ctor_rest = Some(pt);
                } else {
                    let pname = p
                        .binding
                        .map(|b| self.hir.bindings[b.0 as usize].name.clone())
                        .unwrap_or_else(|| "_".into());
                    ctor_params.push(ParamTy {
                        name: pname,
                        ty: pt,
                        optional: p.default.is_some(),
                    });
                }
            }
            for &sid in &ctor.body {
                if let Stmt::Expr(eid) = self.hir.stmts[sid.0 as usize]
                    && let Expr::Assign {
                        target: AssignTarget::Member { object, prop },
                        value,
                        ..
                    } = self.hir.exprs[eid.0 as usize].clone()
                    && matches!(self.hir.exprs[object.0 as usize], Expr::This)
                {
                    let val_ty = self.infer_expr(value, &mut ctor_env, None);
                    let widened = self.store.widen_union_literals(val_ty);
                    instance_props
                        .entry(prop)
                        .and_modify(|existing| {
                            *existing = self.store.union([*existing, widened]);
                        })
                        .or_insert(widened);
                    let updated_inst = self.store.build_object_from_map(
                        instance_props
                            .iter()
                            .map(|(k, &v)| (k.clone(), (v, false)))
                            .collect(),
                        Some(nom),
                    );
                    if let Some(slot) = self.this_stack.last_mut() {
                        *slot = updated_inst;
                    }
                    self.store.set_nominal_instance_ty(nom, updated_inst);
                    continue;
                }
                self.infer_stmt(sid, &mut ctor_env);
            }
            self.this_stack.pop();
        }

        let current_inst = self.store.build_object_from_map(
            instance_props
                .iter()
                .map(|(k, &v)| (k.clone(), (v, false)))
                .collect(),
            Some(nom),
        );
        self.store.set_nominal_instance_ty(nom, current_inst);

        for method in &class.methods {
            if method.is_static {
                let m_ty = self.infer_function(&method.func, env, None, None);
                static_props.insert(method.name.clone(), m_ty);
            } else {
                self.this_stack.push(current_inst);
                let m_ty = self.infer_function(&method.func, env, None, None);
                self.this_stack.pop();
                instance_props.insert(method.name.clone(), m_ty);
            }
        }

        let final_inst = self.store.build_object_from_map(
            instance_props
                .into_iter()
                .map(|(k, v)| (k, (v, false)))
                .collect(),
            Some(nom),
        );
        self.store.set_nominal_instance_ty(nom, final_inst);

        let ctor_ty = self.store.intern(Ty::Function(FnSig {
            params: ctor_params,
            rest_param: ctor_rest,
            ret: final_inst,
        }));

        if let Some(b) = class.name {
            self.class_instances.insert(b, final_inst);
            self.class_ctors.insert(b, ctor_ty);
        }
        let _ = static_props;
        ctor_ty
    }

    fn infer_expr(
        &mut self,
        expr_id: ExprId,
        env: &mut FlowEnv,
        contextual: Option<TypeId>,
    ) -> TypeId {
        let expr = self.hir.exprs[expr_id.0 as usize].clone();
        let ty = match expr {
            Expr::Null => TypeStore::NULL,
            Expr::Undefined => TypeStore::UNDEFINED,
            Expr::Bool(b) => self.store.bool_lit(b),
            Expr::Number(bits) => self.store.number_lit(bits),
            Expr::Str(s) => self.store.string_lit(s),
            Expr::BigInt => TypeStore::BIGINT,
            Expr::RegExp => self
                .builtins
                .ctor_instances
                .get("RegExp")
                .copied()
                .unwrap_or(TypeStore::UNKNOWN),
            Expr::Template(parts) => {
                for p in parts {
                    let _ = self.infer_expr(p, env, None);
                }
                TypeStore::STRING
            }
            Expr::Ident { ref_id } => {
                let r = &self.hir.references[ref_id.0 as usize];
                if let Some(b) = r.resolved {
                    env.get_binding(b)
                } else if let Some(&gty) = self.globals.get(&r.name) {
                    gty
                } else if r.in_typeof {
                    TypeStore::UNDEFINED
                } else {
                    TypeStore::UNKNOWN
                }
            }
            Expr::This => self
                .this_stack
                .last()
                .copied()
                .unwrap_or(TypeStore::UNKNOWN),
            Expr::Array(items) => {
                let mut elem_tys = Vec::new();
                for item in items {
                    match item {
                        ArrayItem::Expr(e) => {
                            let t = self.infer_expr(e, env, None);
                            elem_tys.push(self.store.widen_union_literals(t));
                        }
                        ArrayItem::Spread(e) => {
                            let t = self.infer_expr(e, env, None);
                            match self.store.get(t).clone() {
                                Ty::Array(et) => elem_tys.push(et),
                                Ty::Tuple(ts) => elem_tys.extend(ts),
                                _ => elem_tys.push(TypeStore::UNKNOWN),
                            }
                        }
                    }
                }
                let elem = if elem_tys.is_empty() {
                    TypeStore::NEVER
                } else {
                    self.store.union(elem_tys)
                };
                self.store.array(elem)
            }
            Expr::Object(props) => {
                let mut map: BTreeMap<Box<str>, TypeId> = BTreeMap::new();
                let mut has_unknown_spread = false;
                for prop in props {
                    match prop {
                        ObjectProp::Prop { key, value } => {
                            let t = self.infer_expr(value, env, None);
                            let widened = self.store.widen_union_literals(t);
                            map.insert(key, widened);
                        }
                        ObjectProp::Computed { key, value } => {
                            let _ = self.infer_expr(key, env, None);
                            let _ = self.infer_expr(value, env, None);
                        }
                        ObjectProp::Spread(e) => {
                            let t = self.infer_expr(e, env, None);
                            if let Ty::Object(obj) = self.store.get(t).clone() {
                                for p in obj.properties {
                                    map.insert(p.name, p.ty);
                                }
                            } else {
                                has_unknown_spread = true;
                            }
                        }
                    }
                }
                let props_vec = map
                    .into_iter()
                    .map(|(name, ty)| PropTy {
                        name,
                        ty,
                        optional: false,
                        readonly: false,
                    })
                    .collect();
                let idx = if has_unknown_spread {
                    Some(TypeStore::ANY)
                } else {
                    None
                };
                self.store.object_full(props_vec, idx, None)
            }
            Expr::Member {
                object,
                prop,
                optional,
            } => self.infer_member(expr_id, object, &prop, optional, env),
            Expr::Index {
                object,
                index,
                optional,
            } => {
                let obj_ty = self.infer_expr(object, env, None);
                let idx_ty = self.infer_expr(index, env, None);
                if optional && self.store.is_nullable(obj_ty) {
                    let non_null = self.store.remove_nullish(obj_ty);
                    let res = self.infer_index_access(non_null, idx_ty, index);
                    self.store.union([res, TypeStore::UNDEFINED])
                } else {
                    if !optional && self.is_strict_nullish_deref(obj_ty) {
                        self.emit(
                            TypeDiagCode::NullableAccess,
                            object,
                            format!("Object is possibly `{}`", self.store.display(obj_ty)),
                            Some(
                                "Narrow with a null check or use optional chaining `?.`"
                                    .to_string(),
                            ),
                        );
                    }
                    let base = if self.store.is_nullable(obj_ty) {
                        self.store.remove_nullish(obj_ty)
                    } else {
                        obj_ty
                    };
                    self.infer_index_access(base, idx_ty, index)
                }
            }
            Expr::Call {
                callee,
                args,
                optional,
            } => self.infer_call(expr_id, callee, &args, optional, env),
            Expr::New { callee, args } => self.infer_new(expr_id, callee, &args, env),
            Expr::Unary { op, arg } => self.infer_unary(op, arg, env),
            Expr::Binary { op, left, right } => self.infer_binary(expr_id, op, left, right, env),
            Expr::Logical { op, left, right } => self.infer_logical(op, left, right, env),
            Expr::Conditional {
                test,
                consequent,
                alternate,
            } => {
                let _ = self.infer_expr(test, env, None);
                let mut then_env = env.clone();
                let mut else_env = env.clone();
                self.apply_condition_narrowing(test, true, &mut then_env);
                self.apply_condition_narrowing(test, false, &mut else_env);
                let t_ty = self.infer_expr(consequent, &mut then_env, contextual);
                let e_ty = self.infer_expr(alternate, &mut else_env, contextual);
                self.store.union([t_ty, e_ty])
            }
            Expr::Assign { target, op, value } => self.infer_assign(target, op, value, env),
            Expr::Update { target } => {
                if let Some(b) = target {
                    self.set_binding_both(env, b, TypeStore::NUMBER);
                }
                TypeStore::NUMBER
            }
            Expr::Await(inner) => {
                let t = self.infer_expr(inner, env, None);
                self.store.awaited(t)
            }
            Expr::Function(func) => {
                let ctx_sig = contextual.and_then(|cid| match self.store.get(cid) {
                    Ty::Function(s) => Some(s.clone()),
                    _ => None,
                });
                self.infer_function(&func, env, ctx_sig.as_ref(), None)
            }
            Expr::Class(class) => self.infer_class(&class, env),
            Expr::JsxElement => TypeStore::UNKNOWN,
            Expr::Other => TypeStore::UNKNOWN,
        };
        self.record_expr(expr_id, ty)
    }

    fn infer_member(
        &mut self,
        expr_id: ExprId,
        object: ExprId,
        prop: &str,
        optional: bool,
        env: &mut FlowEnv,
    ) -> TypeId {
        if let Some(NarrowTarget::Binding(b)) = self.extract_binding_or_member(object)
            && let Some(narrowed) = env.get_member(b, prop)
        {
            return narrowed;
        }

        let obj_ty = self.infer_expr(object, env, None);
        if self.store.is_gradual(obj_ty) {
            return obj_ty;
        }
        if matches!(self.store.get(obj_ty), Ty::Unknown) && !self.options.strict {
            return TypeStore::UNKNOWN;
        }

        if optional {
            if self.store.is_nullable(obj_ty) {
                let non_null = self.store.remove_nullish(obj_ty);
                if matches!(self.store.get(non_null), Ty::Never) {
                    return TypeStore::UNDEFINED;
                }
                let inner = self.lookup_member_union(expr_id, non_null, prop, true);
                return self.store.union([inner, TypeStore::UNDEFINED]);
            }
            return self.lookup_member_union(expr_id, obj_ty, prop, true);
        }

        if self.is_strict_nullish_deref(obj_ty) {
            self.emit(
                TypeDiagCode::NullableAccess,
                object,
                format!("Object is possibly `{}`", self.store.display(obj_ty)),
                Some("Narrow with a null check or use optional chaining `?.`".to_string()),
            );
            let non_null = self.store.remove_nullish(obj_ty);
            if matches!(self.store.get(non_null), Ty::Never) {
                return TypeStore::UNDEFINED;
            }
            return self.lookup_member_union(expr_id, non_null, prop, false);
        }

        self.lookup_member_union(expr_id, obj_ty, prop, false)
    }

    fn is_strict_nullish_deref(&self, ty: TypeId) -> bool {
        if !self.store.is_nullable(ty) {
            return false;
        }
        match self.store.get(ty) {
            Ty::Null | Ty::Undefined => true,
            Ty::Union(members) => members
                .iter()
                .any(|&m| matches!(self.store.get(m), Ty::Null | Ty::Undefined)),
            _ => false,
        }
    }

    fn lookup_member_union(
        &mut self,
        expr_id: ExprId,
        ty: TypeId,
        prop: &str,
        suppress_missing: bool,
    ) -> TypeId {
        if let Ty::Union(members) = self.store.get(ty).clone() {
            let mut results = Vec::new();
            let mut any_missing = false;
            for m in members {
                if let Some(pt) = lookup_member_on_type(&mut self.store, m, prop) {
                    results.push(pt);
                } else {
                    any_missing = true;
                }
            }
            if !results.is_empty() {
                if any_missing && !suppress_missing && self.options.strict {
                    self.emit(
                        TypeDiagCode::PropertyNotFound,
                        expr_id,
                        format!(
                            "Property `{prop}` does not exist on all members of `{}`",
                            self.store.display(ty)
                        ),
                        None,
                    );
                }
                return self.store.union(results);
            }
        }

        if let Some(pt) = lookup_member_on_type(&mut self.store, ty, prop) {
            pt
        } else {
            if !suppress_missing && !matches!(self.store.get(ty), Ty::Never) {
                self.emit(
                    TypeDiagCode::PropertyNotFound,
                    expr_id,
                    format!(
                        "Property `{prop}` does not exist on type `{}`",
                        self.store.display(ty)
                    ),
                    None,
                );
            }
            TypeStore::UNKNOWN
        }
    }

    fn infer_index_access(&mut self, obj_ty: TypeId, idx_ty: TypeId, idx_expr: ExprId) -> TypeId {
        match self.store.get(obj_ty).clone() {
            Ty::Array(elem) => {
                if self.options.strict {
                    self.store.union([elem, TypeStore::UNDEFINED])
                } else {
                    elem
                }
            }
            Ty::Tuple(items) => {
                if let Expr::Number(bits) = self.hir.exprs[idx_expr.0 as usize] {
                    let i = f64::from_bits(bits);
                    if i >= 0.0 && i.fract() == 0.0 && (i as usize) < items.len() {
                        return items[i as usize];
                    }
                }
                self.store.union(items)
            }
            Ty::String | Ty::StringLiteral(_) => TypeStore::STRING,
            Ty::Object(obj) => {
                if let Ty::StringLiteral(key) = self.store.get(idx_ty)
                    && let Some(p) = obj.properties.iter().find(|p| p.name == *key)
                {
                    return p.ty;
                }
                obj.index_signature.unwrap_or(TypeStore::UNKNOWN)
            }
            Ty::Any | Ty::Dynamic(_) | Ty::Error => obj_ty,
            _ => TypeStore::UNKNOWN,
        }
    }

    fn infer_call(
        &mut self,
        expr_id: ExprId,
        callee: ExprId,
        args: &[ExprId],
        optional: bool,
        env: &mut FlowEnv,
    ) -> TypeId {
        if let Expr::Member {
            object: receiver,
            prop,
            optional: mem_opt,
        } = self.hir.exprs[callee.0 as usize].clone()
            && let Some(special_ret) =
                self.try_infer_special_method(expr_id, callee, receiver, &prop, args, env)
        {
            return if mem_opt && self.store.is_nullable(self.expr_types[receiver.0 as usize]) {
                self.store.union([special_ret, TypeStore::UNDEFINED])
            } else {
                special_ret
            };
        }

        let callee_ty = self.infer_expr(callee, env, None);
        if optional && self.store.is_nullable(callee_ty) {
            let non_null = self.store.remove_nullish(callee_ty);
            if matches!(self.store.get(non_null), Ty::Never) {
                return TypeStore::UNDEFINED;
            }
            let inner = self.check_and_call(expr_id, non_null, args, env);
            return self.store.union([inner, TypeStore::UNDEFINED]);
        }
        if !optional && self.is_strict_nullish_deref(callee_ty) {
            self.emit(
                TypeDiagCode::NullableAccess,
                callee,
                format!("Value is possibly `{}`", self.store.display(callee_ty)),
                Some("Check for null/undefined before calling or use `?.()`".to_string()),
            );
            let non_null = self.store.remove_nullish(callee_ty);
            if matches!(self.store.get(non_null), Ty::Never) {
                return TypeStore::UNDEFINED;
            }
            return self.check_and_call(expr_id, non_null, args, env);
        }
        self.check_and_call(expr_id, callee_ty, args, env)
    }

    fn try_infer_special_method(
        &mut self,
        call_expr: ExprId,
        callee: ExprId,
        receiver: ExprId,
        prop: &str,
        args: &[ExprId],
        env: &mut FlowEnv,
    ) -> Option<TypeId> {
        let recv_ty = self.infer_expr(receiver, env, None);
        if matches!(prop, "push" | "unshift")
            && let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
            && self.empty_arr_bindings.contains_key(&b)
        {
            let mut added = Vec::new();
            for &arg in args {
                let at = self.infer_expr(arg, env, None);
                added.push(self.store.widen_union_literals(at));
            }
            let merged_elem = if let Some(elems) = self.empty_arr_bindings.get_mut(&b) {
                elems.extend(added);
                let snapshot = elems.clone();
                self.store.union(snapshot)
            } else {
                TypeStore::NEVER
            };
            let new_arr = self.store.array(merged_elem);
            self.set_binding_both(env, b, new_arr);
            self.record_expr(receiver, new_arr);
            return Some(TypeStore::NUMBER);
        }

        if let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && &*self.hir.references[ref_id.0 as usize].name == "Promise"
            && prop == "resolve"
        {
            let inner = if let Some(&arg0) = args.first() {
                let at = self.infer_expr(arg0, env, None);
                let widened = self.store.widen_union_literals(at);
                self.store.awaited(widened)
            } else {
                TypeStore::VOID
            };
            let ret = self.store.promise(inner);
            let fn_sig_ty = self.store.intern(Ty::Function(FnSig {
                params: vec![],
                rest_param: None,
                ret,
            }));
            self.record_expr(callee, fn_sig_ty);
            return Some(ret);
        }

        if let Ty::Array(elem_ty) = self.store.get(recv_ty).clone()
            && matches!(
                prop,
                "map" | "filter" | "forEach" | "find" | "some" | "every" | "flatMap" | "reduce"
            )
            && let Some(&cb_expr) = args.first()
        {
            let ret = self.infer_array_hof(call_expr, elem_ty, prop, cb_expr, args, env);
            return Some(ret);
        }

        if let Ty::Promise(inner_ty) = self.store.get(recv_ty).clone()
            && matches!(prop, "then" | "catch")
            && let Some(&cb_expr) = args.first()
        {
            let cb_param_ty = if prop == "then" {
                inner_ty
            } else {
                TypeStore::UNKNOWN
            };
            let ctx_cb = self.store.intern(Ty::Function(FnSig {
                params: vec![ParamTy {
                    name: "value".into(),
                    ty: cb_param_ty,
                    optional: false,
                }],
                rest_param: None,
                ret: TypeStore::ANY,
            }));
            let cb_ty = self.infer_expr(cb_expr, env, Some(ctx_cb));
            let cb_ret = match self.store.get(cb_ty) {
                Ty::Function(sig) => sig.ret,
                _ => TypeStore::UNKNOWN,
            };
            let awaited_ret = self.store.awaited(cb_ret);
            return Some(self.store.promise(awaited_ret));
        }

        let _ = call_expr;
        None
    }

    fn infer_array_hof(
        &mut self,
        _call_expr: ExprId,
        elem_ty: TypeId,
        prop: &str,
        cb_expr: ExprId,
        args: &[ExprId],
        env: &mut FlowEnv,
    ) -> TypeId {
        if prop == "reduce" {
            let init_ty = args
                .get(1)
                .map(|&e| {
                    let t = self.infer_expr(e, env, None);
                    self.store.widen_union_literals(t)
                })
                .unwrap_or(elem_ty);
            let ctx_cb = self.store.intern(Ty::Function(FnSig {
                params: vec![
                    ParamTy {
                        name: "acc".into(),
                        ty: init_ty,
                        optional: false,
                    },
                    ParamTy {
                        name: "value".into(),
                        ty: elem_ty,
                        optional: false,
                    },
                    ParamTy {
                        name: "index".into(),
                        ty: TypeStore::NUMBER,
                        optional: true,
                    },
                ],
                rest_param: None,
                ret: TypeStore::ANY,
            }));
            let cb_ty = self.infer_expr(cb_expr, env, Some(ctx_cb));
            return match self.store.get(cb_ty) {
                Ty::Function(sig) => sig.ret,
                _ => init_ty,
            };
        }

        let ctx_cb = self.store.intern(Ty::Function(FnSig {
            params: vec![
                ParamTy {
                    name: "value".into(),
                    ty: elem_ty,
                    optional: false,
                },
                ParamTy {
                    name: "index".into(),
                    ty: TypeStore::NUMBER,
                    optional: true,
                },
            ],
            rest_param: None,
            ret: TypeStore::ANY,
        }));
        let cb_ty = self.infer_expr(cb_expr, env, Some(ctx_cb));
        let cb_ret = match self.store.get(cb_ty) {
            Ty::Function(sig) => sig.ret,
            _ => TypeStore::UNKNOWN,
        };
        match prop {
            "map" => self.store.array(cb_ret),
            "flatMap" => match self.store.get(cb_ret).clone() {
                Ty::Array(inner) => self.store.array(inner),
                _ => self.store.array(cb_ret),
            },
            "filter" => self.store.array(elem_ty),
            "forEach" => TypeStore::VOID,
            "find" => self.store.union([elem_ty, TypeStore::UNDEFINED]),
            "some" | "every" => TypeStore::BOOLEAN,
            _ => TypeStore::UNKNOWN,
        }
    }

    fn check_and_call(
        &mut self,
        expr_id: ExprId,
        callee_ty: TypeId,
        args: &[ExprId],
        env: &mut FlowEnv,
    ) -> TypeId {
        if self.store.is_gradual(callee_ty) {
            for &a in args {
                let _ = self.infer_expr(a, env, None);
            }
            return callee_ty;
        }
        if matches!(self.store.get(callee_ty), Ty::Unknown) {
            for &a in args {
                let _ = self.infer_expr(a, env, None);
            }
            return TypeStore::UNKNOWN;
        }

        match self.store.get(callee_ty).clone() {
            Ty::Function(sig) => {
                let arg_tys: Vec<TypeId> = args
                    .iter()
                    .enumerate()
                    .map(|(i, &a)| {
                        let ctx = sig.params.get(i).map(|p| p.ty).or(sig.rest_param);
                        self.infer_expr(a, env, ctx)
                    })
                    .collect();
                self.check_call_sig(expr_id, &sig, args, &arg_tys);
                sig.ret
            }
            Ty::Overloaded(sigs) => {
                let arg_tys: Vec<TypeId> = args
                    .iter()
                    .map(|&a| self.infer_expr(a, env, None))
                    .collect();
                for sig in &sigs {
                    if self.sig_matches_args(sig, &arg_tys) {
                        return sig.ret;
                    }
                }
                if let Some(last) = sigs.last() {
                    last.ret
                } else {
                    TypeStore::UNKNOWN
                }
            }
            _ => {
                for &a in args {
                    let _ = self.infer_expr(a, env, None);
                }
                self.emit(
                    TypeDiagCode::NotCallable,
                    expr_id,
                    format!("Type `{}` is not callable", self.store.display(callee_ty)),
                    None,
                );
                TypeStore::UNKNOWN
            }
        }
    }

    fn sig_matches_args(&self, sig: &FnSig, arg_tys: &[TypeId]) -> bool {
        let required = sig.params.iter().take_while(|p| !p.optional).count();
        if arg_tys.len() < required {
            return false;
        }
        if sig.rest_param.is_none() && arg_tys.len() > sig.params.len() {
            return false;
        }
        for (i, &at) in arg_tys.iter().enumerate() {
            let expected = sig.params.get(i).map(|p| p.ty).or(sig.rest_param);
            if let Some(exp) = expected
                && !self.store.is_assignable(at, exp)
            {
                return false;
            }
        }
        true
    }

    fn check_call_sig(
        &mut self,
        call_expr: ExprId,
        sig: &FnSig,
        args: &[ExprId],
        arg_tys: &[TypeId],
    ) {
        let required = sig.params.iter().take_while(|p| !p.optional).count();
        let max = if sig.rest_param.is_some() {
            usize::MAX
        } else {
            sig.params.len()
        };
        if arg_tys.len() < required || arg_tys.len() > max {
            let expected_msg = if max == usize::MAX {
                format!("at least {required}")
            } else if required == max {
                format!("{required}")
            } else {
                format!("{required}-{max}")
            };
            self.emit(
                TypeDiagCode::WrongArity,
                call_expr,
                format!("Expected {expected_msg} argument(s), got {}", arg_tys.len()),
                None,
            );
            return;
        }
        for (i, (&arg_expr, &at)) in args.iter().zip(arg_tys.iter()).enumerate() {
            let expected = sig.params.get(i).map(|p| p.ty).or(sig.rest_param);
            if let Some(exp) = expected
                && !self.store.is_assignable(at, exp)
            {
                self.emit(
                    TypeDiagCode::TypeMismatch,
                    arg_expr,
                    format!(
                        "Argument of type `{}` is not assignable to parameter of type `{}`",
                        self.store.display(at),
                        self.store.display(exp)
                    ),
                    None,
                );
            }
        }
    }

    fn infer_new(
        &mut self,
        expr_id: ExprId,
        callee: ExprId,
        args: &[ExprId],
        env: &mut FlowEnv,
    ) -> TypeId {
        for &a in args {
            let _ = self.infer_expr(a, env, None);
        }
        if let Expr::Ident { ref_id } = self.hir.exprs[callee.0 as usize] {
            let r = &self.hir.references[ref_id.0 as usize];
            if let Some(b) = r.resolved
                && let Some(&inst) = self.class_instances.get(&b)
            {
                return inst;
            }
            if r.resolved.is_none()
                && let Some(&inst) = self.builtins.ctor_instances.get(&r.name)
            {
                return inst;
            }
        }
        let callee_ty = self.infer_expr(callee, env, None);
        if self.store.is_gradual(callee_ty) {
            return callee_ty;
        }
        match self.store.get(callee_ty).clone() {
            Ty::Function(sig) => sig.ret,
            Ty::Unknown => TypeStore::UNKNOWN,
            _ => {
                self.emit(
                    TypeDiagCode::NotCallable,
                    expr_id,
                    format!(
                        "Type `{}` is not constructable",
                        self.store.display(callee_ty)
                    ),
                    None,
                );
                TypeStore::UNKNOWN
            }
        }
    }

    fn infer_unary(&mut self, op: UnaryOp, arg: ExprId, env: &mut FlowEnv) -> TypeId {
        let arg_ty = self.infer_expr(arg, env, None);
        match op {
            UnaryOp::Typeof => TypeStore::STRING,
            UnaryOp::Not | UnaryOp::Delete => TypeStore::BOOLEAN,
            UnaryOp::Neg => match self.store.get(arg_ty) {
                Ty::NumberLiteral(bits) => {
                    let n = -f64::from_bits(*bits);
                    self.store.number_lit(n.to_bits())
                }
                _ => TypeStore::NUMBER,
            },
            UnaryOp::Plus | UnaryOp::BitNot => TypeStore::NUMBER,
            UnaryOp::Void => TypeStore::UNDEFINED,
        }
    }

    fn infer_binary(
        &mut self,
        expr_id: ExprId,
        op: BinaryOp,
        left: ExprId,
        right: ExprId,
        env: &mut FlowEnv,
    ) -> TypeId {
        let l_ty = self.infer_expr(left, env, None);
        let r_ty = self.infer_expr(right, env, None);
        match op {
            BinaryOp::Add => {
                if self.is_string_like(l_ty) || self.is_string_like(r_ty) {
                    TypeStore::STRING
                } else if self.is_number_like(l_ty) && self.is_number_like(r_ty) {
                    TypeStore::NUMBER
                } else if self.store.is_gradual(l_ty) || self.store.is_gradual(r_ty) {
                    TypeStore::ANY
                } else {
                    TypeStore::UNKNOWN
                }
            }
            BinaryOp::Sub
            | BinaryOp::Mul
            | BinaryOp::Div
            | BinaryOp::Mod
            | BinaryOp::Pow
            | BinaryOp::BitAnd
            | BinaryOp::BitOr
            | BinaryOp::BitXor
            | BinaryOp::Shl
            | BinaryOp::Shr
            | BinaryOp::Ushr => TypeStore::NUMBER,
            BinaryOp::StrictEq | BinaryOp::StrictNeq => {
                self.check_typeof_typo(expr_id, left, right);
                if self.store.is_disjoint(l_ty, r_ty) {
                    self.emit(
                        TypeDiagCode::ImpossibleComparison,
                        expr_id,
                        format!(
                            "Comparison between `{}` and `{}` appears unintentional because the types have no overlap",
                            self.store.display(l_ty),
                            self.store.display(r_ty)
                        ),
                        None,
                    );
                }
                TypeStore::BOOLEAN
            }
            BinaryOp::Eq | BinaryOp::Neq => {
                self.check_typeof_typo(expr_id, left, right);
                let is_nullish_check = self.store.is_nullable(l_ty) || self.store.is_nullable(r_ty);
                if !is_nullish_check && self.store.is_disjoint(l_ty, r_ty) {
                    self.emit(
                        TypeDiagCode::ImpossibleComparison,
                        expr_id,
                        format!(
                            "Comparison between `{}` and `{}` appears unintentional because the types have no overlap",
                            self.store.display(l_ty),
                            self.store.display(r_ty)
                        ),
                        None,
                    );
                }
                TypeStore::BOOLEAN
            }
            BinaryOp::Lt
            | BinaryOp::Lte
            | BinaryOp::Gt
            | BinaryOp::Gte
            | BinaryOp::In
            | BinaryOp::Instanceof => TypeStore::BOOLEAN,
        }
    }

    fn check_typeof_typo(&mut self, expr_id: ExprId, left: ExprId, right: ExprId) {
        let pair = if matches!(
            self.hir.exprs[left.0 as usize],
            Expr::Unary {
                op: UnaryOp::Typeof,
                ..
            }
        ) {
            Some(right)
        } else if matches!(
            self.hir.exprs[right.0 as usize],
            Expr::Unary {
                op: UnaryOp::Typeof,
                ..
            }
        ) {
            Some(left)
        } else {
            None
        };
        if let Some(str_expr) = pair
            && let Expr::Str(s) = self.hir.exprs[str_expr.0 as usize].clone()
            && !VALID_TYPEOF_STRINGS.contains(&&*s)
        {
            self.emit(
                TypeDiagCode::ImpossibleComparison,
                expr_id,
                format!("`typeof` will never return \"{s}\""),
                Some(format!(
                    "Valid values are: {}",
                    VALID_TYPEOF_STRINGS.join(", ")
                )),
            );
        }
    }

    fn is_string_like(&self, ty: TypeId) -> bool {
        matches!(self.store.get(ty), Ty::String | Ty::StringLiteral(_))
    }

    fn is_number_like(&self, ty: TypeId) -> bool {
        matches!(self.store.get(ty), Ty::Number | Ty::NumberLiteral(_))
    }

    fn infer_logical(
        &mut self,
        op: LogicalOp,
        left: ExprId,
        right: ExprId,
        env: &mut FlowEnv,
    ) -> TypeId {
        let l_ty = self.infer_expr(left, env, None);
        let mut r_env = env.clone();
        match op {
            LogicalOp::And => {
                self.apply_condition_narrowing(left, true, &mut r_env);
                let r_ty = self.infer_expr(right, &mut r_env, None);
                let falsy_l = self.store.keep_falsy(l_ty);
                self.store.union([falsy_l, r_ty])
            }
            LogicalOp::Or => {
                self.apply_condition_narrowing(left, false, &mut r_env);
                let r_ty = self.infer_expr(right, &mut r_env, None);
                let truthy_l = self.store.keep_truthy(l_ty);
                self.store.union([truthy_l, r_ty])
            }
            LogicalOp::NullishCoalesce => {
                let non_null_l = self.store.remove_nullish(l_ty);
                let r_ty = self.infer_expr(right, &mut r_env, None);
                self.store.union([non_null_l, r_ty])
            }
        }
    }

    fn infer_assign(
        &mut self,
        target: AssignTarget,
        op: AssignOp,
        value: ExprId,
        env: &mut FlowEnv,
    ) -> TypeId {
        let val_ty = self.infer_expr(value, env, None);
        let widened = self.store.widen_union_literals(val_ty);
        match target {
            AssignTarget::Binding { binding, .. } => {
                if let Some(b) = binding {
                    let result_ty = match op {
                        AssignOp::Assign => widened,
                        AssignOp::AddAssign => {
                            let cur = env.get_binding(b);
                            if self.is_string_like(cur) || self.is_string_like(widened) {
                                TypeStore::STRING
                            } else {
                                TypeStore::NUMBER
                            }
                        }
                        AssignOp::OtherAssign => TypeStore::NUMBER,
                    };
                    self.set_binding_both(env, b, result_ty);
                    return result_ty;
                }
                widened
            }
            AssignTarget::Member { object, prop } => {
                if let Expr::Ident { ref_id } = self.hir.exprs[object.0 as usize]
                    && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                {
                    if let Some(map) = self.empty_obj_bindings.get_mut(&b) {
                        map.entry(prop.clone())
                            .and_modify(|old| {
                                *old = self.store.union([*old, widened]);
                            })
                            .or_insert(widened);
                        let new_obj = self.store.build_object_from_map(
                            map.iter().map(|(k, &v)| (k.clone(), (v, false))).collect(),
                            None,
                        );
                        self.set_binding_both(env, b, new_obj);
                        self.record_expr(object, new_obj);
                        return val_ty;
                    }
                    let obj_ty = env.get_binding(b);
                    if matches!(self.store.get(obj_ty), Ty::Object(_)) {
                        let merged = self.store.merge_object_prop(obj_ty, &prop, widened);
                        self.set_binding_both(env, b, merged);
                    }
                    env.member_narrowings.remove(&(b, prop));
                } else {
                    let _ = self.infer_expr(object, env, None);
                }
                val_ty
            }
            AssignTarget::Index { object, index } => {
                let _ = self.infer_expr(object, env, None);
                let _ = self.infer_expr(index, env, None);
                val_ty
            }
            AssignTarget::Other => val_ty,
        }
    }

    fn extract_binding_or_member(&self, expr_id: ExprId) -> Option<NarrowTarget> {
        match &self.hir.exprs[expr_id.0 as usize] {
            Expr::Ident { ref_id } => self.hir.references[ref_id.0 as usize]
                .resolved
                .map(NarrowTarget::Binding),
            Expr::Member { object, prop, .. } => {
                if let Expr::Ident { ref_id } = &self.hir.exprs[object.0 as usize]
                    && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                {
                    return Some(NarrowTarget::Member(b, prop.clone()));
                }
                None
            }
            _ => None,
        }
    }

    fn apply_condition_narrowing(&mut self, expr_id: ExprId, truthy: bool, env: &mut FlowEnv) {
        let expr = self.hir.exprs[expr_id.0 as usize].clone();
        match expr {
            Expr::Unary {
                op: UnaryOp::Not,
                arg,
            } => {
                self.apply_condition_narrowing(arg, !truthy, env);
            }
            Expr::Logical {
                op: LogicalOp::And,
                left,
                right,
            } => {
                if truthy {
                    self.apply_condition_narrowing(left, true, env);
                    self.apply_condition_narrowing(right, true, env);
                }
            }
            Expr::Logical {
                op: LogicalOp::Or,
                left,
                right,
            } => {
                if !truthy {
                    self.apply_condition_narrowing(left, false, env);
                    self.apply_condition_narrowing(right, false, env);
                }
            }
            Expr::Binary { op, left, right } => {
                self.apply_binary_narrowing(op, left, right, truthy, env);
            }
            Expr::Call { callee, args, .. } => {
                if let Expr::Member { object, prop, .. } = &self.hir.exprs[callee.0 as usize]
                    && &**prop == "isArray"
                    && let Expr::Ident { ref_id } = &self.hir.exprs[object.0 as usize]
                    && &*self.hir.references[ref_id.0 as usize].name == "Array"
                    && let Some(&arg0) = args.first()
                    && let Some(target) = self.extract_binding_or_member(arg0)
                {
                    let cur = self.get_target_type(&target, env);
                    let next = if truthy {
                        self.filter_array_type(cur)
                    } else {
                        self.exclude_array_type(cur)
                    };
                    self.set_target_type(&target, next, env);
                }
            }
            _ => {
                if let Some(target) = self.extract_binding_or_member(expr_id) {
                    let cur = self.get_target_type(&target, env);
                    let next = if truthy {
                        self.store.keep_truthy(cur)
                    } else {
                        self.store.keep_falsy(cur)
                    };
                    self.set_target_type(&target, next, env);
                }
            }
        }
    }

    fn apply_binary_narrowing(
        &mut self,
        op: BinaryOp,
        left: ExprId,
        right: ExprId,
        truthy: bool,
        env: &mut FlowEnv,
    ) {
        match op {
            BinaryOp::StrictEq | BinaryOp::StrictNeq => {
                let eq = if matches!(op, BinaryOp::StrictEq) {
                    truthy
                } else {
                    !truthy
                };
                if self.apply_typeof_narrowing(left, right, eq, env) {
                    return;
                }
                if self.apply_typeof_narrowing(right, left, eq, env) {
                    return;
                }
                let l_ty = self.expr_types[left.0 as usize];
                let r_ty = self.expr_types[right.0 as usize];
                if let Some(target) = self.extract_binding_or_member(left) {
                    self.apply_equality_narrowing(&target, r_ty, eq, env);
                } else if let Some(target) = self.extract_binding_or_member(right) {
                    self.apply_equality_narrowing(&target, l_ty, eq, env);
                }
            }
            BinaryOp::Eq | BinaryOp::Neq => {
                let eq = if matches!(op, BinaryOp::Eq) {
                    truthy
                } else {
                    !truthy
                };
                if self.apply_typeof_narrowing(left, right, eq, env) {
                    return;
                }
                if self.apply_typeof_narrowing(right, left, eq, env) {
                    return;
                }
                let l_ty = self.expr_types[left.0 as usize];
                let r_ty = self.expr_types[right.0 as usize];
                let r_nullish = matches!(self.store.get(r_ty), Ty::Null | Ty::Undefined);
                let l_nullish = matches!(self.store.get(l_ty), Ty::Null | Ty::Undefined);
                if r_nullish && let Some(target) = self.extract_binding_or_member(left) {
                    let cur = self.get_target_type(&target, env);
                    let next = if eq {
                        self.store.union([TypeStore::NULL, TypeStore::UNDEFINED])
                    } else {
                        self.store.remove_nullish(cur)
                    };
                    self.set_target_type(&target, next, env);
                } else if l_nullish && let Some(target) = self.extract_binding_or_member(right) {
                    let cur = self.get_target_type(&target, env);
                    let next = if eq {
                        self.store.union([TypeStore::NULL, TypeStore::UNDEFINED])
                    } else {
                        self.store.remove_nullish(cur)
                    };
                    self.set_target_type(&target, next, env);
                }
            }
            BinaryOp::Instanceof => {
                if let Some(target) = self.extract_binding_or_member(left)
                    && let Some(inst_ty) = self.resolve_ctor_instance(right)
                {
                    let cur = self.get_target_type(&target, env);
                    let next = if truthy {
                        inst_ty
                    } else {
                        self.exclude_assignable(cur, inst_ty)
                    };
                    self.set_target_type(&target, next, env);
                }
            }
            BinaryOp::In => {
                if let Expr::Str(prop_name) = self.hir.exprs[left.0 as usize].clone()
                    && let Some(target) = self.extract_binding_or_member(right)
                {
                    let cur = self.get_target_type(&target, env);
                    if let Ty::Union(members) = self.store.get(cur).clone() {
                        let kept: Vec<TypeId> = members
                            .into_iter()
                            .filter(|&m| {
                                let has =
                                    lookup_member_on_type(&mut self.store, m, &prop_name).is_some();
                                if truthy { has } else { !has }
                            })
                            .collect();
                        if !kept.is_empty() {
                            let next = self.store.union(kept);
                            self.set_target_type(&target, next, env);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn resolve_ctor_instance(&self, expr_id: ExprId) -> Option<TypeId> {
        if let Expr::Ident { ref_id } = self.hir.exprs[expr_id.0 as usize] {
            let r = &self.hir.references[ref_id.0 as usize];
            if let Some(b) = r.resolved
                && let Some(&inst) = self.class_instances.get(&b)
            {
                return Some(inst);
            }
            if r.resolved.is_none()
                && let Some(&inst) = self.builtins.ctor_instances.get(&r.name)
            {
                return Some(inst);
            }
        }
        None
    }

    fn apply_typeof_narrowing(
        &mut self,
        typeof_expr: ExprId,
        str_expr: ExprId,
        eq: bool,
        env: &mut FlowEnv,
    ) -> bool {
        let Expr::Unary {
            op: UnaryOp::Typeof,
            arg,
        } = self.hir.exprs[typeof_expr.0 as usize]
        else {
            return false;
        };
        let Expr::Str(tag) = self.hir.exprs[str_expr.0 as usize].clone() else {
            return false;
        };
        let Some(target) = self.extract_binding_or_member(arg) else {
            return false;
        };
        let cur = self.get_target_type(&target, env);
        let next = self.narrow_by_typeof(cur, &tag, eq);
        self.set_target_type(&target, next, env);
        true
    }

    fn narrow_by_typeof(&mut self, cur: TypeId, tag: &str, eq: bool) -> TypeId {
        let target_ty = match tag {
            "string" => TypeStore::STRING,
            "number" => TypeStore::NUMBER,
            "boolean" => TypeStore::BOOLEAN,
            "bigint" => TypeStore::BIGINT,
            "symbol" => TypeStore::SYMBOL,
            "undefined" => TypeStore::UNDEFINED,
            "function" => self.store.intern(Ty::Function(FnSig {
                params: vec![],
                rest_param: Some(TypeStore::UNKNOWN),
                ret: TypeStore::UNKNOWN,
            })),
            "object" => TypeStore::UNKNOWN,
            _ => return cur,
        };
        if matches!(self.store.get(cur), Ty::Unknown | Ty::Any | Ty::Dynamic(_)) {
            return if eq && tag != "object" {
                target_ty
            } else {
                cur
            };
        }
        if let Ty::Union(members) = self.store.get(cur).clone() {
            let kept: Vec<TypeId> = members
                .into_iter()
                .filter(|&m| {
                    let matches_tag = match tag {
                        "string" => matches!(self.store.get(m), Ty::String | Ty::StringLiteral(_)),
                        "number" => matches!(self.store.get(m), Ty::Number | Ty::NumberLiteral(_)),
                        "boolean" => matches!(self.store.get(m), Ty::Boolean | Ty::BoolLiteral(_)),
                        "bigint" => matches!(self.store.get(m), Ty::BigInt),
                        "symbol" => matches!(self.store.get(m), Ty::Symbol),
                        "undefined" => matches!(self.store.get(m), Ty::Undefined | Ty::Void),
                        "function" => {
                            matches!(self.store.get(m), Ty::Function(_) | Ty::Overloaded(_))
                        }
                        "object" => matches!(
                            self.store.get(m),
                            Ty::Object(_)
                                | Ty::Array(_)
                                | Ty::Tuple(_)
                                | Ty::Null
                                | Ty::Map(_, _)
                                | Ty::Set(_)
                                | Ty::Promise(_)
                        ),
                        _ => true,
                    };
                    if eq { matches_tag } else { !matches_tag }
                })
                .collect();
            return self.store.union(kept);
        }
        if eq && tag != "object" {
            if self.store.is_assignable(cur, target_ty) {
                cur
            } else {
                target_ty
            }
        } else {
            cur
        }
    }

    fn is_unit_type(&self, id: TypeId) -> bool {
        matches!(
            self.store.get(id),
            Ty::Null
                | Ty::Undefined
                | Ty::StringLiteral(_)
                | Ty::NumberLiteral(_)
                | Ty::BoolLiteral(_)
        )
    }

    fn apply_equality_narrowing(
        &mut self,
        target: &NarrowTarget,
        rhs: TypeId,
        eq: bool,
        env: &mut FlowEnv,
    ) {
        let rhs_is_unit = self.is_unit_type(rhs);
        if let NarrowTarget::Member(b, prop) = target {
            let base_ty = env.get_binding(*b);
            if let Ty::Union(members) = self.store.get(base_ty).clone() {
                let kept: Vec<TypeId> = members
                    .into_iter()
                    .filter(|&m| {
                        let Some(pt) = lookup_member_on_type(&mut self.store, m, prop) else {
                            return !eq;
                        };
                        if eq {
                            !self.store.is_disjoint(pt, rhs)
                        } else if rhs_is_unit {
                            pt != rhs
                        } else {
                            true
                        }
                    })
                    .collect();
                if !kept.is_empty() {
                    let narrowed_obj = self.store.union(kept);
                    env.narrow_binding(*b, narrowed_obj);
                }
            }
        }

        let cur = self.get_target_type(target, env);
        let next = if eq {
            if matches!(self.store.get(rhs), Ty::Null) {
                TypeStore::NULL
            } else if matches!(self.store.get(rhs), Ty::Undefined) {
                TypeStore::UNDEFINED
            } else if rhs_is_unit {
                rhs
            } else {
                cur
            }
        } else if matches!(self.store.get(rhs), Ty::Null) {
            self.store.remove_null(cur)
        } else if matches!(self.store.get(rhs), Ty::Undefined) {
            self.store.remove_undefined(cur)
        } else if rhs_is_unit {
            self.exclude_assignable(cur, rhs)
        } else {
            cur
        };
        self.set_target_type(target, next, env);
    }

    fn exclude_assignable(&mut self, cur: TypeId, excl: TypeId) -> TypeId {
        match self.store.get(cur).clone() {
            Ty::Union(members) => {
                let kept: Vec<TypeId> = members
                    .into_iter()
                    .filter(|&m| m != excl && !self.store.is_assignable(m, excl))
                    .collect();
                self.store.union(kept)
            }
            _ => {
                if cur == excl {
                    TypeStore::NEVER
                } else {
                    cur
                }
            }
        }
    }

    fn filter_array_type(&mut self, cur: TypeId) -> TypeId {
        match self.store.get(cur).clone() {
            Ty::Array(_) | Ty::Tuple(_) => cur,
            Ty::Union(members) => {
                let kept: Vec<TypeId> = members
                    .into_iter()
                    .filter(|&m| matches!(self.store.get(m), Ty::Array(_) | Ty::Tuple(_)))
                    .collect();
                if kept.is_empty() {
                    self.store.array(TypeStore::UNKNOWN)
                } else {
                    self.store.union(kept)
                }
            }
            _ => self.store.array(TypeStore::UNKNOWN),
        }
    }

    fn exclude_array_type(&mut self, cur: TypeId) -> TypeId {
        match self.store.get(cur).clone() {
            Ty::Union(members) => {
                let kept: Vec<TypeId> = members
                    .into_iter()
                    .filter(|&m| !matches!(self.store.get(m), Ty::Array(_) | Ty::Tuple(_)))
                    .collect();
                self.store.union(kept)
            }
            _ => cur,
        }
    }

    fn get_target_type(&mut self, target: &NarrowTarget, env: &FlowEnv) -> TypeId {
        match target {
            NarrowTarget::Binding(b) => env.get_binding(*b),
            NarrowTarget::Member(b, prop) => {
                if let Some(m) = env.get_member(*b, prop) {
                    return m;
                }
                let obj = env.get_binding(*b);
                lookup_member_on_type(&mut self.store, obj, prop).unwrap_or(TypeStore::UNKNOWN)
            }
        }
    }

    fn set_target_type(&mut self, target: &NarrowTarget, ty: TypeId, env: &mut FlowEnv) {
        match target {
            NarrowTarget::Binding(b) => env.narrow_binding(*b, ty),
            NarrowTarget::Member(b, prop) => env.narrow_member(*b, prop.clone(), ty),
        }
    }
}

enum NarrowTarget {
    Binding(BindingId),
    Member(BindingId, Box<str>),
}
