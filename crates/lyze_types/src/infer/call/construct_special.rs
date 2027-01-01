use lyze_hir::{Expr, ExprId};

use crate::infer::{FlowEnv, InferCtx};
use crate::ty::{ArityMode, CallableTy, FnSig, ParamTy, Ty, TypeId, TypeStore};

fn collect_stmt_subtree(
    hir: &lyze_hir::HirUnit,
    sid: lyze_hir::StmtId,
    out: &mut rustc_hash::FxHashSet<ExprId>,
) {
    match &hir.stmts[sid.0 as usize] {
        lyze_hir::Stmt::Expr(e) | lyze_hir::Stmt::Throw(e) => collect_expr_subtree(hir, *e, out),
        lyze_hir::Stmt::Return(Some(e)) => collect_expr_subtree(hir, *e, out),
        lyze_hir::Stmt::VarDecl { declarators, .. } => {
            for d in declarators {
                if let Some(e) = d.init {
                    collect_expr_subtree(hir, e, out);
                }
            }
        }
        lyze_hir::Stmt::Block(stmts) => {
            for &s in stmts {
                collect_stmt_subtree(hir, s, out);
            }
        }
        lyze_hir::Stmt::If {
            test,
            consequent,
            alternate,
        } => {
            collect_expr_subtree(hir, *test, out);
            collect_stmt_subtree(hir, *consequent, out);
            if let Some(a) = alternate {
                collect_stmt_subtree(hir, *a, out);
            }
        }
        lyze_hir::Stmt::While { test, body } | lyze_hir::Stmt::DoWhile { body, test } => {
            collect_expr_subtree(hir, *test, out);
            collect_stmt_subtree(hir, *body, out);
        }
        lyze_hir::Stmt::For {
            init,
            test,
            update,
            body,
        } => {
            if let Some(i) = init {
                collect_stmt_subtree(hir, *i, out);
            }
            if let Some(t) = test {
                collect_expr_subtree(hir, *t, out);
            }
            if let Some(u) = update {
                collect_expr_subtree(hir, *u, out);
            }
            collect_stmt_subtree(hir, *body, out);
        }
        lyze_hir::Stmt::ForOf { right, body, .. } | lyze_hir::Stmt::ForIn { right, body, .. } => {
            collect_expr_subtree(hir, *right, out);
            collect_stmt_subtree(hir, *body, out);
        }
        lyze_hir::Stmt::Switch {
            discriminant,
            cases,
        } => {
            collect_expr_subtree(hir, *discriminant, out);
            for c in cases {
                if let Some(t) = c.test {
                    collect_expr_subtree(hir, t, out);
                }
                for &s in &c.stmts {
                    collect_stmt_subtree(hir, s, out);
                }
            }
        }
        lyze_hir::Stmt::Try {
            block,
            catch_body,
            finally_body,
            ..
        } => {
            for &s in block {
                collect_stmt_subtree(hir, s, out);
            }
            if let Some(cb) = catch_body {
                for &s in cb {
                    collect_stmt_subtree(hir, s, out);
                }
            }
            if let Some(fb) = finally_body {
                for &s in fb {
                    collect_stmt_subtree(hir, s, out);
                }
            }
        }
        lyze_hir::Stmt::Labeled { body, .. } => collect_stmt_subtree(hir, *body, out),
        lyze_hir::Stmt::FunctionDecl(f) => {
            for &s in &f.body {
                collect_stmt_subtree(hir, s, out);
            }
        }
        _ => {}
    }
}

fn collect_expr_subtree(
    hir: &lyze_hir::HirUnit,
    eid: ExprId,
    out: &mut rustc_hash::FxHashSet<ExprId>,
) {
    if !out.insert(eid) {
        return;
    }
    match &hir.exprs[eid.0 as usize] {
        Expr::Object(props) => {
            for p in props {
                match p {
                    lyze_hir::ObjectProp::Prop { value, .. }
                    | lyze_hir::ObjectProp::Spread(value) => collect_expr_subtree(hir, *value, out),
                    lyze_hir::ObjectProp::Computed { key, value } => {
                        collect_expr_subtree(hir, *key, out);
                        collect_expr_subtree(hir, *value, out);
                    }
                }
            }
        }
        Expr::Array(items) => {
            for item in items {
                match item {
                    lyze_hir::ArrayItem::Expr(e) | lyze_hir::ArrayItem::Spread(e) => {
                        collect_expr_subtree(hir, *e, out);
                    }
                }
            }
        }
        Expr::Template { exprs, .. } | Expr::Sequence(exprs) => {
            for &e in exprs {
                collect_expr_subtree(hir, e, out);
            }
        }
        Expr::Member { object, .. } | Expr::Await(object) | Expr::Unary { arg: object, .. } => {
            collect_expr_subtree(hir, *object, out);
        }
        Expr::Index { object, index, .. } => {
            collect_expr_subtree(hir, *object, out);
            collect_expr_subtree(hir, *index, out);
        }
        Expr::Call { callee, args, .. } | Expr::New { callee, args } => {
            collect_expr_subtree(hir, *callee, out);
            for a in args {
                collect_expr_subtree(hir, a.expr_id(), out);
            }
        }
        Expr::Binary { left, right, .. } | Expr::Logical { left, right, .. } => {
            collect_expr_subtree(hir, *left, out);
            collect_expr_subtree(hir, *right, out);
        }
        Expr::Conditional {
            test,
            consequent,
            alternate,
        } => {
            collect_expr_subtree(hir, *test, out);
            collect_expr_subtree(hir, *consequent, out);
            collect_expr_subtree(hir, *alternate, out);
        }
        Expr::Assign { target, value, .. } => {
            if let lyze_hir::AssignTarget::Member { object, .. } = target {
                collect_expr_subtree(hir, *object, out);
            }
            collect_expr_subtree(hir, *value, out);
        }
        Expr::Update {
            member: Some((object, _)),
            ..
        } => collect_expr_subtree(hir, *object, out),
        Expr::Yield { arg: Some(e), .. } => collect_expr_subtree(hir, *e, out),
        Expr::Function(f) => {
            for &s in &f.body {
                collect_stmt_subtree(hir, s, out);
            }
        }
        _ => {}
    }
}

impl<'a> InferCtx<'a> {
    pub(super) fn try_infer_promise_new(
        &mut self,
        callee: ExprId,
        args: &[ExprId],
        env: &mut FlowEnv,
        expected: Option<TypeId>,
    ) -> Option<TypeId> {
        let &exec_expr = args.first()?;
        let Expr::Function(exec_fn) = self.hir.exprs[exec_expr.0 as usize].clone() else {
            return None;
        };
        let expected_inner = expected.and_then(|exp| match self.store.get(exp) {
            Ty::Promise(inner) if !matches!(self.store.get(*inner), Ty::Unknown | Ty::Never) => {
                Some(*inner)
            }
            _ => None,
        });
        let resolve_binding = exec_fn.params.first().and_then(|p| p.binding);
        let only_zero_arg_resolve =
            resolve_binding.is_some_and(|rb| self.fn_calls_binding_zero_arg_only(&exec_fn, rb));
        let resolve_inner = expected_inner.unwrap_or(if only_zero_arg_resolve {
            TypeStore::VOID
        } else {
            TypeStore::UNKNOWN
        });
        let resolve_sig = FnSig::simple(
            vec![ParamTy {
                name: "value".into(),
                ty: if only_zero_arg_resolve {
                    TypeStore::VOID
                } else {
                    resolve_inner
                },
                optional: true,
            }],
            None,
            TypeStore::VOID,
        );
        let resolve_ty = self.store.function(resolve_sig);
        let reject_sig = FnSig::simple(
            vec![ParamTy {
                name: "reason".into(),
                ty: TypeStore::DYNAMIC_PARAM,
                optional: true,
            }],
            None,
            TypeStore::VOID,
        );
        let reject_ty = self.store.function(reject_sig);
        let ctx_sig = FnSig::simple(
            vec![
                ParamTy {
                    name: "resolve".into(),
                    ty: resolve_ty,
                    optional: false,
                },
                ParamTy {
                    name: "reject".into(),
                    ty: reject_ty,
                    optional: false,
                },
            ],
            None,
            TypeStore::VOID,
        );
        let exec_ty = self.infer_sync_callback(&exec_fn, env, Some(&ctx_sig));
        self.record_expr(exec_expr, exec_ty);
        for &extra in args.iter().skip(1) {
            let _ = self.infer_expr(extra, env, None);
        }
        if let Some(&g_ty) = self.globals.get("Promise") {
            self.record_expr(callee, g_ty);
        }
        let inferred_inner = if resolve_inner != TypeStore::UNKNOWN {
            resolve_inner
        } else if let Some(rb) = resolve_binding {
            let mut body_exprs = rustc_hash::FxHashSet::default();
            for &s in &exec_fn.body {
                collect_stmt_subtree(self.hir, s, &mut body_exprs);
            }
            if let Some(eb) = exec_fn.expr_body {
                collect_expr_subtree(self.hir, eb, &mut body_exprs);
            }
            let mut resolved_tys = Vec::new();
            let mut consumed_resolve_ids = rustc_hash::FxHashSet::default();
            let mut escaped = false;
            for &eid in &body_exprs {
                if let Expr::Call {
                    callee: c, args: a, ..
                } = &self.hir.exprs[eid.0 as usize]
                {
                    if let Expr::Ident { ref_id } = &self.hir.exprs[c.0 as usize]
                        && self.hir.references[ref_id.0 as usize].resolved == Some(rb)
                    {
                        consumed_resolve_ids.insert(*c);
                        if let Some(first) = a.first() {
                            let t = self.expr_types[first.expr_id().0 as usize];
                            if t != TypeStore::UNKNOWN && t != TypeStore::ERROR {
                                let unwrapped = match self.store.get(t) {
                                    Ty::Promise(inner) => *inner,
                                    _ => self.store.widen_union_literals(t),
                                };
                                resolved_tys.push(unwrapped);
                            } else {
                                escaped = true;
                            }
                        } else {
                            resolved_tys.push(TypeStore::VOID);
                        }
                    } else if let Expr::Member {
                        object: arr, prop, ..
                    } = &self.hir.exprs[c.0 as usize]
                        && matches!(prop.as_ref(), "push" | "unshift")
                    {
                        let arr_ty = self.expr_types[arr.0 as usize];
                        if let Some(elem_ty) = self.store.iterable_elem_ty(arr_ty) {
                            let elem_ty = self.store.hydrate_nominal_object(elem_ty);
                            for arg in a {
                                let ae = arg.expr_id();
                                if let Expr::Ident { ref_id } = &self.hir.exprs[ae.0 as usize]
                                    && self.hir.references[ref_id.0 as usize].resolved == Some(rb)
                                    && let Ty::Callable(cb) = self.store.get(elem_ty)
                                    && let Some(sig) = cb.call_sigs.first()
                                    && let Some(p0) = sig.params.first()
                                    && p0.ty != TypeStore::UNKNOWN
                                    && p0.ty != TypeStore::ERROR
                                {
                                    consumed_resolve_ids.insert(ae);
                                    let unwrapped = match self.store.get(p0.ty) {
                                        Ty::Promise(inner) => *inner,
                                        _ => p0.ty,
                                    };
                                    resolved_tys.push(unwrapped);
                                } else if let Expr::Object(props) = &self.hir.exprs[ae.0 as usize]
                                    && let Ty::Object(obj) = self.store.get(elem_ty)
                                {
                                    for p in props {
                                        if let lyze_hir::ObjectProp::Prop { key, value, .. } = p
                                            && let Expr::Ident { ref_id } =
                                                &self.hir.exprs[value.0 as usize]
                                            && self.hir.references[ref_id.0 as usize].resolved
                                                == Some(rb)
                                            && let Some(op) = obj
                                                .properties
                                                .iter()
                                                .find(|op| op.name.as_ref() == key.as_ref())
                                            && let Ty::Callable(cb) = self.store.get(op.ty)
                                            && let Some(sig) = cb.call_sigs.first()
                                            && let Some(p0) = sig.params.first()
                                            && p0.ty != TypeStore::UNKNOWN
                                            && p0.ty != TypeStore::ERROR
                                        {
                                            consumed_resolve_ids.insert(*value);
                                            let unwrapped = match self.store.get(p0.ty) {
                                                Ty::Promise(inner) => *inner,
                                                _ => p0.ty,
                                            };
                                            resolved_tys.push(unwrapped);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            for &eid in &body_exprs {
                if !consumed_resolve_ids.contains(&eid)
                    && let Expr::Ident { ref_id } = &self.hir.exprs[eid.0 as usize]
                    && self.hir.references[ref_id.0 as usize].resolved == Some(rb)
                {
                    escaped = true;
                }
            }
            if !resolved_tys.is_empty() && (!escaped || !self.options.strict) {
                self.store.union(resolved_tys)
            } else if self.options.strict {
                TypeStore::UNKNOWN
            } else {
                TypeStore::DYNAMIC_UNRESOLVED
            }
        } else if self.options.strict {
            TypeStore::UNKNOWN
        } else {
            TypeStore::DYNAMIC_UNRESOLVED
        };
        Some(self.store.promise(inferred_inner))
    }

    fn find_const_object_init(&self, target: lyze_hir::BindingId) -> Option<ExprId> {
        for stmt in &self.hir.stmts {
            if let lyze_hir::Stmt::VarDecl { declarators, .. } = stmt {
                for decl in declarators {
                    if let lyze_hir::Pattern::Ident(b) = decl.pattern
                        && b == target
                        && let Some(init) = decl.init
                        && matches!(self.hir.exprs[init.0 as usize], Expr::Object(_))
                    {
                        return Some(init);
                    }
                }
            }
        }
        None
    }

    pub(super) fn infer_proxy_new_with_context(
        &mut self,
        callee: ExprId,
        args: &[ExprId],
        env: &mut FlowEnv,
    ) -> Option<TypeId> {
        let &target_expr = args.first()?;
        let target_ty = self.infer_expr(target_expr, env, None);
        let handler_ctx = self.build_proxy_handler_ctx(target_ty);
        let handler_expr = args.get(1).copied();
        let (effective_handler_expr, handler_ty) = if let Some(he) = handler_expr {
            if let Expr::Ident { ref_id } = self.hir.exprs[he.0 as usize]
                && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                && matches!(
                    self.hir.bindings[b.0 as usize].kind,
                    lyze_hir::BindingKind::Const
                )
                && let Some(init_eid) = self.find_const_object_init(b)
            {
                let mut subtree = rustc_hash::FxHashSet::default();
                collect_expr_subtree(self.hir, init_eid, &mut subtree);
                self.diagnostics.retain(|d| !subtree.contains(&d.expr));
                if let Some(cert) = self.proof_cert.as_mut() {
                    cert.escape_hatches
                        .retain(|r| !r.expr.is_some_and(|e| subtree.contains(&e)));
                }
                let updated = self.infer_expr(init_eid, env, Some(handler_ctx));
                self.define_binding_both(env, b, updated);
                self.record_expr(he, updated);
                (Some(init_eid), Some(updated))
            } else {
                (Some(he), Some(self.infer_expr(he, env, Some(handler_ctx))))
            }
        } else {
            (None, None)
        };
        for &extra in args.iter().skip(2) {
            let _ = self.infer_expr(extra, env, None);
        }
        if let Some(&g_ty) = self.globals.get("Proxy") {
            self.record_expr(callee, g_ty);
        }
        let mut proxy_arg_tys = vec![target_ty];
        if let Some(ht) = handler_ty {
            proxy_arg_tys.push(ht);
        }
        self.check_weak_or_proxy_ctor("Proxy", args, &proxy_arg_tys);
        let apply_ret = handler_ty.and_then(|ht| {
            let apply_m = crate::builtins::lookup_member_on_type(&mut self.store, ht, "apply")?;
            if let Ty::Callable(c) = self.store.get(apply_m)
                && let Some(sig) = c.call_sigs.first()
            {
                let r = sig.ret;
                return Some(if matches!(self.store.get(r), Ty::Void | Ty::Unknown) {
                    TypeStore::DYNAMIC_UNRESOLVED
                } else {
                    r
                });
            }
            None
        });
        let mut delegated_props = Vec::new();
        if let Some(he) = effective_handler_expr
            && let Expr::Object(hprops) = &self.hir.exprs[he.0 as usize]
        {
            for hp in hprops {
                if let lyze_hir::ObjectProp::Prop { key, value } = hp
                    && key.as_ref() == "get"
                    && let Expr::Function(get_fn) = &self.hir.exprs[value.0 as usize]
                    && let Some(delegate_ty) = self.extract_reflect_get_delegate(get_fn, env)
                {
                    match self.store.get(delegate_ty) {
                        Ty::Object(o) => delegated_props.extend(o.properties.clone()),
                        Ty::Callable(c) => {
                            delegated_props.extend(c.static_props.clone());
                        }
                        _ => {}
                    }
                }
            }
        }
        if let Some(ret_ty) = apply_ret {
            let mut call_sig = FnSig::simple(vec![], Some(TypeStore::DYNAMIC_PARAM), ret_ty);
            call_sig.arity = ArityMode::PlainJs;
            call_sig.summary = None;
            let mut static_props = delegated_props;
            let mut nominal = None;
            match self.store.get(target_ty) {
                Ty::Callable(c) => {
                    static_props.extend(c.static_props.clone());
                    nominal = c.nominal;
                }
                Ty::Object(o) => {
                    static_props.extend(o.properties.clone());
                    nominal = o.nominal;
                }
                _ => {}
            }
            return Some(self.store.callable(CallableTy {
                call_sigs: vec![call_sig],
                ctor_sigs: Vec::new(),
                is_abstract_ctor: false,
                static_props,
                prototype_ty: None,
                nominal,
                open: true,
            }));
        }
        if let Ty::Callable(mut c) = self.store.get(target_ty).clone() {
            c.static_props.extend(delegated_props);
            c.open = true;
            return Some(self.store.callable(c));
        }
        if let Ty::Object(mut o) = self.store.get(target_ty).clone() {
            o.properties.extend(delegated_props);
            o.open = true;
            return Some(self.store.intern(Ty::Object(o)));
        }
        if delegated_props.is_empty() && matches!(self.store.get(target_ty), Ty::TypeParam(_)) {
            return Some(target_ty);
        }
        Some(self.store.open_object(delegated_props, None, None))
    }

    fn build_proxy_handler_ctx(&mut self, target_ty: TypeId) -> TypeId {
        let str_or_sym = self.store.union([TypeStore::STRING, TypeStore::SYMBOL]);
        let key_arr = self.store.array(str_or_sym);
        let opt_prop = |name: &str, ty: TypeId| crate::ty::PropTy {
            name: name.into(),
            ty,
            optional: true,
            readonly: false,
            visibility: crate::ty::PropVisibility::Public,
        };
        let p = |name: &str, ty: TypeId| ParamTy {
            name: name.into(),
            ty,
            optional: false,
        };
        let get_fn = self.store.function(FnSig::simple(
            vec![
                p("target", target_ty),
                p("prop", str_or_sym),
                ParamTy {
                    name: "receiver".into(),
                    ty: TypeStore::UNKNOWN,
                    optional: true,
                },
            ],
            None,
            TypeStore::UNKNOWN,
        ));
        let set_fn = self.store.function(FnSig::simple(
            vec![
                p("target", target_ty),
                p("prop", str_or_sym),
                p("value", TypeStore::UNKNOWN),
                ParamTy {
                    name: "receiver".into(),
                    ty: TypeStore::UNKNOWN,
                    optional: true,
                },
            ],
            None,
            TypeStore::BOOLEAN,
        ));
        let has_fn = self.store.function(FnSig::simple(
            vec![p("target", target_ty), p("prop", str_or_sym)],
            None,
            TypeStore::BOOLEAN,
        ));
        let delete_fn = self.store.function(FnSig::simple(
            vec![p("target", target_ty), p("prop", str_or_sym)],
            None,
            TypeStore::BOOLEAN,
        ));
        let own_keys_fn =
            self.store
                .function(FnSig::simple(vec![p("target", target_ty)], None, key_arr));
        let desc_fn = self.store.function(FnSig::simple(
            vec![p("target", target_ty), p("prop", str_or_sym)],
            None,
            TypeStore::UNKNOWN,
        ));
        self.store.object(vec![
            opt_prop("get", get_fn),
            opt_prop("set", set_fn),
            opt_prop("has", has_fn),
            opt_prop("deleteProperty", delete_fn),
            opt_prop("ownKeys", own_keys_fn),
            opt_prop("getOwnPropertyDescriptor", desc_fn),
        ])
    }

    fn fn_calls_binding_zero_arg_only(
        &self,
        func: &lyze_hir::FunctionData,
        binding: lyze_hir::BindingId,
    ) -> bool {
        let mut saw_zero = false;
        let mut ok = true;
        if let Some(e) = func.expr_body {
            self.scan_zero_arg_calls_in_expr(e, binding, &mut saw_zero, &mut ok);
        }
        self.scan_zero_arg_calls_in_stmts(&func.body, binding, &mut saw_zero, &mut ok);
        saw_zero && ok
    }

    fn scan_zero_arg_calls_in_stmts(
        &self,
        stmts: &[lyze_hir::StmtId],
        binding: lyze_hir::BindingId,
        saw_zero: &mut bool,
        ok: &mut bool,
    ) {
        for &sid in stmts {
            if !*ok {
                return;
            }
            match &self.hir.stmts[sid.0 as usize] {
                lyze_hir::Stmt::Expr(e) | lyze_hir::Stmt::Return(Some(e)) => {
                    self.scan_zero_arg_calls_in_expr(*e, binding, saw_zero, ok);
                }
                lyze_hir::Stmt::Block(ss) => {
                    self.scan_zero_arg_calls_in_stmts(ss, binding, saw_zero, ok);
                }
                lyze_hir::Stmt::If {
                    consequent,
                    alternate,
                    ..
                } => {
                    self.scan_zero_arg_calls_in_stmts(&[*consequent], binding, saw_zero, ok);
                    if let Some(a) = alternate {
                        self.scan_zero_arg_calls_in_stmts(&[*a], binding, saw_zero, ok);
                    }
                }
                lyze_hir::Stmt::VarDecl { declarators, .. } => {
                    for d in declarators {
                        if let Some(init) = d.init {
                            self.scan_zero_arg_calls_in_expr(init, binding, saw_zero, ok);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn scan_zero_arg_calls_in_expr(
        &self,
        eid: ExprId,
        binding: lyze_hir::BindingId,
        saw_zero: &mut bool,
        ok: &mut bool,
    ) {
        if !*ok {
            return;
        }
        match &self.hir.exprs[eid.0 as usize] {
            Expr::Call { callee, args, .. } => {
                if let Expr::Ident { ref_id } = self.hir.exprs[callee.0 as usize]
                    && self.hir.references[ref_id.0 as usize].resolved == Some(binding)
                {
                    if args.is_empty() {
                        *saw_zero = true;
                    } else {
                        *ok = false;
                    }
                    return;
                }
                self.scan_zero_arg_calls_in_expr(*callee, binding, saw_zero, ok);
                for &a in args {
                    self.scan_zero_arg_calls_in_expr(a.expr_id(), binding, saw_zero, ok);
                }
            }
            Expr::Ident { ref_id } => {
                if self.hir.references[ref_id.0 as usize].resolved == Some(binding) {
                    *ok = false;
                }
            }
            Expr::Function(f) => {
                if let Some(e) = f.expr_body {
                    self.scan_zero_arg_calls_in_expr(e, binding, saw_zero, ok);
                }
                self.scan_zero_arg_calls_in_stmts(&f.body, binding, saw_zero, ok);
            }
            _ => {}
        }
    }

    fn extract_reflect_get_delegate(
        &self,
        func: &lyze_hir::FunctionData,
        env: &FlowEnv,
    ) -> Option<TypeId> {
        for &sid in &func.body {
            if let lyze_hir::Stmt::Return(Some(eid)) = self.hir.stmts[sid.0 as usize]
                && let Expr::Call { callee, args, .. } = &self.hir.exprs[eid.0 as usize]
                && let Expr::Member { object, prop, .. } = &self.hir.exprs[callee.0 as usize]
                && prop.as_ref() == "get"
                && let Expr::Ident { ref_id } = &self.hir.exprs[object.0 as usize]
                && self.hir.references[ref_id.0 as usize].name.as_ref() == "Reflect"
                && let Some(&arg0) = args.first()
            {
                let ae = arg0.expr_id();
                if let Expr::Ident { ref_id } = &self.hir.exprs[ae.0 as usize]
                    && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                {
                    let ty = env.get_binding(b);
                    if !matches!(self.store.get(ty), Ty::Unknown) {
                        return Some(ty);
                    }
                }
            }
        }
        None
    }
}
