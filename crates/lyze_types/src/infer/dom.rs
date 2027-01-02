use lyze_hir::ExprId;

use crate::stdlib_bridge::ensure_stdlib_nominal;
use crate::ty::{Ty, TypeId, TypeStore};

use super::InferCtx;

pub(crate) fn html_tag_to_interface_name(tag: &str) -> &'static str {
    match tag {
        "input" => "HTMLInputElement",
        "canvas" => "HTMLCanvasElement",
        "video" => "HTMLVideoElement",
        "audio" => "HTMLAudioElement",
        "iframe" => "HTMLIFrameElement",
        "button" => "HTMLButtonElement",
        "a" => "HTMLAnchorElement",
        "img" => "HTMLImageElement",
        "script" => "HTMLScriptElement",
        "select" => "HTMLSelectElement",
        "textarea" => "HTMLTextAreaElement",
        "form" => "HTMLFormElement",
        "div" => "HTMLDivElement",
        "span" => "HTMLSpanElement",
        "ul" => "HTMLUListElement",
        "ol" => "HTMLOListElement",
        "li" => "HTMLLIElement",
        "p" => "HTMLParagraphElement",
        "table" => "HTMLTableElement",
        "label" => "HTMLLabelElement",
        "pre" => "HTMLPreElement",
        "progress" => "HTMLProgressElement",
        "template" => "HTMLTemplateElement",
        "style" => "HTMLStyleElement",
        "head" => "HTMLHeadElement",
        "title" => "HTMLTitleElement",
        "link" => "HTMLLinkElement",
        "meta" => "HTMLMetaElement",
        "body" => "HTMLBodyElement",
        "dialog" => "HTMLDialogElement",
        "details" => "HTMLDetailsElement",
        "output" => "HTMLOutputElement",
        "picture" => "HTMLPictureElement",
        "source" => "HTMLSourceElement",
        "track" => "HTMLTrackElement",
        "slot" => "HTMLSlotElement",
        "meter" => "HTMLMeterElement",
        "fieldset" => "HTMLFieldSetElement",
        "legend" => "HTMLLegendElement",
        "optgroup" => "HTMLOptGroupElement",
        "option" => "HTMLOptionElement",
        "section" | "header" | "footer" | "main" | "nav" | "article" | "aside" | "h1" | "h2"
        | "h3" | "h4" | "h5" | "h6" => "HTMLElement",
        _ => "HTMLElement",
    }
}

pub(crate) fn is_valid_js_ident(name: &str) -> bool {
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == '_' || first == '$') {
        return false;
    }
    chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$')
}

impl<'a> InferCtx<'a> {
    pub(super) fn lookup_html_id_type(&mut self, id: &str) -> Option<TypeId> {
        let dom = self.options.html_dom.as_ref()?;
        let (_, tag, before_script_index) = dom
            .element_ids
            .iter()
            .find(|(elem_id, _, _)| elem_id.as_ref() == id)?;
        let visible = dom.is_module_or_defer
            || *before_script_index <= dom.script_index
            || self.in_fn_depth > 0;
        if !visible {
            return None;
        }
        let iface = html_tag_to_interface_name(tag);
        let tag_ty = ensure_stdlib_nominal(&mut self.store, iface);
        if self.options.strict {
            Some(self.store.union([tag_ty, TypeStore::NULL]))
        } else {
            Some(tag_ty)
        }
    }

    pub(in crate::infer) fn specialize_dom_event_for_receiver(
        &mut self,
        recv_ty: TypeId,
        base_event_ty: TypeId,
    ) -> TypeId {
        let Ty::Object(ro) = self.store.get(recv_ty) else {
            return base_event_ty;
        };
        let Some(r_nom) = ro.nominal else {
            return base_event_ty;
        };
        let recv_name = self.store.nominal_name(r_nom).to_owned();
        if recv_name == "FileReader"
            && let Some(ev_nom) = self.store.stdlib_nominal_by_name("FileReaderProgressEvent")
            && let Some(inst) = self.store.nominal_instance_ty(ev_nom)
        {
            return inst;
        }
        if self.options.strict {
            return base_event_ty;
        }
        let is_leaf_target = matches!(
            recv_name.as_str(),
            "FileReader"
                | "HTMLInputElement"
                | "HTMLTextAreaElement"
                | "HTMLSelectElement"
                | "HTMLImageElement"
                | "HTMLCanvasElement"
                | "HTMLAudioElement"
                | "HTMLVideoElement"
                | "HTMLButtonElement"
                | "XMLHttpRequest"
                | "WebSocket"
                | "Worker"
                | "MessagePort"
        );
        if !is_leaf_target {
            return base_event_ty;
        }
        let Ty::Object(eo) = self.store.get(base_event_ty) else {
            return base_event_ty;
        };
        let Some(ev_nom) = eo.nominal else {
            return base_event_ty;
        };
        self.store.object_full(
            vec![
                crate::ty::PropTy {
                    name: "target".into(),
                    ty: recv_ty,
                    optional: false,
                    readonly: true,
                    visibility: crate::ty::PropVisibility::Public,
                },
                crate::ty::PropTy {
                    name: "currentTarget".into(),
                    ty: recv_ty,
                    optional: false,
                    readonly: true,
                    visibility: crate::ty::PropVisibility::Public,
                },
            ],
            None,
            Some(ev_nom),
        )
    }

    pub(super) fn is_dom_parent_node_type(&self, ty: TypeId) -> bool {
        let Ty::Object(obj) = self.store.get(ty) else {
            return false;
        };
        let mut cur = obj.nominal;
        let mut depth = 0u8;
        while let Some(nom) = cur
            && depth < 16
        {
            if matches!(
                self.store.nominal_name(nom),
                "Document" | "DocumentFragment" | "ShadowRoot" | "Element"
            ) {
                return true;
            }
            cur = self.store.nominal_parent(nom);
            depth += 1;
        }
        false
    }

    pub(super) fn is_document_type(&self, ty: TypeId) -> bool {
        if let Ty::Object(obj) = self.store.get(ty)
            && let Some(nom) = obj.nominal
        {
            return self.store.nominal_name(nom) == "Document";
        }
        false
    }

    pub(super) fn is_canvas_type(&self, ty: TypeId) -> bool {
        if let Ty::Object(obj) = self.store.get(ty)
            && let Some(nom) = obj.nominal
        {
            return self.store.nominal_name(nom) == "HTMLCanvasElement";
        }
        false
    }

    pub(super) fn phase_aware_document_prop(
        &mut self,
        obj_ty: TypeId,
        prop: &str,
    ) -> Option<TypeId> {
        if self.options.strict || !self.is_document_type(obj_ty) {
            return None;
        }
        let safe_phase = self
            .options
            .html_dom
            .as_ref()
            .is_some_and(|dom| dom.is_module_or_defer || self.in_fn_depth > 0)
            || self.in_fn_depth > 0;
        if !safe_phase {
            return None;
        }
        match prop {
            "body" | "documentElement" => {
                Some(ensure_stdlib_nominal(&mut self.store, "HTMLElement"))
            }
            "head" => Some(ensure_stdlib_nominal(&mut self.store, "HTMLHeadElement")),
            _ => None,
        }
    }

    pub(super) fn canvas_context_type(&mut self, kind: &str) -> Option<TypeId> {
        let iface = match kind {
            "2d" => "CanvasRenderingContext2D",
            "webgl" => "WebGLRenderingContext",
            "webgl2" => "WebGL2RenderingContext",
            _ => return None,
        };
        let ctx_ty = ensure_stdlib_nominal(&mut self.store, iface);
        if self.options.strict {
            Some(self.store.union([ctx_ty, TypeStore::NULL]))
        } else {
            Some(ctx_ty)
        }
    }

    pub(super) fn expr_html_dom_scope(&self, expr_id: ExprId) -> Option<Vec<u32>> {
        if let Some(m) = self.expr_html_dom_matches.get(&expr_id) {
            return Some(m.clone());
        }
        if let lyze_hir::Expr::Ident { ref_id } = self.hir.exprs[expr_id.0 as usize]
            && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
            && let Some(m) = self.binding_html_dom_matches.get(&b)
        {
            return Some(m.clone());
        }
        None
    }

    fn resolve_html_tag_ty(&mut self, tag: &str) -> TypeId {
        let iface = html_tag_to_interface_name(tag);
        if self.store.stdlib_nominal_by_name(iface).is_some() {
            ensure_stdlib_nominal(&mut self.store, iface)
        } else {
            ensure_stdlib_nominal(&mut self.store, "HTMLElement")
        }
    }

    fn make_node_list_of(&mut self, elem_ty: TypeId) -> TypeId {
        let num = TypeStore::NUMBER;
        let void = TypeStore::VOID;
        let unknown = TypeStore::UNKNOWN;
        let elem_or_null = self.store.union([elem_ty, TypeStore::NULL]);
        let non_neg_int_dom = self
            .store
            .refined_number(crate::domain::NumDomain::non_negative_int());
        let cb = self.store.function(crate::ty::FnSig::simple(
            vec![
                crate::ty::ParamTy {
                    name: "value".into(),
                    ty: elem_ty,
                    optional: false,
                },
                crate::ty::ParamTy {
                    name: "key".into(),
                    ty: num,
                    optional: true,
                },
                crate::ty::ParamTy {
                    name: "parent".into(),
                    ty: unknown,
                    optional: true,
                },
            ],
            None,
            void,
        ));
        let item_fn = self.store.function(crate::ty::FnSig::simple(
            vec![crate::ty::ParamTy {
                name: "index".into(),
                ty: num,
                optional: false,
            }],
            None,
            elem_or_null,
        ));
        let for_each_fn = self.store.function(crate::ty::FnSig::simple(
            vec![
                crate::ty::ParamTy {
                    name: "callbackfn".into(),
                    ty: cb,
                    optional: false,
                },
                crate::ty::ParamTy {
                    name: "thisArg".into(),
                    ty: unknown,
                    optional: true,
                },
            ],
            None,
            void,
        ));
        let pair = self.store.intern(Ty::Tuple(vec![num, elem_ty]));
        let entries_iter = self.store.make_iterable_iterator(pair);
        let entries_fn = self
            .store
            .function(crate::ty::FnSig::simple(vec![], None, entries_iter));
        let keys_iter = self.store.make_iterable_iterator(num);
        let keys_fn = self
            .store
            .function(crate::ty::FnSig::simple(vec![], None, keys_iter));
        let values_iter = self.store.make_iterable_iterator(elem_ty);
        let values_fn = self
            .store
            .function(crate::ty::FnSig::simple(vec![], None, values_iter));
        let sym_iter = self.store.make_iterator(elem_ty);
        let iter_fn = self
            .store
            .function(crate::ty::FnSig::simple(vec![], None, sym_iter));
        let nom = self
            .store
            .stdlib_nominal_by_name("NodeListOf")
            .unwrap_or_else(|| self.store.new_stdlib_nominal("NodeListOf", None));
        let prop = |name: &str, ty: TypeId| crate::ty::PropTy {
            name: name.into(),
            ty,
            optional: false,
            readonly: false,
            visibility: crate::ty::PropVisibility::Public,
        };
        self.store.object_with_init(
            vec![
                prop("length", non_neg_int_dom),
                prop("item", item_fn),
                prop("forEach", for_each_fn),
                prop("entries", entries_fn),
                prop("keys", keys_fn),
                prop("values", values_fn),
                prop("[Symbol.iterator]", iter_fn),
            ],
            None,
            Some(elem_ty),
            Some(nom),
            Vec::new(),
            false,
        )
    }

    pub(super) fn static_query_selector_type(
        &mut self,
        selector: &str,
        scope_roots: Option<&[u32]>,
    ) -> Option<TypeId> {
        let dom = self.options.html_dom.as_ref()?.clone();
        if dom.dom_elements.is_empty() {
            return None;
        }
        let visible_only = if dom.is_module_or_defer || self.in_fn_depth > 0 {
            None
        } else {
            Some(dom.script_index)
        };
        let (matched_indices, guaranteed) = if let Some(roots) = scope_roots {
            if roots.is_empty() {
                return None;
            }
            let mut all_indices = Vec::new();
            let mut every_root_matches = true;
            for &r_idx in roots {
                let m = super::dom_selector::match_selector_indices(
                    &dom.dom_elements,
                    selector,
                    visible_only,
                    Some(r_idx),
                )?;
                if m.is_empty() {
                    every_root_matches = false;
                } else {
                    all_indices.extend(m);
                }
            }
            (all_indices, every_root_matches)
        } else {
            let m = super::dom_selector::match_selector_indices(
                &dom.dom_elements,
                selector,
                visible_only,
                None,
            )?;
            let non_empty = !m.is_empty();
            (m, non_empty)
        };
        if matched_indices.is_empty() {
            return None;
        }
        let mut tys = Vec::with_capacity(matched_indices.len());
        for idx in matched_indices {
            if let Some(el) = dom.dom_elements.get(idx as usize) {
                tys.push(self.resolve_html_tag_ty(&el.tag));
            }
        }
        if tys.is_empty() {
            return None;
        }
        let elem_ty = self.store.union(tys);
        if self.options.strict || !guaranteed {
            Some(self.store.union([elem_ty, TypeStore::NULL]))
        } else {
            Some(elem_ty)
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn try_infer_static_dom_query(
        &mut self,
        expr_id: ExprId,
        callee: ExprId,
        receiver: ExprId,
        recv_ty: TypeId,
        prop: &str,
        args: &[ExprId],
        env: &mut super::FlowEnv,
    ) -> Option<TypeId> {
        let &arg0 = args.first()?;
        let lyze_hir::Expr::Str(tag) = self.hir.exprs[arg0.0 as usize].clone() else {
            return None;
        };
        let is_document = matches!(
            &self.hir.exprs[receiver.0 as usize],
            lyze_hir::Expr::Ident { ref_id }
                if &*self.hir.references[ref_id.0 as usize].name == "document"
                    && self.hir.references[ref_id.0 as usize].resolved.is_none()
        );
        if is_document
            && matches!(
                prop,
                "createElement" | "querySelector" | "querySelectorAll" | "getElementById"
            )
        {
            let _ = self.infer_expr(arg0, env, None);
            for &extra in args.iter().skip(1) {
                let _ = self.infer_expr(extra, env, None);
            }
            if let Some(mty) =
                crate::builtins::lookup_member_on_type(&mut self.store, recv_ty, prop)
            {
                self.record_expr(callee, mty);
            }
            if prop == "getElementById" {
                if let Some(elem_ty) = self.lookup_html_id_type(&tag) {
                    return Some(elem_ty);
                }
            } else if prop == "querySelectorAll" {
                if let Some((matched, list_ty)) = self.static_query_selector_all_matches(&tag) {
                    self.expr_html_dom_matches.insert(expr_id, matched);
                    return Some(list_ty);
                }
            } else if prop == "querySelector" {
                if let Some(elem_ty) = self.static_query_selector_type(&tag, None) {
                    return Some(elem_ty);
                }
                if let Some(id) = tag.strip_prefix('#')
                    && !id.is_empty()
                    && !id.contains([' ', '.', '>', '+', '~', '[', ':', ','])
                    && let Some(elem_ty) = self.lookup_html_id_type(id)
                {
                    return Some(elem_ty);
                }
                if let Some(elem_ty) =
                    crate::stdlib_bridge::tag_name_element_type(&mut self.store, &tag)
                {
                    return Some(self.store.union([elem_ty, TypeStore::NULL]));
                }
            } else if let Some(elem_ty) =
                crate::stdlib_bridge::tag_name_element_type(&mut self.store, &tag)
            {
                return Some(elem_ty);
            }
            return None;
        }
        if prop == "querySelector"
            && let Some(scope_roots) = self.expr_html_dom_scope(receiver)
        {
            let _ = self.infer_expr(arg0, env, None);
            for &extra in args.iter().skip(1) {
                let _ = self.infer_expr(extra, env, None);
            }
            if let Some(mty) =
                crate::builtins::lookup_member_on_type(&mut self.store, recv_ty, prop)
            {
                self.record_expr(callee, mty);
            }
            if let Some(elem_ty) = self.static_query_selector_type(&tag, Some(&scope_roots)) {
                return Some(elem_ty);
            }
        }
        if matches!(prop, "querySelector" | "querySelectorAll")
            && self.is_dom_parent_node_type(recv_ty)
            && !tag.is_empty()
            && tag.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
            && let Some(elem_ty) =
                crate::stdlib_bridge::tag_name_element_type(&mut self.store, &tag).or_else(|| {
                    crate::stdlib_bridge::svg_tag_name_element_type(&mut self.store, &tag)
                })
        {
            let _ = self.infer_expr(arg0, env, None);
            for &extra in args.iter().skip(1) {
                let _ = self.infer_expr(extra, env, None);
            }
            if let Some(mty) =
                crate::builtins::lookup_member_on_type(&mut self.store, recv_ty, prop)
            {
                self.record_expr(callee, mty);
            }
            return Some(if prop == "querySelector" {
                self.store.union([elem_ty, TypeStore::NULL])
            } else {
                self.make_node_list_of(elem_ty)
            });
        }
        None
    }

    pub(super) fn propagate_dom_matches_to_callback(
        &mut self,
        receiver: ExprId,
        prop: &str,
        arg0: ExprId,
    ) {
        if !matches!(prop, "forEach" | "map") {
            return;
        }
        let Some(matches) = self.expr_html_dom_scope(receiver) else {
            return;
        };
        let target_b = match &self.hir.exprs[arg0.0 as usize] {
            lyze_hir::Expr::Function(func) => func.params.first().and_then(|p| p.binding),
            lyze_hir::Expr::Ident { ref_id } => self.hir.references[ref_id.0 as usize]
                .resolved
                .and_then(|fn_b| {
                    let ref_count = self
                        .hir
                        .references
                        .iter()
                        .filter(|r| r.resolved == Some(fn_b))
                        .count();
                    if ref_count != 1 {
                        return None;
                    }
                    self.lifecycle_frames
                        .iter()
                        .rev()
                        .find_map(|f| f.fn_decls.get(&fn_b))
                        .and_then(|func| func.params.first().and_then(|p| p.binding))
                }),
            _ => None,
        };
        if let Some(b) = target_b {
            self.binding_html_dom_matches.insert(b, matches);
        }
    }

    pub(super) fn static_query_selector_all_matches(
        &mut self,
        selector: &str,
    ) -> Option<(Vec<u32>, TypeId)> {
        let dom = self.options.html_dom.as_ref()?.clone();
        if dom.dom_elements.is_empty() {
            return None;
        }
        let visible_only = if dom.is_module_or_defer || self.in_fn_depth > 0 {
            None
        } else {
            Some(dom.script_index)
        };
        let matched = super::dom_selector::match_selector_indices(
            &dom.dom_elements,
            selector,
            visible_only,
            None,
        )?;
        if matched.is_empty() {
            return None;
        }
        let mut tys = Vec::with_capacity(matched.len());
        for &idx in &matched {
            if let Some(el) = dom.dom_elements.get(idx as usize) {
                tys.push(self.resolve_html_tag_ty(&el.tag));
            }
        }
        if tys.is_empty() {
            return None;
        }
        let elem_ty = self.store.union(tys);
        let list_ty = self.make_node_list_of(elem_ty);
        Some((matched, list_ty))
    }
}
