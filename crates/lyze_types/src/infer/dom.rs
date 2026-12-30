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
        "progress" => "HTMLProgressElement",
        "template" => "HTMLTemplateElement",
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
}
