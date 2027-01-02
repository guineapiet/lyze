use lyze_hir::ExprId;

use crate::heap::{ArrayFact, CollectionFact, HeapFact};

use super::super::{FlowEnv, InferCtx};

impl<'a> InferCtx<'a> {
    pub(super) fn is_readonly_builtin_call(&self, callee: ExprId) -> bool {
        let lyze_hir::Expr::Member { object, prop, .. } = &self.hir.exprs[callee.0 as usize] else {
            return false;
        };
        let lyze_hir::Expr::Ident { ref_id } = &self.hir.exprs[object.0 as usize] else {
            return false;
        };
        let r = &self.hir.references[ref_id.0 as usize];
        if r.resolved.is_some() {
            return false;
        }
        match r.name.as_ref() {
            "Object" => matches!(
                prop.as_ref(),
                "keys"
                    | "values"
                    | "entries"
                    | "is"
                    | "hasOwn"
                    | "isFrozen"
                    | "isSealed"
                    | "isExtensible"
                    | "getPrototypeOf"
                    | "getOwnPropertyNames"
                    | "getOwnPropertyDescriptor"
                    | "getOwnPropertySymbols"
            ),
            "Array" => prop.as_ref() == "isArray",
            "JSON" => prop.as_ref() == "stringify",
            "Reflect" => matches!(prop.as_ref(), "has" | "get" | "ownKeys"),
            _ => false,
        }
    }

    pub(in crate::infer) fn alloc_new_collection(
        &self,
        ctor_name: &str,
        args: &[ExprId],
        env: &mut FlowEnv,
    ) -> Option<HeapFact> {
        match ctor_name {
            "Map" => Some(HeapFact::Collection(CollectionFact::new_map())),
            "Set" => Some(HeapFact::Collection(CollectionFact::new_set())),
            "Array" => {
                if let Some(&arg0) = args.first()
                    && args.len() == 1
                    && let Some(nd) = self.store.as_num_domain(self.expr_types[arg0.0 as usize])
                {
                    return Some(HeapFact::Array(ArrayFact::sparse(nd)));
                }
                let _ = env;
                Some(HeapFact::Array(ArrayFact::literal(args.len())))
            }
            _ => None,
        }
    }
}
