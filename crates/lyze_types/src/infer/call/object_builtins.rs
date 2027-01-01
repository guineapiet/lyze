use lyze_hir::{Expr, ExprId};

use crate::builtins::lookup_member_on_type;
use crate::ty::{PropTy, PropVisibility, Ty, TypeId, TypeStore};

use crate::infer::{FlowEnv, InferCtx, TypeDiagCode};

use super::special::MethodTarget;

impl<'a> InferCtx<'a> {
    pub(super) fn try_infer_object_or_dom_node_method(
        &mut self,
        target: MethodTarget<'_>,
        args: &[ExprId],
        env: &mut FlowEnv,
    ) -> Option<TypeId> {
        let MethodTarget {
            callee,
            receiver,
            recv_ty,
            prop,
        } = target;

        if let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && &*self.hir.references[ref_id.0 as usize].name == "Object"
            && self.hir.references[ref_id.0 as usize].resolved.is_none()
            && matches!(prop, "values" | "entries" | "fromEntries")
        {
            return self.try_infer_object_static_method(callee, recv_ty, prop, args, env);
        }

        if matches!(
            prop,
            "appendChild" | "insertBefore" | "replaceChild" | "removeChild"
        ) && self.is_dom_node_type(recv_ty)
        {
            return self.try_infer_dom_node_mutation(callee, recv_ty, prop, args, env);
        }

        None
    }

    fn try_infer_object_static_method(
        &mut self,
        callee: ExprId,
        recv_ty: TypeId,
        prop: &str,
        args: &[ExprId],
        env: &mut FlowEnv,
    ) -> Option<TypeId> {
        if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
            self.record_expr(callee, mty);
        }
        let arg0_ty = args
            .first()
            .map(|&a| self.infer_expr(a, env, None))
            .unwrap_or(TypeStore::UNDEFINED);
        for &extra in args.iter().skip(1) {
            let _ = self.infer_expr(extra, env, None);
        }
        match prop {
            "values" => Some(self.infer_object_values_ty(arg0_ty)),
            "entries" => Some(self.infer_object_entries_ty(arg0_ty)),
            "fromEntries" => {
                Some(self.infer_object_from_entries_ty(args.first().copied(), arg0_ty))
            }
            _ => None,
        }
    }

    fn infer_object_values_ty(&mut self, arg_ty: TypeId) -> TypeId {
        let elem = match self.store.get(arg_ty).clone() {
            Ty::Object(obj) => {
                let mut vals: Vec<TypeId> = obj
                    .properties
                    .iter()
                    .filter(|p| !p.name.starts_with('['))
                    .map(|p| p.ty)
                    .collect();
                if let Some(s) = obj.string_index {
                    vals.push(s);
                }
                if let Some(n) = obj.number_index {
                    vals.push(n);
                }
                if vals.is_empty() {
                    if obj.open {
                        if self.options.strict {
                            TypeStore::UNKNOWN
                        } else {
                            TypeStore::DYNAMIC_OPEN_PROP
                        }
                    } else {
                        TypeStore::NEVER
                    }
                } else {
                    self.store.union(vals)
                }
            }
            Ty::Map(_, _) | Ty::Set(_) => TypeStore::NEVER,
            Ty::Array(e) => e,
            Ty::Tuple(ts) => {
                if ts.is_empty() {
                    TypeStore::NEVER
                } else {
                    self.store.union(ts)
                }
            }
            Ty::Union(members) => {
                let mut vals = Vec::with_capacity(members.len());
                for m in members {
                    let v = self.infer_object_values_ty(m);
                    if let Ty::Array(e) = self.store.get(v) {
                        vals.push(*e);
                    }
                }
                if vals.is_empty() {
                    TypeStore::UNKNOWN
                } else {
                    self.store.union(vals)
                }
            }
            Ty::Dynamic(_) => arg_ty,
            _ => TypeStore::UNKNOWN,
        };
        self.store.array(elem)
    }

    fn infer_object_entries_ty(&mut self, arg_ty: TypeId) -> TypeId {
        let elem = match self.store.get(arg_ty).clone() {
            Ty::Object(obj) => {
                let str_props: Vec<_> = obj
                    .properties
                    .iter()
                    .filter(|p| !p.name.starts_with('['))
                    .collect();
                if obj.string_index.is_none() && !obj.open {
                    if str_props.is_empty() {
                        if obj.number_index.is_none() {
                            return self.store.array(TypeStore::NEVER);
                        }
                        let pair = self
                            .store
                            .intern(Ty::Tuple(vec![TypeStore::STRING, TypeStore::UNKNOWN]));
                        return self.store.array(pair);
                    }
                    let pairs: Vec<TypeId> = str_props
                        .iter()
                        .map(|p| {
                            let key_lit = self.store.string_lit(&*p.name);
                            self.store.intern(Ty::Tuple(vec![key_lit, p.ty]))
                        })
                        .collect();
                    self.store.union(pairs)
                } else {
                    let mut vals: Vec<TypeId> = str_props.iter().map(|p| p.ty).collect();
                    if let Some(s) = obj.string_index {
                        vals.push(s);
                    }
                    if let Some(n) = obj.number_index {
                        vals.push(n);
                    }
                    let val_ty = if vals.is_empty() {
                        if self.options.strict {
                            TypeStore::UNKNOWN
                        } else {
                            TypeStore::DYNAMIC_OPEN_PROP
                        }
                    } else {
                        self.store.union(vals)
                    };
                    self.store
                        .intern(Ty::Tuple(vec![TypeStore::STRING, val_ty]))
                }
            }
            Ty::Map(_, _) | Ty::Set(_) => TypeStore::NEVER,
            Ty::Array(e) => self.store.intern(Ty::Tuple(vec![TypeStore::STRING, e])),
            Ty::Union(members) => {
                let mut pairs = Vec::with_capacity(members.len());
                for m in members {
                    let arr_t = self.infer_object_entries_ty(m);
                    if let Ty::Array(e) = self.store.get(arr_t) {
                        pairs.push(*e);
                    }
                }
                if pairs.is_empty() {
                    self.store
                        .intern(Ty::Tuple(vec![TypeStore::STRING, TypeStore::UNKNOWN]))
                } else {
                    self.store.union(pairs)
                }
            }
            Ty::Dynamic(_) => self
                .store
                .intern(Ty::Tuple(vec![TypeStore::STRING, arg_ty])),
            _ => self
                .store
                .intern(Ty::Tuple(vec![TypeStore::STRING, TypeStore::UNKNOWN])),
        };
        self.store.array(elem)
    }

    fn infer_object_from_entries_ty(
        &mut self,
        arg0_expr: Option<ExprId>,
        arg_ty: TypeId,
    ) -> TypeId {
        if let Some(e0) = arg0_expr
            && let Expr::Array(items) = self.hir.exprs[e0.0 as usize].clone()
            && !items.is_empty()
        {
            let mut ast_props: Vec<(Box<str>, Vec<TypeId>)> = Vec::new();
            let mut all_literal_pairs = true;
            for item in &items {
                let lyze_hir::ArrayItem::Expr(item_eid) = *item else {
                    all_literal_pairs = false;
                    break;
                };
                let Expr::Array(pair) = self.hir.exprs[item_eid.0 as usize].clone() else {
                    all_literal_pairs = false;
                    break;
                };
                if pair.len() < 2 {
                    all_literal_pairs = false;
                    break;
                }
                let (lyze_hir::ArrayItem::Expr(k_eid), lyze_hir::ArrayItem::Expr(v_eid)) =
                    (pair[0], pair[1])
                else {
                    all_literal_pairs = false;
                    break;
                };
                let k_ty = self
                    .expr_types
                    .get(k_eid.0 as usize)
                    .copied()
                    .unwrap_or(TypeStore::UNKNOWN);
                let v_ty = self
                    .expr_types
                    .get(v_eid.0 as usize)
                    .copied()
                    .unwrap_or(TypeStore::UNKNOWN);
                let v_widened = self.store.widen_union_literals(v_ty);
                let k_name = match self.store.get(k_ty).clone() {
                    Ty::StringLiteral(s) => Some(s),
                    _ => self
                        .store
                        .as_str_domain(k_ty)
                        .and_then(|sd| sd.singleton_str().map(Box::from)),
                };
                let Some(name) = k_name else {
                    all_literal_pairs = false;
                    break;
                };
                if let Some((_, bucket)) = ast_props.iter_mut().find(|(n, _)| *n == name) {
                    bucket.push(v_widened);
                } else {
                    ast_props.push((name, vec![v_widened]));
                }
            }
            if all_literal_pairs && !ast_props.is_empty() {
                let props = ast_props
                    .into_iter()
                    .map(|(name, tys)| PropTy {
                        name,
                        ty: self.store.union(tys),
                        optional: false,
                        readonly: false,
                        visibility: PropVisibility::Public,
                    })
                    .collect();
                return self.store.object(props);
            }
        }
        let Some(elem_ty) = self.store.iterable_elem_ty(arg_ty) else {
            return self
                .store
                .object_full(Vec::new(), Some(TypeStore::UNKNOWN), None);
        };
        let members = match self.store.get(elem_ty).clone() {
            Ty::Union(ms) => ms,
            _ => vec![elem_ty],
        };
        let mut lit_props: Vec<(Box<str>, Vec<TypeId>)> = Vec::new();
        let mut dynamic_vals: Vec<TypeId> = Vec::new();
        let mut has_dynamic_key = false;
        for m in members {
            let pair = match self.store.get(m).clone() {
                Ty::Tuple(items) if items.len() >= 2 => Some((items[0], items[1])),
                Ty::Array(e) => Some((TypeStore::STRING, e)),
                _ => None,
            };
            let Some((k_ty, v_ty)) = pair else {
                has_dynamic_key = true;
                dynamic_vals.push(TypeStore::UNKNOWN);
                continue;
            };
            let k_name = match self.store.get(k_ty).clone() {
                Ty::StringLiteral(s) => Some(s),
                _ => self
                    .store
                    .as_str_domain(k_ty)
                    .and_then(|sd| sd.singleton_str().map(Box::from)),
            };
            if let Some(name) = k_name {
                if let Some((_, bucket)) = lit_props.iter_mut().find(|(n, _)| *n == name) {
                    bucket.push(v_ty);
                } else {
                    lit_props.push((name, vec![v_ty]));
                }
            } else {
                has_dynamic_key = true;
                dynamic_vals.push(v_ty);
            }
        }
        if !has_dynamic_key && !lit_props.is_empty() {
            let props = lit_props
                .into_iter()
                .map(|(name, tys)| PropTy {
                    name,
                    ty: self.store.union(tys),
                    optional: false,
                    readonly: false,
                    visibility: PropVisibility::Public,
                })
                .collect();
            return self.store.object(props);
        }
        let mut all_vals = dynamic_vals;
        for (_, tys) in lit_props {
            all_vals.extend(tys);
        }
        let val_ty = if all_vals.is_empty() {
            TypeStore::UNKNOWN
        } else {
            self.store.union(all_vals)
        };
        self.store.object_full(Vec::new(), Some(val_ty), None)
    }

    fn is_dom_node_type(&self, ty: TypeId) -> bool {
        let Some(node_nom) = self.store.stdlib_nominal_by_name("Node") else {
            return false;
        };
        match self.store.get(ty) {
            Ty::Object(obj) => obj
                .nominal
                .is_some_and(|nom| self.store.is_nominal_subtype(nom, node_nom)),
            _ => false,
        }
    }

    fn try_infer_dom_node_mutation(
        &mut self,
        callee: ExprId,
        recv_ty: TypeId,
        prop: &str,
        args: &[ExprId],
        env: &mut FlowEnv,
    ) -> Option<TypeId> {
        let node_nom = self.store.stdlib_nominal_by_name("Node")?;
        let node_ty = self.store.nominal_instance_ty(node_nom)?;
        if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
            self.record_expr(callee, mty);
        }
        let mut arg_tys = Vec::with_capacity(args.len());
        for &arg in args {
            arg_tys.push(self.infer_expr(arg, env, None));
        }
        let check_node_arg = |this: &mut Self, idx: usize| {
            let Some(&arg_expr) = args.get(idx) else {
                return;
            };
            let Some(&arg_ty) = arg_tys.get(idx) else {
                return;
            };
            if this.store.is_gradual(arg_ty) || matches!(this.store.get(arg_ty), Ty::Never) {
                return;
            }
            if !this.store.is_assignable(arg_ty, node_ty) {
                this.emit(
                    TypeDiagCode::TypeMismatch,
                    arg_expr,
                    format!(
                        "Argument of type `{}` is not assignable to parameter of type `Node`",
                        this.store.display(arg_ty)
                    ),
                    None,
                );
            }
        };
        match prop {
            "appendChild" => {
                check_node_arg(self, 0);
                if self.is_unconditional_entry_flow()
                    && let Some(&arg0) = args.first()
                {
                    self.record_chain_demand(arg0, node_ty, false, env);
                }
                let arg0_ty = arg_tys.first().copied().unwrap_or(node_ty);
                if self.store.is_assignable(arg0_ty, node_ty)
                    && !self.store.is_gradual(arg0_ty)
                    && !matches!(self.store.get(arg0_ty), Ty::Never)
                {
                    Some(arg0_ty)
                } else {
                    Some(node_ty)
                }
            }
            "insertBefore" => {
                check_node_arg(self, 0);
                if let Some(&arg1_expr) = args.get(1)
                    && let Some(&arg1_ty) = arg_tys.get(1)
                    && !self.store.is_gradual(arg1_ty)
                    && !matches!(self.store.get(arg1_ty), Ty::Null | Ty::Never)
                    && !self.store.is_assignable(arg1_ty, node_ty)
                {
                    self.emit(
                        TypeDiagCode::TypeMismatch,
                        arg1_expr,
                        format!(
                            "Argument of type `{}` is not assignable to parameter of type `Node | null`",
                            self.store.display(arg1_ty)
                        ),
                        None,
                    );
                }
                if self.is_unconditional_entry_flow()
                    && let Some(&arg0) = args.first()
                {
                    self.record_chain_demand(arg0, node_ty, false, env);
                }
                let arg0_ty = arg_tys.first().copied().unwrap_or(node_ty);
                if self.store.is_assignable(arg0_ty, node_ty)
                    && !self.store.is_gradual(arg0_ty)
                    && !matches!(self.store.get(arg0_ty), Ty::Never)
                {
                    Some(arg0_ty)
                } else {
                    Some(node_ty)
                }
            }
            "replaceChild" => {
                check_node_arg(self, 0);
                check_node_arg(self, 1);
                let arg1_ty = arg_tys.get(1).copied().unwrap_or(node_ty);
                if self.store.is_assignable(arg1_ty, node_ty)
                    && !self.store.is_gradual(arg1_ty)
                    && !matches!(self.store.get(arg1_ty), Ty::Never)
                {
                    Some(arg1_ty)
                } else {
                    Some(node_ty)
                }
            }
            "removeChild" => {
                check_node_arg(self, 0);
                let arg0_ty = arg_tys.first().copied().unwrap_or(node_ty);
                if self.store.is_assignable(arg0_ty, node_ty)
                    && !self.store.is_gradual(arg0_ty)
                    && !matches!(self.store.get(arg0_ty), Ty::Never)
                {
                    Some(arg0_ty)
                } else {
                    Some(node_ty)
                }
            }
            _ => None,
        }
    }
}
