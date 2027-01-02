use std::collections::{HashMap, HashSet};

use lyze_hir::{
    ArrayItem, AssignTarget, BindingId, Expr, ExprId, FunctionData, HirUnit, ObjectProp, Stmt,
    StmtId,
};

#[derive(Default)]
pub(in crate::infer) struct FnDeps {
    pub(in crate::infer) reads: HashSet<BindingId>,
    pub(super) writes: HashSet<BindingId>,
    pub(in crate::infer) calls: HashSet<BindingId>,
}

pub(in crate::infer) fn collect_fn_deps(hir: &HirUnit, func: &FunctionData) -> FnDeps {
    let mut deps = FnDeps::default();
    if let Some(e) = func.expr_body {
        collect_expr_deps(hir, e, &mut deps);
    }
    for &sid in &func.body {
        collect_stmt_deps(hir, sid, &mut deps);
    }
    deps
}

fn collect_stmt_deps(hir: &HirUnit, sid: StmtId, deps: &mut FnDeps) {
    match &hir.stmts[sid.0 as usize] {
        Stmt::Expr(e) | Stmt::Throw(e) => collect_expr_deps(hir, *e, deps),
        Stmt::Return(Some(e)) => collect_expr_deps(hir, *e, deps),
        Stmt::VarDecl { declarators, .. } => {
            for d in declarators {
                if let Some(init) = d.init {
                    collect_expr_deps(hir, init, deps);
                }
            }
        }
        Stmt::Block(stmts) => {
            for &s in stmts {
                collect_stmt_deps(hir, s, deps);
            }
        }
        Stmt::If {
            test,
            consequent,
            alternate,
        } => {
            collect_expr_deps(hir, *test, deps);
            collect_stmt_deps(hir, *consequent, deps);
            if let Some(a) = alternate {
                collect_stmt_deps(hir, *a, deps);
            }
        }
        Stmt::While { test, body } | Stmt::DoWhile { test, body } => {
            collect_expr_deps(hir, *test, deps);
            collect_stmt_deps(hir, *body, deps);
        }
        Stmt::For {
            init,
            test,
            update,
            body,
        } => {
            if let Some(i) = init {
                collect_stmt_deps(hir, *i, deps);
            }
            if let Some(t) = test {
                collect_expr_deps(hir, *t, deps);
            }
            if let Some(u) = update {
                collect_expr_deps(hir, *u, deps);
            }
            collect_stmt_deps(hir, *body, deps);
        }
        Stmt::ForIn { right, body, .. } | Stmt::ForOf { right, body, .. } => {
            collect_expr_deps(hir, *right, deps);
            collect_stmt_deps(hir, *body, deps);
        }
        Stmt::Labeled { body, .. } => collect_stmt_deps(hir, *body, deps),
        Stmt::Switch {
            discriminant,
            cases,
        } => {
            collect_expr_deps(hir, *discriminant, deps);
            for c in cases {
                if let Some(t) = c.test {
                    collect_expr_deps(hir, t, deps);
                }
                for &s in &c.stmts {
                    collect_stmt_deps(hir, s, deps);
                }
            }
        }
        Stmt::Try {
            block,
            catch_body,
            finally_body,
            ..
        } => {
            for &s in block {
                collect_stmt_deps(hir, s, deps);
            }
            if let Some(cb) = catch_body {
                for &s in cb {
                    collect_stmt_deps(hir, s, deps);
                }
            }
            if let Some(fb) = finally_body {
                for &s in fb {
                    collect_stmt_deps(hir, s, deps);
                }
            }
        }
        Stmt::FunctionDecl(f) => {
            if let Some(e) = f.expr_body {
                collect_expr_deps(hir, e, deps);
            }
            for &s in &f.body {
                collect_stmt_deps(hir, s, deps);
            }
        }
        _ => {}
    }
}

fn collect_expr_deps(hir: &HirUnit, eid: ExprId, deps: &mut FnDeps) {
    match &hir.exprs[eid.0 as usize] {
        Expr::Ident { ref_id } => {
            if let Some(b) = hir.references[ref_id.0 as usize].resolved {
                deps.reads.insert(b);
            }
        }
        Expr::Assign { target, value, .. } => {
            match target {
                AssignTarget::Binding {
                    binding: Some(b), ..
                } => {
                    deps.writes.insert(*b);
                }
                AssignTarget::Member { object, .. } => {
                    if let Expr::Ident { ref_id } = hir.exprs[object.0 as usize]
                        && let Some(b) = hir.references[ref_id.0 as usize].resolved
                    {
                        deps.writes.insert(b);
                    }
                    collect_expr_deps(hir, *object, deps);
                }
                AssignTarget::Index { object, index } => {
                    collect_expr_deps(hir, *object, deps);
                    collect_expr_deps(hir, *index, deps);
                }
                _ => {}
            }
            collect_expr_deps(hir, *value, deps);
        }
        Expr::Call { callee, args, .. } | Expr::New { callee, args } => {
            if let Expr::Ident { ref_id } = hir.exprs[callee.0 as usize]
                && let Some(b) = hir.references[ref_id.0 as usize].resolved
            {
                deps.calls.insert(b);
            }
            collect_expr_deps(hir, *callee, deps);
            for a in args {
                collect_expr_deps(hir, a.expr_id(), deps);
            }
        }
        Expr::Member { object, .. }
        | Expr::Await(object)
        | Expr::Yield {
            arg: Some(object), ..
        }
        | Expr::Unary { arg: object, .. } => {
            collect_expr_deps(hir, *object, deps);
        }
        Expr::Index { object, index, .. } => {
            collect_expr_deps(hir, *object, deps);
            collect_expr_deps(hir, *index, deps);
        }
        Expr::Binary { left, right, .. } | Expr::Logical { left, right, .. } => {
            collect_expr_deps(hir, *left, deps);
            collect_expr_deps(hir, *right, deps);
        }
        Expr::Conditional {
            test,
            consequent,
            alternate,
        } => {
            collect_expr_deps(hir, *test, deps);
            collect_expr_deps(hir, *consequent, deps);
            collect_expr_deps(hir, *alternate, deps);
        }
        Expr::Sequence(exprs) | Expr::Template { exprs, .. } => {
            for &e in exprs {
                collect_expr_deps(hir, e, deps);
            }
        }
        Expr::Array(items) => {
            for item in items {
                match item {
                    ArrayItem::Expr(e) | ArrayItem::Spread(e) => {
                        collect_expr_deps(hir, *e, deps);
                    }
                }
            }
        }
        Expr::Object(props) => {
            for p in props {
                match p {
                    ObjectProp::Prop { value, .. } | ObjectProp::Spread(value) => {
                        collect_expr_deps(hir, *value, deps);
                    }
                    ObjectProp::Computed { key, value } => {
                        collect_expr_deps(hir, *key, deps);
                        collect_expr_deps(hir, *value, deps);
                    }
                }
            }
        }
        Expr::Function(f) => {
            if let Some(e) = f.expr_body {
                collect_expr_deps(hir, e, deps);
            }
            for &s in &f.body {
                collect_stmt_deps(hir, s, deps);
            }
        }
        _ => {}
    }
}

pub(crate) fn topo_sort_indices(n: usize, edges: &[Vec<usize>]) -> Vec<usize> {
    if n <= 1 {
        return (0..n).collect();
    }
    let mut index = 0usize;
    let mut indices = vec![usize::MAX; n];
    let mut lowlink = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut order = Vec::with_capacity(n);

    struct Tarjan<'a> {
        edges: &'a [Vec<usize>],
        index: &'a mut usize,
        indices: &'a mut [usize],
        lowlink: &'a mut [usize],
        on_stack: &'a mut [bool],
        stack: &'a mut Vec<usize>,
        order: &'a mut Vec<usize>,
    }

    impl Tarjan<'_> {
        fn visit(&mut self, v: usize) {
            self.indices[v] = *self.index;
            self.lowlink[v] = *self.index;
            *self.index += 1;
            self.stack.push(v);
            self.on_stack[v] = true;

            for &w in &self.edges[v] {
                if self.indices[w] == usize::MAX {
                    self.visit(w);
                    self.lowlink[v] = self.lowlink[v].min(self.lowlink[w]);
                } else if self.on_stack[w] {
                    self.lowlink[v] = self.lowlink[v].min(self.indices[w]);
                }
            }

            if self.lowlink[v] == self.indices[v] {
                let mut scc = Vec::new();
                while let Some(w) = self.stack.pop() {
                    self.on_stack[w] = false;
                    scc.push(w);
                    if w == v {
                        break;
                    }
                }
                scc.sort_unstable();
                self.order.extend(scc);
            }
        }
    }

    let mut t = Tarjan {
        edges,
        index: &mut index,
        indices: &mut indices,
        lowlink: &mut lowlink,
        on_stack: &mut on_stack,
        stack: &mut stack,
        order: &mut order,
    };
    for v in 0..n {
        if t.indices[v] == usize::MAX {
            t.visit(v);
        }
    }
    order
}

#[derive(Default)]
struct MethodDeps {
    reads_this: HashSet<Box<str>>,
    writes_this: HashSet<Box<str>>,
    calls_this: HashSet<Box<str>>,
}

fn collect_method_deps(hir: &HirUnit, func: &FunctionData) -> MethodDeps {
    let mut deps = MethodDeps::default();
    if let Some(e) = func.expr_body {
        collect_method_expr_deps(hir, e, &mut deps);
    }
    for &s in &func.body {
        collect_method_stmt_deps(hir, s, &mut deps);
    }
    deps
}

fn collect_method_stmt_deps(hir: &HirUnit, sid: StmtId, deps: &mut MethodDeps) {
    match &hir.stmts[sid.0 as usize] {
        Stmt::Expr(e) | Stmt::Throw(e) => collect_method_expr_deps(hir, *e, deps),
        Stmt::Return(Some(e)) => collect_method_expr_deps(hir, *e, deps),
        Stmt::VarDecl { declarators, .. } => {
            for d in declarators {
                if let Some(init) = d.init {
                    if matches!(hir.exprs[init.0 as usize], Expr::This)
                        && let lyze_hir::Pattern::Object { props, .. } = &d.pattern
                    {
                        for (key, _, _) in props {
                            deps.reads_this.insert(key.clone());
                        }
                    }
                    collect_method_expr_deps(hir, init, deps);
                }
            }
        }
        Stmt::Block(stmts) => {
            for &s in stmts {
                collect_method_stmt_deps(hir, s, deps);
            }
        }
        Stmt::If {
            test,
            consequent,
            alternate,
        } => {
            collect_method_expr_deps(hir, *test, deps);
            collect_method_stmt_deps(hir, *consequent, deps);
            if let Some(a) = alternate {
                collect_method_stmt_deps(hir, *a, deps);
            }
        }
        Stmt::While { test, body } | Stmt::DoWhile { test, body } => {
            collect_method_expr_deps(hir, *test, deps);
            collect_method_stmt_deps(hir, *body, deps);
        }
        Stmt::For {
            init,
            test,
            update,
            body,
        } => {
            if let Some(i) = init {
                collect_method_stmt_deps(hir, *i, deps);
            }
            if let Some(t) = test {
                collect_method_expr_deps(hir, *t, deps);
            }
            if let Some(u) = update {
                collect_method_expr_deps(hir, *u, deps);
            }
            collect_method_stmt_deps(hir, *body, deps);
        }
        Stmt::ForIn { right, body, .. } | Stmt::ForOf { right, body, .. } => {
            collect_method_expr_deps(hir, *right, deps);
            collect_method_stmt_deps(hir, *body, deps);
        }
        Stmt::Labeled { body, .. } => collect_method_stmt_deps(hir, *body, deps),
        Stmt::Switch {
            discriminant,
            cases,
        } => {
            collect_method_expr_deps(hir, *discriminant, deps);
            for c in cases {
                if let Some(t) = c.test {
                    collect_method_expr_deps(hir, t, deps);
                }
                for &s in &c.stmts {
                    collect_method_stmt_deps(hir, s, deps);
                }
            }
        }
        Stmt::Try {
            block,
            catch_body,
            finally_body,
            ..
        } => {
            for &s in block {
                collect_method_stmt_deps(hir, s, deps);
            }
            if let Some(cb) = catch_body {
                for &s in cb {
                    collect_method_stmt_deps(hir, s, deps);
                }
            }
            if let Some(fb) = finally_body {
                for &s in fb {
                    collect_method_stmt_deps(hir, s, deps);
                }
            }
        }
        _ => {}
    }
}

fn collect_method_expr_deps(hir: &HirUnit, eid: ExprId, deps: &mut MethodDeps) {
    match &hir.exprs[eid.0 as usize] {
        Expr::Member { object, prop, .. } if matches!(hir.exprs[object.0 as usize], Expr::This) => {
            deps.reads_this.insert(prop.clone());
        }
        Expr::Assign { target, value, .. } => {
            match target {
                AssignTarget::Member { object, prop }
                    if matches!(hir.exprs[object.0 as usize], Expr::This) =>
                {
                    deps.writes_this.insert(prop.clone());
                }
                AssignTarget::Member { object, .. } => {
                    collect_method_expr_deps(hir, *object, deps);
                }
                AssignTarget::Index { object, index } => {
                    collect_method_expr_deps(hir, *object, deps);
                    collect_method_expr_deps(hir, *index, deps);
                }
                _ => {}
            }
            collect_method_expr_deps(hir, *value, deps);
        }
        Expr::Call { callee, args, .. } => {
            if let Expr::Member { object, prop, .. } = &hir.exprs[callee.0 as usize]
                && matches!(hir.exprs[object.0 as usize], Expr::This)
            {
                deps.calls_this.insert(prop.clone());
            } else {
                collect_method_expr_deps(hir, *callee, deps);
            }
            for a in args {
                collect_method_expr_deps(hir, a.expr_id(), deps);
            }
        }
        Expr::New { callee, args } => {
            collect_method_expr_deps(hir, *callee, deps);
            for a in args {
                collect_method_expr_deps(hir, a.expr_id(), deps);
            }
        }
        Expr::Member { object, .. }
        | Expr::Await(object)
        | Expr::Yield {
            arg: Some(object), ..
        }
        | Expr::Unary { arg: object, .. } => {
            collect_method_expr_deps(hir, *object, deps);
        }
        Expr::Index { object, index, .. } => {
            collect_method_expr_deps(hir, *object, deps);
            collect_method_expr_deps(hir, *index, deps);
        }
        Expr::Binary { left, right, .. } | Expr::Logical { left, right, .. } => {
            collect_method_expr_deps(hir, *left, deps);
            collect_method_expr_deps(hir, *right, deps);
        }
        Expr::Conditional {
            test,
            consequent,
            alternate,
        } => {
            collect_method_expr_deps(hir, *test, deps);
            collect_method_expr_deps(hir, *consequent, deps);
            collect_method_expr_deps(hir, *alternate, deps);
        }
        Expr::Sequence(exprs) | Expr::Template { exprs, .. } => {
            for &e in exprs {
                collect_method_expr_deps(hir, e, deps);
            }
        }
        Expr::Array(items) => {
            for item in items {
                match item {
                    ArrayItem::Expr(e) | ArrayItem::Spread(e) => {
                        collect_method_expr_deps(hir, *e, deps);
                    }
                }
            }
        }
        Expr::Object(props) => {
            for p in props {
                match p {
                    ObjectProp::Prop { value, .. } | ObjectProp::Spread(value) => {
                        collect_method_expr_deps(hir, *value, deps);
                    }
                    ObjectProp::Computed { key, value } => {
                        collect_method_expr_deps(hir, *key, deps);
                        collect_method_expr_deps(hir, *value, deps);
                    }
                }
            }
        }
        Expr::Function(f) if f.is_arrow => {
            if let Some(e) = f.expr_body {
                collect_method_expr_deps(hir, e, deps);
            }
            for &s in &f.body {
                collect_method_stmt_deps(hir, s, deps);
            }
        }
        _ => {}
    }
}

pub(crate) fn sort_class_methods(hir: &HirUnit, methods: &[&lyze_hir::ClassMethod]) -> Vec<usize> {
    let n = methods.len();
    if n <= 1 {
        return (0..n).collect();
    }
    let deps: Vec<MethodDeps> = methods
        .iter()
        .map(|m| collect_method_deps(hir, &m.func))
        .collect();
    let name_to_idx: HashMap<&str, Vec<usize>> = {
        let mut map: HashMap<&str, Vec<usize>> = HashMap::new();
        for (i, m) in methods.iter().enumerate() {
            map.entry(m.name.as_ref()).or_default().push(i);
        }
        map
    };
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); n];
    for i in 0..n {
        for c in &deps[i].calls_this {
            if let Some(targets) = name_to_idx.get(c.as_ref()) {
                for &t in targets {
                    if t != i {
                        edges[i].push(t);
                    }
                }
            }
        }
        for r in &deps[i].reads_this {
            for (j, dj) in deps.iter().enumerate() {
                if j != i && dj.writes_this.contains(r) {
                    edges[i].push(j);
                }
            }
        }
        edges[i].sort_unstable();
        edges[i].dedup();
    }
    topo_sort_indices(n, &edges)
}
