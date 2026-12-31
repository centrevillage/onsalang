//! The declaration order of a flow's bindings, shared by all plan tables.

use onsa_syntax::ast::Ast;

use super::*;

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub(super) struct Scopes {
    body: Option<ExprId>,
    /// M11-03: numbered, but not typed or walked until event defaults are supported.
    #[serde(skip)]
    pub(super) defaults: Vec<std::ops::Range<usize>>,
    inner: HashMap<ExprId, usize>,
}

impl Scopes {
    pub(super) fn direct(&self, block: ExprId) -> bool {
        Some(block) == self.body
    }

    pub(super) fn innermost_let(&self, e: ExprId) -> Option<usize> {
        self.inner.get(&e).copied()
    }
}

/// Initializers finish after their children, in source order among siblings.
/// The numbers are preorder, so each open parent leaves the stack once.
pub(super) fn value_order(parents: impl ExactSizeIterator<Item = Option<usize>>) -> Vec<usize> {
    let mut order = Vec::with_capacity(parents.len());
    let mut open = Vec::new();
    for (k, parent) in parents.enumerate() {
        while open.last().copied() != parent {
            order.push(open.pop().expect("a let follows its parent"));
        }
        open.push(k);
    }
    order.extend(open.into_iter().rev());
    order
}

impl FlowCx {
    /// Number statements before their defaults and initializers, independently
    /// of which names the checker can predeclare (§11.2).
    pub(super) fn register_lets(&mut self, ast: &Ast, body: ExprId) {
        self.scopes.body = Some(body);
        self.visit_lets(ast, body, None);
    }

    fn visit_lets(&mut self, ast: &Ast, e: ExprId, parent: Option<usize>) {
        if let Some(k) = parent {
            self.scopes.inner.insert(e, k);
        }
        if let ExprKind::Block(b) = &ast.expr(e).kind {
            for &stmt in &b.stmts {
                let s = ast.stmt(stmt);
                let StmtKind::Let { pat, init, ref default, .. } = s.kind else { continue };
                let name = match &ast.pat(pat).kind {
                    PatKind::Bind(id) => Some(id.name.clone()),
                    _ => None,
                };
                let k = self.pending.len();
                self.let_of_stmt.insert(stmt, k);
                self.pending.push(PendingLet {
                    block: e,
                    parent,
                    stmt,
                    pat,
                    init,
                    locals: Vec::new(),
                    name,
                    annotation: None,
                    span: s.span,
                });
                if let Some(d) = default {
                    self.visit_lets(ast, d.value, Some(k));
                    self.scopes.defaults.push(k + 1..self.pending.len());
                }
                self.visit_lets(ast, init, Some(k));
            }
        }
        for child in ast.value_exprs(e) {
            self.visit_lets(ast, child, parent);
        }
    }
}

#[derive(Clone, Default, Serialize, Deserialize)]
#[cfg_attr(test, derive(PartialEq))]
#[serde(transparent)]
pub(super) struct Lets(Vec<FlowLet>);

impl std::fmt::Debug for Lets {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

impl FlowBody {
    pub(super) fn let_of_local(&self, lets: &Lets) -> &HashMap<LocalId, usize> {
        // Only a declaration read back from the base lacks the checker's index.
        self.let_of_local.get_or_init(|| {
            lets.all().iter().enumerate().flat_map(|(k, l)| l.locals.iter().map(move |&v| (v, k))).collect()
        })
    }
}

impl FlowInfo {
    pub(super) fn let_of_local(&self) -> &HashMap<LocalId, usize> {
        self.decl.let_of_local(&self.lets)
    }

    /// Every binding in source order. Its index is its number in the plan.
    pub fn all_lets(&self) -> &[FlowLet] {
        self.lets.all()
    }

    /// The top-level initializers to walk, with their original plan numbers.
    pub fn direct_lets(&self) -> impl Iterator<Item = (usize, &FlowLet)> {
        self.all_lets().iter().enumerate().filter(|(_, l)| self.decl.scopes.direct(l.block))
    }

    /// The binding whose default or initializer most closely encloses `e`.
    pub fn innermost_let(&self, e: ExprId) -> Option<usize> {
        self.decl.scopes.innermost_let(e)
    }

    pub fn let_at(&self, k: usize) -> &FlowLet {
        &self.lets.0[k]
    }

    pub(super) fn set_lets(&mut self, lets: impl Iterator<Item = FlowLet>) {
        self.lets = Lets(lets.collect());
    }
}

impl Lets {
    pub(super) fn all(&self) -> &[FlowLet] {
        &self.0
    }

    pub(super) fn all_mut(&mut self) -> &mut [FlowLet] {
        &mut self.0
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use onsa_diag::FileId;
    use onsa_syntax::ast::ItemKind;

    #[test]
    fn direct_numbers_match_plan_owners() {
        let a = crate::tests::check(
            "pub flow f(x: F32 at sample) -> F32 at sample {
  let _ = prev~(x)
  let (y, z) = (prev~(x), x)
  let a = prev~(y)
  a + prev~(z)
}",
        );
        assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
        let info = a.plan(FlowId::decl(crate::tests::own_def(&a, "f"))).unwrap();
        let owners = [Owner::Let(0), Owner::Let(1), Owner::Let(2), Owner::Output];
        assert_eq!(info.nodes.len(), owners.len());
        for (node, owner) in info.nodes.iter().zip(owners) {
            assert_eq!(node.owner, owner);
            let k = info.innermost_let(node.expr);
            assert_eq!(k.map_or(Owner::Output, |k| Owner::Let(k as u32)), owner);
        }
    }

    #[test]
    fn let_numbers_and_scopes_follow_the_source() {
        let src = "flow f(x: U32 at sample) -> U32 at sample {
  let a = if true {
    let (b, c) = match x {
      0 => {
        let _ = 11
        (12, 13)
      },
      _ => (14, 15),
    }
    let d = par i in 0..<2 {
      let e = {
        let h default 16 = 17
        h
      }
      e
    }
    b + c + d[0]
  } else {
    let b = 18
    b
  }
  let _ = 19
  {
    let z = 20
    z + a
  }
}";
        let parsed = onsa_syntax::parse(FileId(0), src);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let ast = &parsed.ast;
        let ItemKind::Flow(f) = &ast.item(ast.root[0]).kind else { panic!() };
        let mut cx = FlowCx::default();
        cx.register_lets(ast, f.body);
        let mut info =
            FlowInfo { decl: Arc::new(FlowBody { scopes: cx.scopes, ..Default::default() }), ..Default::default() };
        info.set_lets(cx.pending.iter().map(|p| FlowLet {
            block: p.block,
            stmt: p.stmt,
            parent: p.parent,
            pat: p.pat,
            locals: vec![],
            name: p.name.clone(),
            ty: TyId(0),
            clock: Clock::Const,
            stage: Clock::Const,
            init: p.init,
            span: p.span,
            state: false,
            mem: None,
        }));
        let expected = [
            ("a", None),
            ("(b, c)", Some(0)),
            ("_", Some(1)),
            ("d", Some(0)),
            ("e", Some(3)),
            ("h", Some(4)),
            ("b", Some(0)),
            ("_", None),
            ("z", None),
        ];
        assert_eq!(info.all_lets().len(), expected.len());
        assert_eq!(info.direct_lets().map(|(k, _)| k).collect::<Vec<_>>(), [0, 7]);
        for (k, (name, parent)) in expected.into_iter().enumerate() {
            let l = info.let_at(k);
            assert_eq!(ast.pat(l.pat).span.text_in(src), name);
            assert_eq!(cx.let_of_stmt[&l.stmt], k);
            assert_eq!(l.parent, parent);
            let ExprKind::Block(b) = &ast.expr(l.block).kind else { panic!() };
            assert!(b.stmts.contains(&l.stmt));
            assert_eq!(info.innermost_let(l.block), parent);
            assert_eq!(info.innermost_let(l.init), Some(k));
        }
        let text = |e| ast.expr(e).span.text_in(src);
        let inner = info.let_at(5).block;
        let work = ast.work_exprs(inner);
        assert_eq!(work.iter().copied().map(text).collect::<Vec<_>>(), ["16", "17", "h"]);
        assert_eq!(ast.value_exprs(inner), [work[2]]);
        assert_eq!(work.into_iter().map(|x| info.innermost_let(x)).collect::<Vec<_>>(), [Some(5), Some(5), Some(4)]);
        for (s, owner) in [("13", Some(1)), ("true", Some(0)), ("z + a", None)] {
            let e = (0..ast.exprs.len() as u32).map(ExprId).find(|&e| text(e) == s).unwrap();
            assert_eq!(info.innermost_let(e), owner);
        }
    }
}
