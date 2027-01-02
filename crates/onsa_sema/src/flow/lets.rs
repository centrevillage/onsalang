//! The declaration order of a flow's bindings, shared by all plan tables.

use onsa_syntax::ast::Ast;

use super::reads::UseId;
use super::*;
use crate::names::body::{BodyNames, Origin};

#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
enum Root {
    Inner(usize),
    Use(UseId),
}

pub(super) type ArmReads = HashMap<(ExprId, u32), Vec<ExprId>>;

/// §11.5. The reverse edges of value reads, shared by all stages of a declaration.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub(super) struct Uses {
    roots: HashMap<ExprId, Root>,
    readers: Vec<Vec<ExprId>>,
    #[serde(skip)]
    pub(super) raised: ArmReads,
}

/// The actual argument stage and the prefix of choices it decides (§11.5).
#[derive(Clone, Copy, PartialOrd, Ord, PartialEq, Eq)]
pub(super) struct Argument {
    pub(super) reach: usize,
    pub(super) at: ClockStage,
    pub(super) expr: ExprId,
}

#[derive(Clone, Copy, Default)]
pub(super) struct Terminal {
    /// Reaches a direct initializer or the output, possibly through a part.
    pub(super) value: bool,
    // The shortest prefix suffices for every enclosing binding, even
    // through a chain with many readers. Keep its stage as a witness.
    pub(super) part: Option<Argument>,
    pub(super) ordinary: Option<Span>,
    pub(super) unplaced: bool,
}

impl Uses {
    pub(super) fn new(ast: &Ast, body: &BodyInfo, names: &BodyNames, cx: &FlowCx) -> Self {
        let inner = |k: usize| !cx.scopes.direct(cx.pending[k].block);
        if !(0..cx.pending.len()).any(inner) {
            return Self::default();
        }
        let mut uses = Self { readers: vec![Vec::new(); cx.pending.len()], ..Self::default() };
        let mut arms = HashMap::default();
        let mut reads = ArmReads::default();
        let heads = cx.node_exprs();
        let position = Root::Use(UseId::Position);
        let mut todo = Vec::new();
        todo.extend(cx.output.map(|e| (e, position)));
        for (k, p) in cx.pending.iter().enumerate() {
            todo.push((p.init, if inner(k) { Root::Inner(k) } else { position }));
        }
        for call in &cx.calls {
            let mods = cx.chains.get(&call.expr).into_iter().flat_map(|c| &c.mods);
            for e in call.args.iter().copied().chain(mods.filter_map(|m| m.plan.cond)) {
                todo.push((e, Root::Use(UseId::Part(e))));
            }
        }
        while let Some((e, root)) = todo.pop() {
            uses.roots.insert(e, root);
            // Feedback is a read (§11.5), even though it does not order values.
            if heads.contains_key(&e) {
                continue;
            }
            if let ExprKind::Match { scrutinee, arms: ref branches, .. } = ast.expr(e).kind {
                for (i, arm) in branches.iter().enumerate() {
                    arms.insert((scrutinee, i as u32), ast.expr(arm.body).span);
                }
            }
            if let Some(&Target::Local(id)) = body.targets.get(&e) {
                if let Some(&k) = cx.let_of_local.get(&id)
                    && inner(k)
                {
                    uses.readers[k].push(e);
                } else if let Origin::Arm { scrutinee, arm } = names.bindings[id.0 as usize].origin {
                    reads.entry((scrutinee, arm)).or_default().push(e);
                }
            }
            todo.extend(ast.value_exprs(e).into_iter().map(|x| (x, root)));
        }
        for (key, mut es) in reads {
            let Some(&span) = arms.get(&key) else { continue };
            uses.in_arm(ast, cx, span, &mut es);
            if !es.is_empty() {
                uses.raised.insert(key, es);
            }
        }
        uses
    }

    /// S-1636. A guard cannot depend on its own choice. Follow readers only
    /// within the arm body, once per binding even when many parts share it.
    fn in_arm(&self, ast: &Ast, cx: &FlowCx, span: Span, es: &mut Vec<ExprId>) {
        let inside = |e| span.contains(ast.expr(e).span.start);
        let reached = |e, seen: &HashMap<usize, Option<bool>>| match self.roots[&e] {
            Root::Use(UseId::Part(arg)) => inside(arg),
            Root::Use(UseId::Position) => false,
            Root::Inner(k) => seen.get(&k) == Some(&Some(true)),
        };
        let mut seen = HashMap::default();
        let mut todo = Vec::new();
        es.retain(|&e| {
            if !inside(e) {
                return false;
            }
            todo.push((e, false));
            while let Some((x, finish)) = todo.pop() {
                let Root::Inner(k) = self.roots[&x] else { continue };
                if finish {
                    let part = self.readers[k].iter().any(|&r| reached(r, &seen));
                    seen.insert(k, Some(part));
                } else if inside(cx.pending[k].init) && !seen.contains_key(&k) {
                    // None breaks cycles through feedback or erroneous self-references.
                    seen.insert(k, None);
                    todo.push((x, true));
                    todo.extend(self.readers[k].iter().map(|&r| (r, false)));
                }
            }
            reached(e, &seen)
        });
    }

    pub(super) fn is_empty(&self) -> bool {
        self.readers.is_empty()
    }

    pub(super) fn initializer(&self, e: ExprId) -> Option<usize> {
        match self.roots.get(&e) {
            Some(Root::Inner(k)) => Some(*k),
            _ => None,
        }
    }

    /// §11.5. Before cutting the guards of an argument, find the
    /// statements its value reads, including through other statements.
    /// After marking, include actual reads in event expressions too.
    pub(super) fn part_bindings(
        &self,
        ast: &Ast,
        info: &FlowInfo,
        marked: Option<(&HashMap<ExprId, Argument>, &reads::Marked)>,
    ) -> Vec<Option<ClockStage>> {
        let mut part = vec![None; self.readers.len()];
        if !self.is_empty() {
            let lets = info.all_lets();
            for k in value_order(lets.iter().map(|l| l.parent)).into_iter().rev() {
                part[k] = self.readers[k]
                    .iter()
                    .filter_map(|e| match self.roots[e] {
                        Root::Inner(j) if lets[k].parent == Some(j) => part[j].map(|_| ClockStage::SAMPLE),
                        Root::Inner(j) => part[j],
                        Root::Use(UseId::Part(x)) => Some(if ast.expr(x).span.contains(lets[k].span.start) {
                            ClockStage::SAMPLE
                        } else {
                            marked.and_then(|(args, _)| args.get(&x)).map_or(ClockStage::SAMPLE, |a| a.at)
                        }),
                        Root::Use(UseId::Position) => marked.and_then(|(_, m)| {
                            let Target::Local(v) = info.body.targets[e] else { return None };
                            m.read_at.get(&v)?.iter().copied().find(|s| matches!(s, ClockStage::Event(_)))
                        }),
                    })
                    .min();
            }
        }
        part
    }

    /// Readers precede their dependencies. Only arguments marked for a
    /// separate evaluation count here; periodic reads stay at their position.
    pub(super) fn terminals(
        &self,
        ast: &Ast,
        info: &FlowInfo,
        parts: &HashMap<ExprId, Argument>,
        reads: &HashSet<ExprId>,
    ) -> Vec<Terminal> {
        if self.is_empty() {
            return Vec::new();
        }
        let lets = info.all_lets();
        let mut out = vec![Terminal::default(); lets.len()];
        for k in value_order(lets.iter().map(|l| l.parent)).into_iter().rev() {
            for &e in &self.readers[k] {
                let root = self.roots[&e];
                let via = match root {
                    Root::Inner(j) => {
                        let mut via = out[j];
                        // The argument's prefix is checked at j. Choices inside
                        // its initializer belong to the value, not that prefix.
                        if lets[k].parent == Some(j)
                            && let Some(arg) = &mut via.part
                        {
                            arg.reach = usize::MAX;
                        }
                        via
                    }
                    Root::Use(UseId::Part(x)) => {
                        // An argument contributes to the value only if the
                        // part's result does, even when it runs separately.
                        let value =
                            info.innermost_let(x).is_none_or(|j| info.scopes.direct(lets[j].block) || out[j].value);
                        Terminal { value, part: parts.get(&x).copied(), ..Terminal::default() }
                    }
                    Root::Use(UseId::Position) => Terminal { value: true, ..Terminal::default() },
                };
                out[k].value |= via.value;
                out[k].part = out[k].part.into_iter().chain(via.part).min();
                out[k].unplaced |= via.unplaced || !reads.contains(&e);
                // Follow the enclosing initializer and aliases to their ordinary
                // read (or their value if unread). A sibling computation reads here.
                let span = match root {
                    Root::Inner(j) if lets[k].parent == Some(j) || lets[j].init == e => {
                        via.ordinary.unwrap_or_else(|| ast.expr(lets[j].init).span)
                    }
                    _ => ast.expr(e).span,
                };
                if (via.part.is_none() || via.ordinary.is_some())
                    && out[k].ordinary.is_none_or(|s| span.start < s.start)
                {
                    out[k].ordinary = Some(span);
                }
            }
        }
        out
    }
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub(super) struct Scopes {
    body: Option<ExprId>,
    // SPEC-GAP(S-1645): statements in a default are numbered and typed,
    // but the clock walk skips the entire default that contains them.
    #[serde(skip)]
    pub(super) defaults: HashMap<usize, std::ops::Range<usize>>,
    inner: HashMap<ExprId, usize>,
    /// Lexical par of a binding, independent of the path taken by marking.
    pub(super) replica: HashMap<usize, ExprId>,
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
        self.visit_lets(ast, body, None, None);
    }

    fn visit_lets(&mut self, ast: &Ast, e: ExprId, parent: Option<usize>, replica: Option<ExprId>) {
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
                if let Some(p) = replica {
                    self.scopes.replica.insert(k, p);
                }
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
                    self.visit_lets(ast, d.value, Some(k), replica);
                    if self.pending.len() > k + 1 {
                        self.scopes.defaults.insert(k, k + 1..self.pending.len());
                    }
                }
                self.visit_lets(ast, init, Some(k), replica);
            }
        }
        let replica = if matches!(ast.expr(e).kind, ExprKind::Par { .. }) { Some(e) } else { replica };
        for child in ast.value_exprs(e) {
            self.visit_lets(ast, child, parent, replica);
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
