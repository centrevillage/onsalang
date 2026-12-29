//! Static dependencies of the lowered items (§6.6, §15.2, S-173).
//! Walk each body once, including branches a later fold may remove.

use std::collections::{HashMap, HashSet};

use onsa_diag::{Diagnostic, Span, Stage};
use onsa_sema::{Analysis, Package};

use crate::ir::*;
use crate::prim::Prim;
use crate::walk::{self, Child, Part, Role};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Kind {
    Reads,
    Calls,
    Takes,
    Drops,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Edge {
    to: u32,
    kind: Kind,
    span: Span,
}

/// Nodes are numbered as added. Binding soft can append both functions
/// and constants without moving a node or revisiting a body.
#[derive(Clone, Debug, Default)]
pub struct ItemGraph {
    pub(crate) fn_node: Vec<u32>,
    pub(crate) const_node: Vec<u32>,
    out: Vec<Vec<Edge>>,
    pub(crate) uses: Vec<Vec<(Prim, Span)>>,
    sites: Vec<BuildSites>,
}

/// The uses a build checks before folding (§15.2), including repeated
/// calls to the same function and uses in loops later removed.
#[derive(Clone, Debug, Default)]
pub struct BuildSites {
    pub calls: Vec<(FnId, Span)>,
    pub reads: Vec<(ConstId, Span)>,
    pub drops: Vec<(Place, Span, Option<FnId>)>,
    pub types: Vec<(CTy, Span)>,
    pub results: Vec<CTy>,
}

/// Which initializers to visit in the pre-fold graph (§15.2).
pub enum EvalRoots<'a> {
    Consts,
    Functions(&'a [FnId]),
}

impl ItemGraph {
    /// The items as written in Core. Only lowering adds the interpreter's
    /// implicit calls to soft, with `extend` after binding it.
    pub fn of(m: &Module) -> Self {
        let mut graph = Self::default();
        graph.add_items(m);
        graph
    }

    fn add_items(&mut self, m: &Module) {
        let (fs, cs) = (self.fn_node.len(), self.const_node.len());
        let mut nodes = self.out.len() as u32..;
        self.fn_node.extend(nodes.by_ref().take(m.fns.len() - fs));
        self.const_node.extend(nodes.take(m.consts.len() - cs));
        for f in &m.fns[fs..] {
            let mut item = Item::new(self);
            if let Some(b) = &f.body {
                item.block(b);
            }
            let sites = std::mem::take(&mut item.sites);
            let (out, uses) = item.finish();
            self.out.push(out);
            self.uses.push(uses);
            self.sites.push(sites);
        }
        for c in &m.consts[cs..] {
            let mut item = Item::new(self);
            match c.init() {
                Some(ConstInit::Expr(e)) => item.expr(e),
                Some(ConstInit::Fn(g)) => item.function(*g, Kind::Calls, c.span),
                Some(ConstInit::All(k, _)) => {
                    item.out.push(Edge { to: self.const_node[k.0 as usize], kind: Kind::Reads, span: c.span });
                }
                Some(ConstInit::Fold(nodes)) => {
                    for &n in nodes {
                        let crate::FoldNode::Leaf(k) = n else { continue };
                        item.out.push(Edge { to: self.const_node[k.0 as usize], kind: Kind::Reads, span: c.span });
                    }
                }
                None => {}
            }
            let (out, uses) = item.finish();
            self.out.push(out);
            self.uses.push(uses);
        }
    }

    /// Include the helpers and constants of soft, and link math uses in
    /// both the original and the newly lowered items.
    pub(crate) fn extend(&mut self, m: &Module) {
        self.add_items(m);
        for (out, uses) in self.out.iter_mut().zip(&self.uses) {
            let mut linked = HashSet::new();
            for &(ref prim, span) in uses {
                if let Prim::Math(f, k) = *prim
                    && let Some(&g) = m.soft.get(&(f, k))
                    && linked.insert(g)
                {
                    out.push(Edge { to: self.fn_node[g.0 as usize], kind: Kind::Calls, span });
                }
            }
        }
    }

    /// Functions taken as values, including in constant initializers.
    pub(crate) fn taken(&self) -> HashSet<FnId> {
        let nodes: HashSet<_> = self.out.iter().flatten().filter(|e| e.kind == Kind::Takes).map(|e| e.to).collect();
        self.fn_node.iter().zip(0..).filter_map(|(n, i)| nodes.contains(n).then_some(FnId(i))).collect()
    }

    /// Iterative even on long chains of calls and constant reads.
    pub(crate) fn reach(&self, stack: Vec<u32>, follow_drops: bool) -> Vec<bool> {
        self.follow(stack, None, |kind| follow_drops || kind != Kind::Drops)
    }

    fn follow(&self, mut stack: Vec<u32>, evaluated: Option<&Module>, take: impl Fn(Kind) -> bool) -> Vec<bool> {
        let mut seen = vec![false; self.out.len()];
        let mut values = HashSet::new();
        let mut roots = Vec::new();
        if let Some(m) = evaluated {
            roots.resize(self.out.len(), None);
            for (&node, c) in self.const_node.iter().zip(&m.consts) {
                roots[node as usize] = c.outcome();
            }
        }
        while let Some(node) = stack.pop() {
            let i = node as usize;
            if !seen[i] {
                seen[i] = true;
                if let Some(m) = evaluated {
                    match roots[i] {
                        Some(Outcome::Value(v)) => {
                            stack.extend(m.values.fns(*v, &mut values).into_iter().map(|f| self.fn_node[f.0 as usize]));
                            continue;
                        }
                        Some(Outcome::Skipped | Outcome::Deferred(_)) => continue,
                        _ => {}
                    }
                }
                stack.extend(self.out[i].iter().filter(|e| take(e.kind)).map(|e| e.to));
            }
        }
        seen
    }

    /// Follow evaluated values instead of initializer edges, both for the
    /// pre-fold diagnostics and for generation from the folded Core.
    pub(crate) fn reach_from_entries(&self, m: &Module, fs: &[FnId]) -> Vec<bool> {
        self.follow(fs.iter().map(|f| self.fn_node[f.0 as usize]).collect(), Some(m), |k| k != Kind::Drops)
    }

    /// The functions of a build, including their drops, in id order.
    pub fn build_sites<'a>(
        m: &'a Module,
        fs: &[FnId],
    ) -> impl Iterator<Item = (FnId, &'a BuildSites, &'a [(Prim, Span)])> {
        let graph = &m.graph;
        let seen = graph.follow(fs.iter().map(|f| graph.fn_node[f.0 as usize]).collect(), Some(m), |_| true);
        graph
            .fn_node
            .iter()
            .enumerate()
            .filter(move |&(_, &n)| seen[n as usize])
            .map(|(i, &n)| (FnId(i as u32), &graph.sites[i], graph.uses[n as usize].as_slice()))
    }

    /// Uses the interpreter cannot provide, once per source position.
    /// A test reaches only values of constants. Initializers have already
    /// been checked as independent roots (S-866).
    pub fn unsupported_in(
        &self,
        roots: EvalRoots<'_>,
        supports: fn(&Prim) -> bool,
    ) -> (Vec<(&Prim, Span)>, Vec<ConstId>) {
        let seen = match roots {
            EvalRoots::Consts => self.reach(self.const_node.clone(), true),
            EvalRoots::Functions(fs) => {
                self.follow(fs.iter().map(|f| self.fn_node[f.0 as usize]).collect(), None, |k| k != Kind::Reads)
            }
        };
        let mut uses = Vec::new();
        let mut bad = Vec::new();
        for (i, ps) in self.uses.iter().enumerate().filter(|(i, _)| seen[*i]) {
            for (p, at) in ps {
                if !supports(p) {
                    uses.push((p, *at));
                    bad.push(i);
                }
            }
        }
        uses.sort_by_key(|&(_, at)| at);
        uses.dedup_by_key(|(_, at)| *at);
        if bad.is_empty() || matches!(roots, EvalRoots::Functions(_)) {
            return (uses, Vec::new());
        }
        // Mark all initializers reaching a bad use, even through a cycle
        // or an untaken branch. Walk backwards once for all uses.
        let mut incoming = vec![Vec::new(); self.out.len()];
        for (i, edges) in self.out.iter().enumerate() {
            for e in edges {
                incoming[e.to as usize].push(i);
            }
        }
        let mut blocked = vec![false; self.out.len()];
        while let Some(i) = bad.pop() {
            if !std::mem::replace(&mut blocked[i], true) {
                bad.extend(&incoming[i]);
            }
        }
        let ids =
            self.const_node.iter().enumerate().filter(|&(_, n)| blocked[*n as usize]).map(|(i, _)| ConstId(i as u32));
        (uses, ids.collect())
    }

    /// E0312 groups constants by declaration before finding cycles, but
    /// follows calls through the actual instances (§6.6, S-173).
    pub fn const_cycles(&self, m: &Module, a: &Analysis, pkg: &Package) -> (Vec<bool>, Vec<Diagnostic>) {
        let mut first = HashMap::new();
        let mut rep: Vec<_> = (0..self.out.len()).collect();
        for (c, &n) in m.consts.iter().zip(&self.const_node) {
            if c.kind != ConstKind::Clock {
                rep[n as usize] = *first.entry(c.decl).or_insert(n as usize);
            }
        }
        let mut adj = vec![Vec::new(); rep.len()];
        for (i, edges) in self.out.iter().enumerate() {
            adj[rep[i]].extend(edges.iter().map(|e| rep[e.to as usize]));
        }
        let (component, cyclic) = onsa_sema::cyclic(&adj);
        let mut groups = vec![Vec::new(); rep.len()];
        let mut failed = Vec::new();
        for (c, &n) in m.consts.iter().zip(&self.const_node) {
            let r = rep[n as usize];
            failed.push(cyclic[r]);
            if cyclic[r] && r == n as usize {
                groups[component[r]].push(c);
            }
        }
        let mut diagnostics = Vec::new();
        if !failed.contains(&true) {
            return (failed, diagnostics);
        }
        let flat = onsa_sema::flatten(pkg);
        let mut notes = vec![Vec::new(); rep.len()];
        for (f, &n) in m.fns.iter().zip(&self.fn_node) {
            let group = component[n as usize];
            if groups[group].is_empty() {
                continue;
            }
            let Some(d) = crate::rt_cycles::written(a, f) else { continue };
            let edge = self.out[n as usize].iter().find(|e| component[rep[e.to as usize]] == group).unwrap();
            notes[group].push((edge.span, format!("this use in `{}` is in the cycle", a.shown_name(d))));
        }
        for (group, via) in groups.into_iter().zip(notes) {
            if !group.is_empty() {
                let (code, what) = onsa_sema::CONST_CYCLE;
                let (clocks, declared): (Vec<_>, Vec<_>) = group.into_iter().partition(|c| c.kind == ConstKind::Clock);
                let mut d = if declared.is_empty() {
                    // S-1354: flow declaration order, then expression order within the flow.
                    let first = clocks.iter().min_by_key(|c| (c.decl.0, c.span.start)).unwrap();
                    Diagnostic::new(
                        Stage::Build,
                        code,
                        first.span,
                        format!("this expression at the clock `const` refers to itself ({what})"),
                    )
                } else {
                    let decls = declared.into_iter().map(|c| c.decl).collect();
                    onsa_sema::cycle_diagnostic((a, &flat), (Stage::Build, code, what), decls, None).1
                };
                for c in clocks {
                    if c.span != d.span {
                        d = d.with_note(c.span, "this expression at the clock `const` is in the cycle");
                    }
                }
                // Several instances can point to the same use in the source.
                let mut seen = HashSet::new();
                let unique = via.iter().filter(|note| seen.insert(*note));
                diagnostics.push(unique.fold(d, |d, (at, note)| d.with_note(*at, note)));
            }
        }
        (failed, diagnostics)
    }

    /// Tarjan numbers sinks first. Group by component in linear time,
    /// keeping constant id order inside each component.
    pub fn const_order(&self) -> Vec<ConstId> {
        let adj: Vec<_> = self.out.iter().map(|es| es.iter().map(|e| e.to as usize).collect()).collect();
        let (component, _) = onsa_sema::cyclic(&adj);
        let mut groups = vec![Vec::new(); adj.len()];
        for (i, &node) in self.const_node.iter().enumerate() {
            groups[component[node as usize]].push(ConstId(i as u32));
        }
        groups.into_iter().flatten().collect()
    }
}

/// The dependencies of one item, in walk order. Recurse only within
/// the item (V-22), visiting statements too for the implicit drops.
struct Item<'a> {
    graph: &'a ItemGraph,
    sites: BuildSites,
    types: HashSet<CTy>,
    out: Vec<Edge>,
    uses: Vec<(Prim, Span)>,
}

impl<'a> Item<'a> {
    fn new(graph: &'a ItemGraph) -> Self {
        Self { graph, sites: BuildSites::default(), types: HashSet::new(), out: Vec::new(), uses: Vec::new() }
    }

    fn finish(mut self) -> (Vec<Edge>, Vec<(Prim, Span)>) {
        // Keep the first position of each kind of edge.
        let mut seen = HashSet::new();
        self.out.retain(|e| seen.insert((e.to, e.kind)));
        (self.out, self.uses)
    }

    fn function(&mut self, g: FnId, kind: Kind, span: Span) {
        if kind != Kind::Drops {
            self.sites.calls.push((g, span));
        }
        self.out.push(Edge { to: self.graph.fn_node[g.0 as usize], kind, span });
    }

    fn block(&mut self, b: &Block) {
        walk::block_children(b, Role::Read, &mut |part| match part {
            Part::Value(e, _) => self.expr(e),
            Part::Stmt(s) => {
                if let StmtKind::Drop { ref place, via, .. } = s.kind {
                    self.sites.drops.push((place.clone(), s.span, via));
                    if let Some(g) = via {
                        self.function(g, Kind::Drops, s.span);
                    }
                }
                walk::stmt_children(s, &mut |c| self.child(c));
            }
        });
    }

    fn expr(&mut self, e: &Expr) {
        let span = e.span;
        if Types::builtin(e.ty).is_none() && self.types.insert(e.ty) {
            self.sites.types.push((e.ty, span));
        }
        match &e.kind {
            ExprKind::Const(c) | ExprKind::ConstOnPath(c) => {
                self.sites.reads.push((*c, span));
                self.out.push(Edge { to: self.graph.const_node[c.0 as usize], kind: Kind::Reads, span });
            }
            ExprKind::Call { callee: Callee::Fn(g), .. } => self.function(*g, Kind::Calls, span),
            ExprKind::FnRef(g) | ExprKind::Closure { fn_: g, .. } => self.function(*g, Kind::Takes, span),
            ExprKind::Prim { prim, .. } => {
                self.sites.results.push(e.ty);
                self.uses.push((prim.clone(), span));
            }
            _ => {}
        }
        walk::expr_children(e, &mut |c| self.child(c));
    }

    fn child(&mut self, c: Child<'_>) {
        match c {
            Child::Expr(e, ..) => self.expr(e),
            Child::Block(b, ..) => self.block(b),
            Child::Place(p, role) => walk::place_children(p, role, &mut |c| self.child(c)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tests::{core, core_opts};

    #[test]
    fn clock_cycles_keep_separate_points_and_prefer_declarations() {
        let (_, pkg, a) = crate::tests::checked(
            "const A: U32 = 1\npub flow f(x: U32 at sample) -> U32 at sample { x }\npub flow g(x: U32 at sample) -> U32 at sample { x }",
        );
        let def = |name| crate::tests::own_def(&a, name);
        let (decl, f, g) = (def("A"), def("f"), def("g"));
        let at = |start| Span::new(a.def(f).span.file, start, start + 1);
        for (last, expected, notes) in [(decl, a.def(decl).name_span, 2), (f, at(36), 2)] {
            let mut m = Module::default();
            // g -> later of f -> declaration or earlier of f -> g. A fourth
            // entry of f only reads the cycle; it is not part of it.
            for (owner, pos, to) in [(g, 92, 1), (f, 48, 2), (last, 36, 0), (f, 32, 1)] {
                let v = Expr::new(Types::U32, at(pos), ExprKind::Const(ConstId(to)));
                let mut c = ConstDef::new("k".into(), v.ty, v.span, owner, ConstInit::Expr(v));
                if owner != decl {
                    c.kind = ConstKind::Clock;
                }
                m.consts.push(c);
            }
            let (failed, ds) = ItemGraph::of(&m).const_cycles(&m, &a, &pkg);
            assert_eq!(failed, [true, true, true, false]);
            assert_eq!(ds.len(), 1);
            assert_eq!((ds[0].code, ds[0].span), (onsa_diag::Code::E0312, expected));
            assert_eq!(ds[0].notes.len(), notes);
            assert!(ds[0].notes.iter().all(|n| matches!(n.span, Some(s) if s == at(92) || s == at(48))));
        }
    }

    #[test]
    fn reads_a_constant_in_each_body_position() {
        // One read per function so a second edge cannot mask a missed child.
        let bodies = [
            "C",
            "let x = C\nx",
            "let (x, y) = (C, 1)\nx + y",
            "var x = 0\nx = C\nx",
            "var a = [0; 2]\na[C] = 1\na[0]",
            "var a = [0; 2]\na[id(C)] = 1\na[0]",
            "var a = [S { x: 0 }; 2]\na[C].x = 1\na[0].x",
            "for _ in C ..< 2 {}\n1",
            "for _ in 0 ..< C {}\n1",
            "var x = 0\nfor _ in 0 ..< 2 { x = x + C }\nx",
            "if C > 0 { 1 } else { 2 }",
            "if true { C } else { 2 }",
            "if true { 1 } else { C }",
            "match C { 0 => 1, _ => 2 }",
            "match id(1) { 0 => C, _ => 2 }",
            "match Some(C) { Some(x) => x, None => 0 }",
            "if true { return C }\n1",
            "[C, 1][0]",
            "[1, 2][C]",
            "[C; 2][0]",
            "(C, 1).0",
            "(S { x: C }).x",
            "id(C)",
            "[id, id][C].(1)",
            "{ let _ = id(1)\nC }",
            "var x = 0\nwhile x < C { x = x + 1 }\nx",
            "var x = 0\nwhile x < 1 { x = x + C }\nx",
            "assert C > 0\n1",
            "if false && C > 0 { 1 } else { 2 }",
            "if true || C > 0 { 1 } else { 2 }",
            "C + 1",
            "let _ = C as U64\n1",
            "let a = par i in 0 ..< 2 { C + i }\na[0]",
        ];
        let mut src = String::from("const C: U32 = 1\npub struct S { x: U32 }\nfn id(x: U32) -> U32 { x }\n");
        for (i, body) in bodies.iter().enumerate() {
            src.push_str(&format!("fn f{i}() -> U32 {{\n{body}\n}}\n"));
        }
        let m = core(&src);
        let graph = &m.graph;
        let c = graph.const_node[m.consts.iter().position(|c| c.name == "t.C").unwrap()];
        for (i, body) in bodies.iter().enumerate() {
            let name = format!("t.f{i}");
            let f = graph.fn_node[m.fns.iter().position(|f| f.name == name).unwrap()];
            assert!(graph.out[f as usize].iter().any(|e| e.kind == Kind::Reads && e.to == c), "{name}: {body}");
        }
    }

    #[test]
    fn reads_through_a_call_and_takes_and_drops_are_distinct_edges() {
        let m = core(
            "const A: U32 = f()\nfn f() -> U32 { B + B }\nconst B: U32 = 1\n\
             const F: fn() -> U32 = f\n\
             pub struct H {\n  b: Buf[F32],\n}\n\
             pub fn take(move h: H) uses {Alloc} {\n}\n",
        );
        let graph = &m.graph;
        let function = |name| graph.fn_node[m.fns.iter().position(|f| f.name == name).unwrap()];
        let constant = |name| graph.const_node[m.consts.iter().position(|c| c.name == name).unwrap()];
        let edges = |n: u32| graph.out[n as usize].iter().map(|e| (e.kind, e.to)).collect::<Vec<_>>();
        assert_eq!(edges(constant("t.A")), [(Kind::Calls, function("t.f"))]);
        assert_eq!(edges(function("t.f")), [(Kind::Reads, constant("t.B"))]);
        assert_eq!(edges(constant("t.F")), [(Kind::Takes, function("t.f"))]);
        assert_eq!(edges(function("t.take")), [(Kind::Drops, function("__drop.N3_t.H"))]);
        let order = graph.const_order();
        let rank = |name| order.iter().position(|&id| m.const_(id).name == name).unwrap();
        assert!(rank("t.B") < rank("t.A"));
    }

    #[test]
    fn a_math_use_calls_soft_and_waits_for_its_constants() {
        onsa_diag::stack::run(|| {
            let m = core_opts(
                "use std.math.{sin}\nconst S: F32 = sin(2.0)\n",
                crate::LowerOptions {
                    soft: crate::SoftFor::InterpRoots(crate::InterpRoots::Consts),
                    ..Default::default()
                },
            );
            let graph = &m.graph;
            let s = graph.const_node[0] as usize;
            let &[(Prim::Math(f, k), span)] = graph.uses[s].as_slice() else { panic!("expected sin") };
            let to = graph.fn_node[m.soft[&(f, k)].0 as usize];
            assert_eq!(graph.out[s], [Edge { to, kind: Kind::Calls, span }]);
            let order = graph.const_order();
            let rank = |name: &str| order.iter().position(|&id| m.const_(id).name.ends_with(name)).unwrap();
            assert!(rank(".F32_PIO2_1") < rank("t.S"));
        });
    }
}
