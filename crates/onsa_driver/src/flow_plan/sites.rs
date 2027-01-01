//! Source positions (tools §2, S-1522). No byte offsets escape into the plan.
use super::*;
use onsa_diag::internal::bug;
use onsa_sema::{
    FlowInfo, InitArg, LocalId, NodeId, Owner,
    flow_names::{Delay, OUTPUT_SCOPE},
};
use onsa_syntax::{
    Token, TokenKind,
    ast::{Ast, ExprId, ExprKind},
};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Key {
    Let(Vec<String>),
    Input(Vec<String>),
    Unnamed,
    Output,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Callee {
    Delay(Delay),
    Flow(String),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Step {
    Arg(Callee, usize),
    Cond(Modifier, usize),
    Par,
}

pub(super) struct Source<'a> {
    ast: &'a Ast,
    text: &'a str,
    code: Vec<Token>,
}

impl<'a> Source<'a> {
    pub fn new(m: &'a onsa_sema::Module) -> Self {
        let lexed;
        let tokens = match &m.tree {
            Some(t) => t.cst.tokens(),
            None => {
                lexed = onsa_syntax::lex(m.file, &m.text);
                &lexed.tokens
            }
        };
        // Ignore trailing commas before computing any text ranges (tools §2, S-1525).
        let mut tokens = tokens.iter().filter(|t| t.kind.is_code()).peekable();
        let mut code = Vec::new();
        while let Some(t) = tokens.next() {
            if t.kind == TokenKind::Comma
                && tokens
                    .peek()
                    .is_some_and(|n| matches!(n.kind, TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace))
            {
                continue;
            }
            code.push(*t);
        }
        Self { ast: &m.parsed.ast, text: &m.text, code }
    }

    // Keep just the interval spanned by the expressions of this body.
    pub fn tokens(&self, rows: &mut [Row]) -> Vec<(String, String)> {
        let ranges = rows.iter().filter_map(|r| r.text);
        let Some(first) = ranges.clone().map(|r| r.0).min() else { return vec![] };
        let end = ranges.map(|(i, n)| i + n).max().unwrap();
        for (start, _) in rows.iter_mut().filter_map(|r| r.text.as_mut()) {
            *start -= first;
        }
        self.code[first..end].iter().map(|t| (format!("{:?}", t.kind), t.span.text_in(self.text).into())).collect()
    }
}

struct Site {
    key: Key,
    path: Vec<Step>,
    text: (usize, usize),
}

pub(super) struct Sites {
    expressions: HashMap<ExprId, Site>,
    values: HashMap<LocalId, Key>,
}

// Tools §2. Parents precede their children. Only written names enter the
// key, with two unbindable components for a discard and the output.
// Keep the original single-level encoding and individual value fields.
fn keys(info: &FlowInfo) -> (Vec<Key>, HashMap<LocalId, Key>) {
    let name = |v: LocalId| info.body.locals[v.0 as usize].name.clone();
    let mut values: HashMap<_, _> = info.inputs.iter().map(|&v| (v, Key::Input(vec![name(v)]))).collect();
    let mut bindings = Vec::with_capacity(info.output_index() + 1);
    let mut direct = info.direct_lets().map(|(k, _)| k).peekable();
    for (k, l) in info.all_lets().iter().enumerate() {
        let prefix = match l.parent {
            Some(p) => match &bindings[p] {
                Key::Let(path) => path.clone(),
                Key::Unnamed => vec!["_".into()],
                _ => unreachable!(),
            },
            None if direct.next_if_eq(&k).is_some() => Vec::new(),
            None => vec![OUTPUT_SCOPE.into()],
        };
        let binding = |v: Option<LocalId>| {
            let mut path = prefix.clone();
            path.push(v.map_or_else(|| "_".into(), name));
            Key::Let(path)
        };
        if l.state {
            values.extend(l.locals.iter().map(|&v| (v, binding(Some(v)))));
        }
        bindings.push(if prefix.is_empty() && l.binds_none() {
            Key::Unnamed
        } else {
            binding(l.locals.first().copied())
        });
    }
    bindings.push(Key::Output);
    (bindings, values)
}

impl Sites {
    pub fn new(src: &Source, a: &onsa_sema::Analysis, info: &FlowInfo) -> Self {
        let mut steps = HashMap::new();
        let mut replicas = HashMap::new();
        for (i, node) in info.nodes.iter().enumerate() {
            match &node.kind {
                PlanKind::Instance { callee, args, .. } => {
                    let name = declaration(a, callee.flow);
                    for (j, &arg) in args.iter().enumerate() {
                        steps.insert(arg, Step::Arg(Callee::Flow(name.clone()), j));
                    }
                }
                PlanKind::Par { body, state, .. } => {
                    replicas.insert(*body, NodeId(i as u32));
                    if *state {
                        steps.insert(*body, Step::Par);
                    }
                }
                PlanKind::Prev { arg, init, .. }
                | PlanKind::Delay { arg, init, .. }
                | PlanKind::Vdelay { arg, init, .. } => {
                    let delay = node.kind.delay().unwrap();
                    let step = |j| Step::Arg(Callee::Delay(delay), j);
                    steps.insert(*arg, step(Delay::SAVED));
                    if let PlanKind::Vdelay { d, .. } = node.kind {
                        steps.insert(d, step(delay.d_index().unwrap()));
                    }
                    if let InitArg::Init(x) | InitArg::Const(x) = init {
                        let j = delay.init_index();
                        steps.insert(*x, step(j));
                    }
                }
            }
            let (mut when, mut reset) = (0, 0);
            for link in &node.chain {
                if let Some(c) = link.cond {
                    let n = if link.modifier == Modifier::When { &mut when } else { &mut reset };
                    steps.insert(c, Step::Cond(link.modifier, *n));
                    *n += 1;
                }
            }
        }

        let mut sites = HashMap::new();
        let mut walk = |root, key: &Key, owner| {
            let mut path = vec![];
            // A walk starts at each binding. A hoist in its initializer
            // may live outside any replica surrounding that binding.
            let mut scopes = Vec::new();
            let pars = info.around(owner);
            if let Some(&p) = pars.first() {
                scopes.push((info.node(p).owner, 0));
                scopes.extend(pars.into_iter().map(|p| (Owner::Par(p), 0)));
            }
            scopes.push((owner, 0));
            let mut stack = vec![(root, 0, scopes.len())];
            while let Some((e, depth, level)) = stack.pop() {
                path.truncate(depth);
                scopes.truncate(level);
                if let Some(&p) = replicas.get(&e) {
                    // The parent row already holds the path to the replica.
                    scopes.push((Owner::Par(p), depth));
                }
                if let Some(step) = steps.remove(&e) {
                    path.push(step);
                }
                let node = info.node_of.get(&e).map(|&n| info.node(n).owner);
                let hoist = info.hoist_of(e).map(|h| info.hoist(h));
                if node.is_some() || hoist.is_some() {
                    let span = src.ast.expr(e).span;
                    let index = |at| src.code.partition_point(|t| t.span.start < at);
                    let start = index(span.start);
                    let text = (start, index(span.end) - start);
                    // Only init and param hoists may live in an enclosing scope.
                    let &(owner, mut base) = scopes.last().unwrap();
                    if let Some(h) = hoist {
                        let outer = matches!(h.stage, ClockStage::Init | ClockStage::Param);
                        let Some(&(_, start)) = scopes.iter().find(|&&(o, _)| o == h.owner && (outer || o == owner))
                        else {
                            bug(Some(span), "misplaced hoisted field")
                        };
                        base = start;
                    }
                    let site = Site { key: key.clone(), path: path[base..].to_vec(), text };
                    if node.is_some_and(|o| o != owner) || sites.insert(e, site).is_some() {
                        bug(Some(span), "repeated or misplaced flow expression");
                    }
                }
                let mut push = |child| stack.push((child, path.len(), scopes.len()));
                if let Some(&receiver) = info.modifiers.get(&e) {
                    // The receiver is transparent. Only a condition has a step.
                    let expr = src.ast.expr(e);
                    let ExprKind::Call { args, .. } = &expr.kind else {
                        bug(Some(expr.span), "expected a modifier call")
                    };
                    for arg in args.iter().rev() {
                        push(arg.expr);
                    }
                    push(receiver);
                } else {
                    for child in src.ast.value_exprs(e).into_iter().rev() {
                        push(child);
                    }
                }
            }
        };
        let (bindings, values) = keys(info);
        for (i, l) in info.all_lets().iter().enumerate() {
            walk(l.init, &bindings[i], Owner::Let(i as u32));
        }
        if let Some(e) = info.output {
            walk(e, &bindings[info.output_index()], Owner::Output);
        }
        // A head and a hoist can occupy the very same expression. Check
        // both indices so finding one cannot hide a missing entry for the other.
        let check = |e, expected: usize, actual: Option<u32>| {
            if actual != Some(expected as u32) || !sites.contains_key(&e) {
                bug(Some(src.ast.expr(e).span), "missing flow expression");
            }
        };
        for (i, n) in info.nodes.iter().enumerate() {
            check(n.expr, i, info.node_of.get(&n.expr).map(|id| id.0));
        }
        for (i, h) in info.hoists.iter().enumerate() {
            check(h.expr, i, info.hoist_of(h.expr).map(|id| id.0));
        }
        Self { expressions: sites, values }
    }

    pub fn set(&self, info: &FlowInfo, of: FieldOf, row: &mut Row) {
        let e = match of {
            FieldOf::Input(l) | FieldOf::Let(l) => return row.key = Some(self.values[&l].clone()),
            FieldOf::Hoist(h) => info.hoist(h).expr,
            FieldOf::Node(n, Part::Own | Part::Buf) => info.node(n).expr,
            _ => return, // Fixed fields and pieces (these refer to their head).
        };
        let site = &self.expressions[&e];
        row.key = Some(site.key.clone());
        row.path = site.path.clone();
        row.text = Some(site.text);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nested_let_keys_ignore_display_numbers_and_replicas() {
        // The names case is split by the slice that opens its forms.
        let names = include_str!("../../../../tests/spec/flow/flow_inner_let_names.onsa");
        let names_bb = include_str!("../../../../tests/spec/flow/flow_inner_let_names_bb.onsa");
        let names_c = include_str!("../../../../tests/spec/flow/flow_inner_let_names_c.onsa");
        let bindings = |src: &str, name| {
            let mut loaded = crate::Loaded::from_input(crate::PackageInput::single_file("m.onsa", src)).unwrap();
            let a = crate::analyze_loaded(&mut loaded).unwrap();
            let id = crate::graph::find_flow(&a, name, None).unwrap();
            let f = a.analysis.plan(FlowId::decl(id)).unwrap();
            let (keys, values) = keys(f);
            assert_eq!(values[&f.inputs[0]], Key::Input(vec!["x".into()]));
            keys
        };
        let key = |path: &str| Key::Let(path.split('.').map(String::from).collect());
        assert_eq!(bindings(names, "pic"), [key("z"), key("z.d"), key("z.d"), key("saws"), key("saws.p"), Key::Output]);
        assert_eq!(
            bindings(names, "replicas"),
            [
                key("saws"),
                key("saws.p"),
                key("saws.q"),
                key("saws._"),
                key("ys"),
                key("ys.prev_0"),
                key("m"),
                key("m.r"),
                key("m.r.c"),
                key("m.t"),
                Key::Output,
            ]
        );
        assert_eq!(
            bindings(names_bb, "same_names"),
            [
                key("v"),
                key("v.d"),
                key("v.d"),
                key("v.d"),
                key("s"),
                key("s.prev_0"),
                key("line"),
                key("line.buf"),
                Key::Output,
            ]
        );
        assert_eq!(
            bindings(names_c, "depth"),
            [key("z"), key("z.a"), key("z.a.b"), key("z.a.g"), key("w"), key("w.c"), key("_out.o"), Key::Output,]
        );
    }

    #[test]
    fn hoists_inside_and_outside_a_replica_keep_the_inner_key() {
        let src = "pub flow f(x: F32 at sample, p: F32 at param) -> F32 at sample {
  let a = par i in 0..<2 {
    let q = x * (p * 2.0) + x * (p * F32.from(i))
    q + prev~(x)
  }
  a[0] + a[1]
}";
        let mut loaded = crate::Loaded::from_input(crate::PackageInput::single_file("m.onsa", src)).unwrap();
        let a = crate::analyze_loaded(&mut loaded).unwrap();
        assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
        let id = crate::graph::find_flow(&a, "f", None).unwrap();
        let f = a.analysis.plan(FlowId::decl(id)).unwrap();
        let module = a.analysis.ast(&a.pkg, a.analysis.def(id).module).unwrap();
        let sites = Sites::new(&Source::new(module), &a.analysis, f);
        assert_eq!(f.hoists.len(), 2);
        for h in &f.hoists {
            assert_eq!(sites.expressions[&h.expr].key, Key::Let(vec!["a".into(), "q".into()]));
        }
    }

    #[test]
    fn nested_let_keys_distinguish_discard_and_output() {
        let src = "pub flow f(x: F32 at sample) -> F32 at sample {
  let _ = {
    let d = x
    d
  }
  let _ = {
    let d = x
    d
  }
  {
    let (_, d, e) = (x, x, x)
    d + e
  }
}";
        let mut loaded = crate::Loaded::from_input(crate::PackageInput::single_file("m.onsa", src)).unwrap();
        let a = crate::analyze_loaded(&mut loaded).unwrap();
        assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
        let id = crate::graph::find_flow(&a, "f", None).unwrap();
        let f = a.analysis.plan(FlowId::decl(id)).unwrap();
        let discard = Key::Let(vec!["_".into(), "d".into()]);
        let output = Key::Let(vec!["_out".into(), "d".into()]);
        assert_eq!(keys(f).0, [Key::Unnamed, discard.clone(), Key::Unnamed, discard, output, Key::Output]);
    }
}
