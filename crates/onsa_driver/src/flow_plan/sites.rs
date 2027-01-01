//! Source positions (tools §2, S-1522). No byte offsets escape into the plan.
use super::*;
use onsa_diag::internal::bug;
use onsa_sema::{FlowInfo, InitArg, NodeId, Owner, flow_names::Delay};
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

pub(super) struct Sites(HashMap<ExprId, Site>);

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
        let mut walk = |root, key: Key, owner| {
            let mut path = vec![];
            let mut scopes = vec![(owner, 0)];
            let mut stack = vec![(root, 0, 1)];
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
        for (i, l) in info.all_lets().iter().enumerate() {
            let key = match l.locals.first() {
                Some(id) => Key::Let(info.signal_names(*id)),
                None => Key::Unnamed,
            };
            walk(l.init, key, Owner::Let(i as u32));
        }
        if let Some(e) = info.output {
            walk(e, Key::Output, Owner::Output);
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
        Self(sites)
    }

    pub fn set(&self, info: &FlowInfo, of: FieldOf, row: &mut Row) {
        let e = match of {
            FieldOf::Input(l) => return row.key = Some(Key::Input(info.signal_names(l))),
            FieldOf::Let(l) => return row.key = Some(Key::Let(info.signal_names(l))),
            FieldOf::Hoist(h) => info.hoist(h).expr,
            FieldOf::Node(n, Part::Own | Part::Buf) => info.node(n).expr,
            _ => return, // Fixed fields and pieces (these refer to their head).
        };
        let site = &self.0[&e];
        row.key = Some(site.key.clone());
        row.path = site.path.clone();
        row.text = Some(site.text);
    }
}
