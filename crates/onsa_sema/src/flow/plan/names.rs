//! The names of the state of a flow (§11.6, S-1138, S-1136, S-148): the
//! one place that makes them. A node has a name inside the part of the body
//! that holds it ([`Owner`]) and a path, its name after the scope of that
//! part: `a.prev_0`, `_out.lp_0`, `m.par_0.lp_0`, or the name of the `let`
//! whose whole value it is. Every name the processor makes is of a form no
//! user writes (`_` first or a `.` in it, §2.3), so none is reserved.

use onsa_diag::hash::HashMap;
use onsa_syntax::ast::{Ast, ExprId, ExprKind};

use super::super::PendingLet;
use super::super::nodes::holds_state;
use super::{FlowInfo, NodeId, Port};
use super::{Owner, Part, PlanNode};
use crate::body::{BodyInfo, LocalId};
use crate::flow_names::OUTPUT_SCOPE;
use crate::names::body::BodyNames;

/// `<kind>_<n>`: the name of the node `n` of a kind in a scope (`prev_0`,
/// `lp_1`, `par_0`), and of the hoisted field `n` (`_hoist_0` of
/// [`crate::flow_names::HOIST`]).
pub(in crate::flow) fn local(kind: &str, n: u32) -> String {
    format!("{kind}_{n}")
}

pub(in crate::flow) use crate::flow_names::qualify;

/// The field of the part `p` of a node whose own field is `field`:
/// `<field>.buf`, `<field>.w`, `<field>.init`, `<field>._gather_<b>_<i>`
/// (of the condition at the place `at` of its chain `<field>._gather_<b>_c<at>`),
/// `<field>._deal_<b>` (§11.6, S-1208); of the guard m of its chain
/// `<field>._on_<m>`, `<field>._tick_<m>` and `<field>._held_<m>`, but the
/// held output of the guard `outermost`, which its caller reads, `<field>.held`;
/// of a delay a guard stops, `<field>._ran`; its `<field>._open` and `<field>._back_<at>`.
// S-1220: the names and the order of the fields of a guard, of the ring
// of a condition and of `_ran`, `_open` and `_back_<at>`.
pub(in crate::flow) fn part(field: &str, p: Part, outermost: Option<u32>) -> String {
    match p {
        Part::Held(g) if Some(g) == outermost => format!("{field}.held"),
        Part::Held(g) => format!("{field}._held_{g}"),
        Part::On(g) => format!("{field}._on_{g}"),
        Part::Count(g) => format!("{field}._tick_{g}"),
        Part::Own => field.to_string(),
        Part::Init => format!("{field}.init"),
        Part::Buf => format!("{field}.buf"),
        Part::W => format!("{field}.w"),
        Part::K => format!("{field}.k"),
        Part::F => format!("{field}.f"),
        Part::Gather { bound, port: Port::Input(i) } => format!("{field}._gather_{bound}_{i}"),
        Part::Gather { bound, port: Port::Cond(at) } => format!("{field}._gather_{bound}_c{at}"),
        Part::Deal(bound) => format!("{field}._deal_{bound}"),
        Part::Ran => format!("{field}._ran"),
        Part::Open => format!("{field}._open"),
        Part::Back(at) => format!("{field}._back_{at}"),
    }
}

impl PlanNode {
    /// The name of the node in the struct that holds it: its name in
    /// the replica of a `par` (the replica is the scope), else its path.
    pub fn field_name(&self, info: &FlowInfo) -> &str {
        info.relative(self.owner, &self.path)
    }
}

impl FlowInfo {
    pub(super) fn relative<'a>(&self, owner: Owner, path: &'a str) -> &'a str {
        match self.replica(owner) {
            Some(p) => &path[self.node(p).path.len() + 1..],
            None => path,
        }
    }
}

/// The scope of the nodes of each `let` (§11.6, S-1136), of the first name
/// each binds in its pattern: that name, or `_<m>` when it binds none, `m`
/// counting those `let`s in their order from 0.
fn let_scopes<'a>(first: impl Iterator<Item = Option<&'a str>>) -> Vec<String> {
    let mut unnamed = 0;
    let mut scope = |name: Option<&str>| match name {
        Some(name) => name.to_string(),
        None => {
            unnamed += 1;
            format!("_{}", unnamed - 1)
        }
    };
    first.map(&mut scope).collect()
}

/// The scopes of the `let`s whose locals are `locals`, in their order
/// ([`let_scopes`]): of the nodes and of the hoisted fields.
pub(in crate::flow) fn scopes<'a>(locals: impl Iterator<Item = &'a [LocalId]>, body: &BodyInfo) -> Vec<String> {
    let first = locals.map(|l| match crate::flow::binds_none(l) {
        true => None,
        false => Some(body.locals[l[0].0 as usize].name.as_str()),
    });
    let_scopes(first)
}

/// Interleave bindings and nodes so that each qualifier is available
/// before its children, and sibling arms share a counter (§11.6).
pub(super) fn nested(info: &mut super::FlowInfo, parents: &[Option<Owner>]) {
    enum Site {
        Let(usize),
        Node(usize),
    }
    let lets = info.all_lets().iter().enumerate().map(|(k, l)| (l.span.start, Site::Let(k)));
    let nodes = info.nodes.iter().enumerate().map(|(i, n)| (n.span.start, Site::Node(i)));
    let mut order: Vec<_> = lets.chain(nodes).collect();
    order.sort_by_key(|x| x.0);
    let mut paths = vec![String::new(); info.output_index()];
    let mut signals = HashMap::default();
    let mut counts = HashMap::<String, usize>::default();
    let mut path = |prefix: &str, name: &str| {
        let discard = name == "_";
        let name = if prefix.is_empty() { name.to_owned() } else { qualify(prefix, name) };
        let n = counts.entry(name.clone()).or_default();
        *n += 1;
        match *n {
            _ if discard => format!("{name}{}", *n - 1),
            1 => name,
            _ => format!("{name}#{n}"),
        }
    };
    for (_, item) in order {
        match item {
            Site::Let(k) => {
                let l = info.let_at(k);
                let name = |v: &LocalId| info.body.locals[v.0 as usize].name.as_str();
                let prefix = match parents[k] {
                    None => "",
                    Some(Owner::Let(p)) => &paths[p as usize],
                    Some(Owner::Par(p)) => &info.node(p).path,
                    Some(Owner::Output) => OUTPUT_SCOPE,
                };
                for v in &l.locals {
                    signals.insert(*v, path(prefix, name(v)));
                }
                paths[k] = l.locals.first().map_or_else(|| path(prefix, "_"), |v| signals[v].clone());
            }
            Site::Node(i) => {
                let node = &info.nodes[i];
                let prefix = match node.owner {
                    Owner::Let(k) if node.whole => {
                        let full = &paths[k as usize];
                        if !info.child_lets(node.owner).is_empty() && !info.gone(NodeId(i as u32)) {
                            node.parts(|p, outermost| {
                                if p != Part::Own {
                                    path("", &part(full, p, outermost));
                                }
                            });
                        }
                        std::sync::Arc::make_mut(&mut info.nodes[i].shape).path = full.clone();
                        continue;
                    }
                    Owner::Let(k) => &paths[k as usize],
                    Owner::Par(p) => &info.node(p).path,
                    Owner::Output => OUTPUT_SCOPE,
                };
                let full = path(prefix, &node.name);
                std::sync::Arc::make_mut(&mut info.nodes[i].shape).path = full;
            }
        }
    }
    info.binding_paths = paths;
    info.signal_paths = signals;
}

/// The names of the nodes of a flow body while the walk records them, in
/// the order the names of their calls come in the text (the outer call
/// first): numbered by part of the body and kind (§11.6).
// S-1141: the body of each `par` counts by itself from 0, apart from
// the `let` or the output that holds the `par`.
// S-1142: a `par`, which has no field, takes a number of the kind `par`
// too, in one series with the `par`s.
pub(in crate::flow) struct Namer {
    numbers: HashMap<(Owner, String), u32>,
    /// The scope of the nodes of each `let`.
    scopes: Vec<String>,
    /// The initializer of each `let` of a single name, through its
    /// parentheses, and that name (S-148), but a replication whose body
    /// holds no state ([`holds_state`]): a `par`, no node of state, is
    /// named `<let>.par_N`, the whole value of its `let` or not (§11.6).
    // S-1143: a value in parentheses is the call itself (`let a =
    // (prev~(x))` is `a`); one under `at` is not (`let b = prev~(x) at
    // sample` is `b.prev_0`).
    whole: HashMap<ExprId, String>,
}

impl Namer {
    pub(in crate::flow) fn new(pending: &[PendingLet], ast: &Ast, body: &BodyInfo, of: &BodyNames) -> Namer {
        let named = |e: ExprId| !matches!(ast.expr(e).kind, ExprKind::Par { body, .. } if !holds_state(ast, body));
        let lets = pending.iter().map(|p| (value_call(of, p.init), p.name.clone()));
        let whole = lets.filter_map(|(e, n)| Some((e, n?))).filter(|&(e, _)| named(e)).collect();
        let scopes = scopes(pending.iter().map(|p| p.locals.as_slice()), body);
        Namer { numbers: HashMap::default(), scopes, whole }
    }

    /// The node `init`, the whole value of a `let` of a tick of a ratio, is
    /// named in its scope (`d.prev_0`), apart from the field of the value of
    /// the `let` (S-1139 (a)).
    pub(in crate::flow) fn apart(&mut self, init: ExprId) {
        self.whole.remove(&init);
    }

    /// Whether the node `e` is the whole value of a `let` of a single name
    /// and takes its name (S-148): the one place of the judgement.
    pub(in crate::flow) fn whole(&self, e: ExprId) -> bool {
        self.whole.contains_key(&e)
    }

    /// The name and the path of the node `e` of `kind` in `owner`; `par`
    /// is the path of the `par` that owns it. `None` of a part the body
    /// has not.
    pub(in crate::flow) fn name(
        &mut self,
        e: ExprId,
        owner: Owner,
        kind: &str,
        par: Option<&str>,
    ) -> Option<(String, String)> {
        if let Some(n) = self.whole.get(&e) {
            return Some((n.clone(), n.clone()));
        }
        let scope = match owner {
            Owner::Let(k) => self.scopes.get(k as usize)?.as_str(),
            Owner::Output => OUTPUT_SCOPE,
            Owner::Par(_) => par?,
        };
        let n = self.numbers.entry((owner, kind.to_string())).or_insert(0);
        *n += 1;
        let name = local(kind, *n - 1);
        let path = qualify(scope, &name);
        Some((name, path))
    }
}

/// What the initializer `init` of a `let` is the value of, its node if it
/// is a call of one: past the modifiers of a chain, the head (§11.9: the
/// value of a chain is the output of its head).
pub(in crate::flow) fn value_call(names: &BodyNames, init: ExprId) -> ExprId {
    names.modifier(init).map_or(init, |m| m.head)
}

/// The kind of a node of a delay or an instance (§11.6): the name of the
/// delay, or of the flow without its path (of a replication,
/// [`crate::flow_names::PAR`]).
pub(in crate::flow) fn kind<'a>(a: &'a crate::Analysis, k: &super::super::NodeKind) -> &'a str {
    match *k {
        super::super::NodeKind::Delay(d, _) => d.name(),
        super::super::NodeKind::Instance(callee) => &a.def(callee).name,
    }
}

#[cfg(test)]
mod tests;
