//! Reachability (spec §15.2, S-242; R-80 (3), D-15): the functions and the
//! `const`s that the entries of a build reach in the supplied Core. For
//! the interpreter, see the pre-fold graph ([`ItemGraph::unsupported_in`]).
//!
//! An entry reaches, statically and in turn, the functions it calls, the
//! `const`s it reads and their values (their initializers before
//! evaluation), and the functions it takes as
//! values (`FnRef`, `Closure`). Whether a run passes the
//! expression is not looked at: a branch that is not taken, a loop that runs
//! zero times and the code after an early `return` are reached. A flow whose
//! instance the code makes is a call of its generated functions in Core (its
//! `render`, `process`, ...), and the generated functions call those of the
//! flows they instantiate, so following calls follows flows. A function used
//! as a value is reached where the value is made, whether or not it is
//! called (of one wrapped, its wrapper, which calls it), and an anonymous
//! function given to `array.from_fn` is expanded in place.

use std::collections::BTreeSet;

use crate::ir::{ConstId, Expr, FnId, Module};
use crate::walk::{walk_block, walk_expr};
use crate::{
    FloatKind, ItemGraph,
    prim::{MathFn, Prim},
};

/// What the roots reach, each in the order of its ids.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Reach {
    pub fns: BTreeSet<FnId>,
    pub consts: BTreeSet<ConstId>,
}

impl Reach {
    /// Every expression of what was reached, depth first: the bodies of the
    /// functions, then the unevaluated initializers of the `const`s, each in the order of
    /// its ids.
    pub fn walk(&self, m: &Module, f: &mut dyn FnMut(&Expr)) {
        for &id in &self.fns {
            if let Some(b) = &m.fn_(id).body {
                walk_block(b, f);
            }
        }
        for &c in &self.consts {
            if let Some(e) = m.const_(c).init_expr() {
                walk_expr(e, f);
            }
        }
    }
}

/// Reachability in the supplied Core, including changes by folding and
/// evaluation. The graph kept on the module predates those changes.
pub fn reach(m: &Module, roots: &[FnId]) -> Reach {
    let graph = ItemGraph::of(m);
    let seen = graph.reach_from_entries(m, roots);
    let reached = |&node: &u32| seen[node as usize];
    Reach {
        fns: graph.fn_node.iter().enumerate().filter(|(_, n)| reached(n)).map(|(i, _)| FnId(i as u32)).collect(),
        consts: graph
            .const_node
            .iter()
            .enumerate()
            .filter(|(_, n)| reached(n))
            .map(|(i, _)| ConstId(i as u32))
            .collect(),
    }
}

/// FP properties reached from the test entries of one flow (§13.4).
#[derive(Debug, Default)]
pub struct FlowFp {
    pub transcendentals: BTreeSet<(MathFn, FloatKind)>,
    pub relaxed: bool,
}

/// In `m.flows` order. Use the evaluated Core, as for C emission, without
/// the interpreter's implicit edges from math primitives into soft.
pub fn flow_fp(m: &Module) -> Vec<FlowFp> {
    let graph = ItemGraph::of(m);
    let mut relaxed: Vec<_> = m.fns.iter().map(|f| f.fp_relaxed).collect();
    for flow in m.flows.iter().filter(|f| f.fp_relaxed) {
        for f in flow.fns.generated() {
            relaxed[f.0 as usize] = true;
        }
    }
    m.flows
        .iter()
        .map(|flow| {
            let f = &flow.fns;
            let roots: Vec<_> = std::iter::once(f.init).chain(f.process).collect();
            let seen = graph.reach_from_entries(m, &roots);
            let mut fp = FlowFp::default();
            for (&node, &marked) in graph.fn_node.iter().zip(&relaxed) {
                if !seen[node as usize] {
                    continue;
                }
                fp.relaxed |= marked;
                for (prim, _) in &graph.uses[node as usize] {
                    if let Prim::Math(mf, k) = *prim
                        && !mf.is_exact()
                    {
                        fp.transcendentals.insert((mf, k));
                    }
                }
            }
            fp
        })
        .collect()
}

/// The entries that will run in the interpreter (§6.6, §18.2).
#[derive(Debug, Clone, Copy)]
pub enum InterpRoots {
    Consts,
    ConstsAndTests,
    /// Constants and the build entries (WASM).
    ConstsAndExports,
    ConstsTestsAndExports,
    /// Initializers and flow entries run by the interpreter (§11.6).
    ConstsAndFlows,
}

impl InterpRoots {
    /// Reached primitives in function then constant id order, to bind soft.
    pub(crate) fn uses(self, m: &Module) -> impl Iterator<Item = &(crate::prim::Prim, onsa_diag::Span)> {
        let graph = &m.graph;
        let mut roots = graph.const_node.clone();
        if matches!(self, Self::ConstsAndTests | Self::ConstsTestsAndExports) {
            for (i, f) in m.fns.iter().enumerate() {
                if f.test.is_some() {
                    roots.push(graph.fn_node[i]);
                }
            }
        }
        if matches!(self, Self::ConstsTestsAndExports) {
            for &(_, i) in &m.exports.flows {
                roots.extend(m.flows[i].fns.test_entries().map(|f| graph.fn_node[f.0 as usize]));
            }
        }
        if matches!(self, Self::ConstsAndFlows) {
            roots.extend(m.flows.iter().flat_map(|flow| flow.fns.entries()).map(|f| graph.fn_node[f.0 as usize]));
        }
        if matches!(self, Self::ConstsAndExports) {
            roots.extend(crate::export::roots(m).into_iter().map(|f| graph.fn_node[f.0 as usize]));
        }
        let seen = graph.reach(roots, true);
        graph
            .fn_node
            .iter()
            .chain(&graph.const_node)
            .filter(move |&&n| seen[n as usize])
            .flat_map(|&n| &graph.uses[n as usize])
    }
}
