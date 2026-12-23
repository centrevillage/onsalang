//! V-22 (R-319): the Core of an item is at most [`CORE_DEPTH_LIMIT`] nodes
//! deep. It is counted with a stack of its own, not by recursion, so a Core
//! of any depth is counted, and before every walk that recurses: the other
//! rules, `rt_cycles`, `fold`, `storage`, `moves`, `dump`, the interpreter
//! and the backends recurse at most that deep.

use onsa_diag::Span;

use super::{Rule, VerifyError};
use crate::ir::{Block, Expr, Module, Place, Stmt};
use crate::walk::{Child, Part, PlaceRole, Role, block_children, expr_children, place_children, stmt_children};

/// The nodes a level of the source (§2.5) may lower to, in [`CORE_DEPTH_LIMIT`].
/// Measured, not derived from lowering (R-592): the most is 11
/// (2026-12-11, an arm of a `match` on a call with a `FixedStr` literal
/// pattern and a guard), and the forms of the depth 256 are held under 12 a
/// level by a test (`onsa_tests`); the rest is room for a form not yet met.
pub const NODES_PER_LEVEL: u32 = 16;

/// The nodes on a path from the root of an item down (a block, a statement,
/// an expression and a place are each one; the body of a function and the
/// initializer of a `const` are 1).
///
/// The limit holds the two conditions of the plan (W8-01, part 1, 7.2):
/// (1) a correct program of the source depth 256 (§2.5) passes, unless the
/// values of its `const`s nest past it (a chain of declarations, the rest of
/// R-319: an internal error): [`NODES_PER_LEVEL`] a level and 128 nodes
/// more (4224); (2) every node a stage after lowering recurses on takes at
/// most [`STACK_PER_NODE`], and the limit of them fits in
/// [`onsa_diag::stack::STACK_SIZE`] (the assertion below).
pub const CORE_DEPTH_LIMIT: u32 = NODES_PER_LEVEL * onsa_syntax::parser::NESTING_LIMIT + 128;

/// The most stack a Core node takes in a stage that recurses on the Core
/// after lowering: a loose bound, here and not in `onsa_diag::stack`, which
/// knows no Core. Measured on aarch64-apple-darwin in a debug build (the
/// stack painted under each stage, `heavy_measure_the_stack_of_check_lowering_and_c`):
/// the stage that takes the most, the C backend, which is not optimized,
/// takes up to 21 K a node (2026-12-01, again 2026-12-11, `a +% (a +% ...)`
/// and a nested literal); lowering with the normal form and the verifier up
/// to 5.8 K (2026-12-11, `for_index`: a `for` whose body writes a nested
/// value; `par_sums` 5.0 K).
pub const STACK_PER_NODE: usize = 33 << 10;

/// The stack of a command that is not for the nodes a stage recurses on:
/// the frames of the command above the stage and the stage's own frames
/// that do not grow with the depth.
#[cfg(not(target_arch = "wasm32"))]
const STACK_NOT_FOR_NODES: usize = 8 << 20;

// The limit of nodes, each at its most, fits in the stack of a command
// (4224 × 33 K is 136 MiB of 160 MiB; at the 21 K measured, 87 MiB).
// The browser has a smaller stack and recovers from traps (S-1504).
#[cfg(not(target_arch = "wasm32"))]
const _: () = assert!(CORE_DEPTH_LIMIT as usize * STACK_PER_NODE <= onsa_diag::stack::STACK_SIZE - STACK_NOT_FOR_NODES);

#[derive(Clone, Copy)]
enum Node<'a> {
    Block(&'a Block),
    Stmt(&'a Stmt),
    Expr(&'a Expr),
    Place(&'a Place, PlaceRole),
}

/// V-22 for every item of `m`: the first item deeper than the limit, at its
/// first node found past it.
pub(crate) fn module(m: &Module) -> Result<(), VerifyError> {
    let mut stack = Vec::new();
    for (name, root, at) in roots(m) {
        depth(root, at, CORE_DEPTH_LIMIT, &mut stack).map_err(|at| VerifyError {
            rule: Rule::V22,
            fn_name: name.clone(),
            span: Some(at),
            message: format!("the Core is deeper than {CORE_DEPTH_LIMIT} nodes"),
        })?;
    }
    Ok(())
}

/// The depth of each item of `m` (a `const` and a function with a body),
/// by its name, with no limit: for the tests and measurements of how deep a
/// form lowers. Counted as V-22 counts, with no recursion.
pub fn item_depths(m: &Module) -> Vec<(&str, u32)> {
    let mut stack = Vec::new();
    let mut depth_of = |root, at| depth(root, at, u32::MAX, &mut stack).expect("no node is deeper than no limit");
    roots(m).map(|(name, root, at)| (name.as_str(), depth_of(root, at))).collect()
}

/// The depth of the deepest item of `m`, with no limit (the tests).
#[cfg(test)]
pub(crate) fn deepest(m: &Module) -> u32 {
    item_depths(m).into_iter().map(|(_, d)| d).max().unwrap_or(0)
}

/// The root of each item of `m`, with its name and position.
fn roots(m: &Module) -> impl Iterator<Item = (&String, Node<'_>, Span)> {
    let consts = m.consts.iter().filter_map(|c| Some((&c.name, Node::Expr(c.init_expr()?), c.span)));
    let fns = m.fns.iter().filter_map(|f| Some((&f.name, Node::Block(f.body.as_ref()?), f.span)));
    let homes =
        m.fns.iter().flat_map(|f| f.homes.iter().map(|h| (&f.name, Node::Place(&h.at, PlaceRole::Alias), f.span)));
    consts.chain(fns).chain(homes)
}

/// The depth under `root`, or the position of the first node found deeper
/// than `limit`. A block and a place have the position of their parent.
fn depth<'a>(root: Node<'a>, at: Span, limit: u32, stack: &mut Vec<(Node<'a>, u32, Span)>) -> Result<u32, Span> {
    stack.clear();
    stack.push((root, 1, at));
    let mut deepest = 0;
    while let Some((node, d, at)) = stack.pop() {
        if d > limit {
            return Err(at);
        }
        deepest = deepest.max(d);
        let mut push = |(n, at): (Node<'a>, Span)| stack.push((n, d + 1, at));
        match node {
            Node::Block(b) => block_children(b, Role::Read, &mut |p| match p {
                Part::Stmt(s) => push((Node::Stmt(s), s.span)),
                Part::Value(v, _) => push((Node::Expr(v), v.span)),
            }),
            Node::Stmt(s) => stmt_children(s, &mut |c| push(of(c, at))),
            Node::Expr(e) => expr_children(e, &mut |c| push(of(c, at))),
            Node::Place(p, role) => place_children(p, role, &mut |c| push(of(c, at))),
        }
    }
    Ok(deepest)
}

/// The node of a child, with its position (a block and a place have none: `at`, the parent's).
fn of(c: Child<'_>, at: Span) -> (Node<'_>, Span) {
    match c {
        Child::Expr(e, ..) => (Node::Expr(e), e.span),
        Child::Block(b, ..) => (Node::Block(b), at),
        Child::Place(p, role) => (Node::Place(p, role), at),
    }
}
