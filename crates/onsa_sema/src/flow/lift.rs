//! The candidate that lifts a thing with state out of a place that is not
//! evaluated on every sample into a new `let` before its statement (§11.5,
//! S-1172): the E0811 of a branch, a guard and a later condition of a chain,
//! and the E0806 of the right of `&&` / `||`. Made of the AST and the names
//! of the body alone (a check of the names stage could make it too).

use onsa_diag::hash::HashSet;
use onsa_diag::{Edit, Fix};
use onsa_syntax::ast::{Ast, CallKind, ExprId, ExprKind, Ident};

use crate::flow_names::FlowBuiltin;
use crate::names::body::{BodyNames, PathRes};
use crate::{Analysis, DefId};

/// What the candidate reads of the flow `def`: its module's AST and text,
/// and the record of the names of its body.
pub(in crate::flow) struct Body<'a> {
    pub(in crate::flow) a: &'a Analysis,
    pub(in crate::flow) def: DefId,
    pub(in crate::flow) ast: &'a Ast,
    pub(in crate::flow) text: &'a str,
    pub(in crate::flow) names: &'a BodyNames,
}

/// The statement of the body that holds a thing: the initializer of a `let`
/// or the output (`root`), and the start of the statement (`start`).
#[derive(Debug, Clone, Copy)]
pub(in crate::flow) struct Stmt {
    pub(in crate::flow) root: ExprId,
    pub(in crate::flow) start: u32,
    /// Initializer of the innermost marked let around the use (§12.4).
    pub(in crate::flow) bulk: Option<onsa_diag::Span>,
}

pub(in crate::flow) enum Blocked {
    Binding,
    Feedback,
    Bulk,
}

/// The candidate that moves the thing with state `thing`, the outermost in
/// its place (the walk reports that one: a node before its arguments, a
/// `par` before its body; of two side by side the first, S-1190), into a
/// new `let` right before `stmt`, at the indent of its line, and writes the
/// name of that `let` in its place. The name is `<kind>_<n>` (`kind` the kind
/// of its node, §11.6), the first `n` that no binding of the body, parameter
/// of the heading or name of the module has (§5.1), and `per` the tick it is
/// computed on (§11.9; none of a delay, of the tick of its first argument).
/// No candidate if that move loses a binding, a delay or a bulk placement (§11.2, §12.4).
// S-1190: of two things with state side by side, the one at the place of
// the diagnostic only is moved; the other stays, the error of the next
// round.
pub(in crate::flow) fn lift(
    b: &Body,
    thing: ExprId,
    outside: ExprId,
    kind: &str,
    stmt: Stmt,
    per: Option<&str>,
    branch: Option<onsa_diag::Span>,
) -> Result<Fix, Blocked> {
    let dest = destinations(b, stmt, outside);
    if stmt.bulk.is_some_and(|init| !init.contains(dest.stmt.start)) {
        return Err(Blocked::Bulk);
    }
    reads_seen(b, thing, Some(dest))?;
    let per = per.filter(|_| !branch.is_some_and(|s| s.contains(dest.stmt.start)));
    let span = b.ast.inside(thing);
    let stmt = dest.stmt;
    let name = free_name(b, kind, span);
    let src = span.text_in(b.text);
    let line = b.text[..stmt.start as usize].rfind('\n').map_or(0, |k| k + 1);
    let indent: String = b.text[line..stmt.start as usize].chars().take_while(|c| matches!(c, ' ' | '\t')).collect();
    let open = if dest.bare_arm { "{ " } else { "" };
    let head = format!("{open}let {name} = ");
    let moved = (head.len() as u32, (head.len() + src.len()) as u32);
    let mut edits = vec![
        Edit::insert(span.file, stmt.start, format!("{head}{src}\n{indent}")).with_writers(&[moved]),
        Edit::replace(span, name.as_str()),
    ];
    if dest.bare_arm {
        edits.push(Edit::insert(span.file, b.ast.expr(stmt.root).span.end, " }"));
    }
    let on = per.map_or(String::new(), |per| format!(" on every {per}"));
    Ok(Fix::new(format!("compute it{on} in a new `let {name}` before this statement"), edits))
}

/// The expressions under `root` that hold `thing`, the outermost first
/// (`root` too, not `thing`). One walk of `root`.
fn around(ast: &Ast, root: ExprId, thing: ExprId) -> Vec<ExprId> {
    let mut todo = vec![(root, 0)];
    let mut path = Vec::new();
    while let Some((x, depth)) = todo.pop() {
        path.truncate(depth);
        if x == thing {
            return path;
        }
        path.push(x);
        todo.extend(ast.work_exprs(x).into_iter().map(|y| (y, depth + 1)));
    }
    onsa_diag::internal::bug(Some(ast.expr(thing).span), "a thing with state outside its statement")
}

#[derive(Clone, Copy)]
pub(in crate::flow) struct Destination {
    stmt: Stmt,
    bare_arm: bool,
}

/// The last block before entering the outermost forbidden position (§11.5).
/// A bare arm counts as a block, but an `else if` link does not.
/// Stop before the first argument of a delay: an inner binding there
/// could cross the boundary of a feedback loop (§11.2).
fn destinations(b: &Body, stmt: Stmt, outside: ExprId) -> Destination {
    let ast = b.ast;
    let path = around(ast, stmt.root, outside);
    let mut dest = Destination { stmt, bare_arm: false };
    for (&x, child) in path.iter().zip(path.iter().copied().skip(1).chain([outside])) {
        if first_argument(b, x) == Some(child) {
            break;
        }
        if let ExprKind::Block(block) = &ast.expr(x).kind {
            let start = ast.expr(child).span.start;
            let start =
                block.stmts.iter().map(|&s| ast.stmt(s).span).find(|s| s.contains(start)).map_or(start, |s| s.start);
            dest = Destination { stmt: Stmt { root: child, start, ..stmt }, bare_arm: false };
        } else if let ExprKind::Match { arms, .. } = &ast.expr(x).kind
            && child != outside
            && !matches!(ast.expr(child).kind, ExprKind::Block(_))
            && arms.iter().any(|arm| arm.body == child)
        {
            // Only enter an arm that allows the thing. An explicit block
            // supplies its own statement on the next step.
            let stmt = Stmt { root: child, start: ast.expr(child).span.start, ..stmt };
            dest = Destination { stmt, bare_arm: true };
        }
    }
    dest
}

fn first_argument(b: &Body, x: ExprId) -> Option<ExprId> {
    match &b.ast.expr(x).kind {
        ExprKind::Call { callee, kind: CallKind::Flow, args }
            if matches!(b.names.paths.get(callee), Some(PathRes::FlowBuiltin(FlowBuiltin::Delay(_)))) =>
        {
            args.first().map(|a| a.expr)
        }
        _ => None,
    }
}

/// A resolved binding outside the initializer or tail containing the use
/// belongs to the destination block or an ancestor. Inside, only bindings
/// moving with `thing` survive. A `^name` must keep a delay around it.
/// Without a destination (E0815), require visibility at the top level.
pub(in crate::flow) fn reads_seen(b: &Body, thing: ExprId, dest: Option<Destination>) -> Result<(), Blocked> {
    let span = b.ast.expr(thing).span;
    let mut todo = vec![(thing, false)];
    while let Some((x, fed)) = todo.pop() {
        let kind = &b.ast.expr(x).kind;
        if matches!(kind, ExprKind::Feedback(_)) && !fed {
            return Err(Blocked::Feedback);
        }
        if let Some(PathRes::Local(id)) = b.names.paths.get(&x) {
            let binding = &b.names.bindings[id.0 as usize];
            let hidden = match dest {
                Some(d) => b.ast.expr(d.stmt.root).span.contains(binding.span.start),
                None => b.names.scopes[binding.scope.0 as usize].parent.is_some(),
            };
            if hidden && !span.contains(binding.span.start) {
                return Err(Blocked::Binding);
            }
        }
        let first = first_argument(b, x);
        todo.extend(b.ast.work_exprs(x).into_iter().map(|y| (y, fed || Some(y) == first)));
    }
    Ok(())
}

/// The first `<kind>_<n>` that is no binding of the body, no parameter of
/// the heading and hides no name of the module (the one test of a
/// declaration, [`crate::names::hides`]).
fn free_name(b: &Body, kind: &str, span: onsa_diag::Span) -> String {
    let bound: HashSet<&str> = b.names.bindings.iter().map(|x| x.name.as_str()).collect();
    let generics = crate::body::generics_of(b.a, b.def);
    let module = b.a.def(b.def).module;
    let taken = |name: &str| {
        let id = Ident { name: name.to_string(), span };
        bound.contains(name)
            || generics.iter().any(|g| g.name == name)
            || crate::names::hides(b.a, module, &id, None, true).is_some()
    };
    // A flow named with a trailing `_` (`foo_`) gives `foo_0`, not `foo__0`, which §2.3 forbids (E0320).
    let name = |n: u32| if kind.ends_with('_') { format!("{kind}{n}") } else { super::plan::names::local(kind, n) };
    (0..).map(name).find(|n| !taken(n)).unwrap_or_default()
}

#[cfg(test)]
mod tests;
