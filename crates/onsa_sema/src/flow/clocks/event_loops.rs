//! The event loops of §11.11. Keep the reads the clock solver sorts away,
//! then use its graph once it has finished with it.

use onsa_syntax::foreign::{self, RowId};

use super::*;

#[derive(Default)]
pub(super) struct Reads {
    pub(super) root: usize,
    pub(super) unread: Vec<(usize, usize)>,
    pub(super) enabled: bool,
    // Source position, reader, binding of `^x`. A nested reader may be walked later.
    pub(super) feedback: Vec<(u32, usize, usize)>,
    pub(super) delay: Option<ExprId>,
    pub(super) delay_of: HashMap<u32, ExprId>,
    // Reader, delay with an explicit init, dependencies of its first argument.
    pub(super) delays: Vec<(usize, ExprId, Vec<usize>)>,
}

struct EventLoops {
    missing: Vec<usize>,
    // Whether this delay also lies on a path back without a default.
    initialized: Vec<(ExprId, ExprId, bool)>,
}

/// Number just the components that contain a loop. Cutting a self edge
/// must leave no component number for that vertex.
fn loops_of(deps: &[Vec<usize>]) -> Vec<Option<usize>> {
    let mut ids = vec![None; deps.len()];
    for (id, component) in loops::components(deps).into_iter().enumerate() {
        if component.looped {
            for k in component.lets {
                ids[k] = Some(id);
            }
        }
    }
    ids
}

fn default_mark(ast: &Ast, p: &PendingLet) -> Option<Span> {
    match &ast.stmt(p.stmt).kind {
        StmtKind::Let { default, .. } => default.as_ref().map(|d| d.mark),
        _ => None,
    }
}

impl Walk<'_> {
    pub(super) fn first_default(&self) -> Option<Span> {
        self.a
            .def(self.def)
            .input_defaults(self.ast)
            .next()
            .map(|(_, d)| d.mark)
            .or_else(|| self.cx.pending.iter().find_map(|p| default_mark(self.ast, p)))
    }

    // Count the tail's implicit reads only at blocks reached by Deps. This
    // keeps clock cuts intact and includes them in an enclosing first argument.
    pub(super) fn unread_statements(&mut self, stmts: &[StmtId]) {
        for stmt in stmts {
            if let Some(&k) = self.cx.let_of_stmt.get(stmt)
                && self.cx.pending[k].locals.iter().all(|l| self.names.bindings[l.0 as usize].reads == 0)
            {
                self.event_reads.unread.push((self.event_reads.root, k));
            }
        }
    }

    fn event_loops(&mut self, mut deps: Vec<Vec<usize>>) -> EventLoops {
        for &(parent, k) in &self.event_reads.unread {
            deps[parent].push(k);
        }
        let full = loops_of(&deps);
        for (k, p) in self.cx.pending.iter().enumerate() {
            if default_mark(self.ast, p).is_some() {
                deps[k].clear();
            }
        }
        let cut = loops_of(&deps);
        let mut covered = vec![false; deps.len()];
        let mut initialized = Vec::new();
        let event = |e: &ExprId| self.out.exprs.get(e).is_some_and(|c| c.is_event());
        // SPEC-GAP(S-1647): any first-argument edge on the loop counts, even
        // without a caret. Suppress E0816 throughout its remaining component.
        for &(root, delay, ref reads) in &self.event_reads.delays {
            let on_loop = |ids: &[Option<usize>]| ids[root].filter(|&id| reads.iter().any(|&k| ids[k] == Some(id)));
            if on_loop(&full).is_some() && event(&delay) {
                let remaining = on_loop(&cut);
                if let Some(id) = remaining {
                    covered[id] = true;
                }
                let init = self.cx.calls[self.calls[&delay]].init_expr.expect("explicit init");
                initialized.push((delay, init, remaining.is_some()));
            }
        }
        self.event_reads.feedback.sort_unstable_by_key(|&(_, _, x)| self.cx.pending[x].span.start);
        let mut missing = Vec::new();
        for &(caret, root, x) in &self.event_reads.feedback {
            if let Some(id) = cut[root]
                && cut[x] == Some(id)
                && !covered[id]
                && let Some(delay) = self.event_reads.delay_of.get(&caret)
                && event(delay)
            {
                missing.push(x);
                covered[id] = true;
            }
        }
        EventLoops { missing, initialized }
    }

    pub(super) fn check_event_loops(&mut self, deps: Vec<Vec<usize>>) {
        let loops = self.event_loops(deps);
        for x in loops.missing {
            let p = &self.cx.pending[x];
            let msg = "an event loop needs an initial value on a `let` in the loop (§11.11)";
            let d = Diagnostic::new(Stage::Flow, Code::E0816, p.span, msg).with_found(self.src(p.span));
            let rule = if p.name.is_some() {
                "write `default` on this binding or another `let` in the loop"
            } else {
                "bind the tuple to a single name with `default` before splitting it"
            };
            self.report(d.with_rule(rule));
        }
        let first_init = loops.initialized.into_iter().min_by_key(|&(_, init, _)| self.ast.expr(init).span.start);
        if let Some((e, init, missing)) = first_init {
            let call = &self.cx.calls[self.calls[&e]];
            let (first, _, _) = call.delay_parts();
            let span = self.ast.expr(init).span;
            let mut d = foreign::report(RowId::EventLoopInit, self.text, span, vec![]);
            if missing {
                d.fixes.extend(self.move_init(call, first, init, &mut d.notes[0].message));
            } else {
                d.notes[0].message = "remove the `init` argument. The loop starts at its `default`".into();
            }
            self.report(d);
        }
    }

    // SPEC-GAP(S-1630): only move the init to a single binding that can see its names.
    fn move_init(&self, call: &NodeCall, first: ExprId, init: ExprId, rule: &mut String) -> Option<Fix> {
        let ExprKind::Feedback(_) = self.ast.expr(first).kind else { return None };
        let &Target::Local(l) = self.body.targets.get(&first)? else { return None };
        let p = &self.cx.pending[self.cx.let_of_local[&l]];
        if p.name.is_none() {
            *rule = "write `default` on a `let` for the whole tuple before splitting it".into();
        }
        let name = p.name.as_ref()?;
        let span = self.ast.expr(init).span;
        // SPEC-GAP(S-1647): a later default may leave earlier reads without a type head.
        let later_unannotated = p.annotation.is_none() && span.start < p.span.start;
        if later_unannotated {
            *rule = format!("annotate `let {name}` or move the `init` argument to its `default`");
        }
        let scope = self.names.bindings[l.0 as usize].scope;
        let scopes = || std::iter::successors(Some(scope), |s| self.names.scopes[s.0 as usize].parent);
        let mut todo = vec![init];
        while let Some(x) = todo.pop() {
            if let Some(&Target::Local(id)) = self.body.targets.get(&x) {
                let b = &self.names.bindings[id.0 as usize];
                if !span.contains(b.span.start) && !scopes().any(|s| s == b.scope) {
                    *rule = format!("write `default` using names visible at `let {name}`");
                    return None;
                }
            }
            if matches!(&self.ast.expr(x).kind, ExprKind::Block(b) if !b.stmts.is_empty()) {
                return None;
            }
            todo.extend(self.ast.work_exprs(x));
        }
        if later_unannotated {
            return None;
        }
        let StmtKind::Let { ty, .. } = self.ast.stmt(p.stmt).kind else { unreachable!() };
        let at = ty.map_or(self.ast.pat(p.pat).span, |t| self.ast.ty(t).span).end;
        let previous = self.ast.expr(call.args[call.args.len() - 2]).span.end;
        let gap = Span::new(span.file, previous, span.start);
        let tokens = onsa_syntax::lex(span.file, gap.text_in(self.text)).tokens;
        let comma = tokens.iter().find(|t| t.kind == onsa_syntax::TokenKind::Comma)?;
        let delete = Edit::delete(Span::new(span.file, previous + comma.span.start, span.end));
        let insert = Edit::insert(span.file, at, format!(" default {}", self.src(span)));
        Some(Fix::new(format!("move the initial value to `let {name}`"), vec![delete, insert]))
    }
}
