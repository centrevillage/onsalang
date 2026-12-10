//! The normalization of the order (W8-03 C3): [`normalize`] is its entry,
//! and its output is verified in the normal form (`Form::Normal`).
//!
//! One walk of each function, recursive on its structure. Each child is
//! walked, and two summaries of it decide whether an earlier child of its
//! node is to be taken before it (`node.rs`, one rule): what it put out,
//! the statements since a mark, and what is left of it in the tree. They
//! read the predicates and the tables of the verifier (`walk::stand`,
//! `effects`, `paths`, `writes::Seen` and `Known`, D-15). An earlier child
//! is taken by its role alone (`take.rs`). What a tree may not hold goes
//! out (R1, `tree.rs`): a block is flattened, and a form of statements or a
//! node that writes at a position of a tree goes to a `let __t` before.
//!
//! A place is walked step by step (`place.rs`), and an assignment as the
//! node of its value and its place. The right operand of a `Logic` is
//! walked at the root of an arm, made an `IfExpr` where it needs one (R4),
//! and the condition of a `while` in a head, made a `while true` where it
//! puts statements out, with flags of the jumps in it (`cond.rs`). A Core
//! it cannot hold is an internal error ([`Halt`], memo 3.4).

mod cond;
pub(crate) mod index;
mod node;
mod place;
mod take;
mod tree;

use crate::alias::Table;
use crate::effects::{self, Own};
use crate::ir::{Block, ExprKind, FnDef, Lit, Local, LocalId, LocalKind, Module, Place, Stmt, StmtKind};
use crate::paths::{self, Path};
use crate::walk::{Of, Role, stmt_children, stmt_children_mut, stmt_written};
use crate::writes::{Known, Seen};
pub(crate) use node::{Head, Mark, Rest};
use onsa_diag::Span;
pub(crate) use take::{Left, Pending, Slot};

/// The term of the rule that takes an earlier child (memo 2.1 and 2.4).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Term {
    /// (w): it writes, at a root, and the child put statements out.
    Writes,
    /// (a): its effects or an element made apart are left, and what the
    /// child put out acts, or a later child taken has effects (the closure).
    Acts,
    /// (a'): its effects are left, and the child is an element made apart (D2).
    Apart,
    /// (b): it reads a place the child's statements write, seen out of them.
    Reads,
    /// (b'): it wrote a place, seen out of it, that the child reads still.
    Read,
    /// (c): its effects are left, and so are the child's, both counted;
    /// of E1, the child is the node itself, of effects.
    Count,
}

/// The walk of a function.
pub(crate) struct Walk<'a> {
    m: &'a Module,
    f: &'a FnDef,
    /// The aliases and the views of `f`, as the verifier's.
    alias: Table,
    /// Of the locals of `f`, those of a known place.
    known: Known,
    /// Of the locals of `f`, those nothing in it writes (`bounds::fixed`):
    /// an end of a `for` of one is kept (V-24). Of none given, no local.
    fixed: Vec<bool>,
    /// The locals made, after those of `f`.
    locals: Vec<Local>,
    /// Of the statements put out: the places written and the locals declared.
    pub(crate) seen: Seen,
    /// The roots of the places a `Move` took, of the nodes walked: written
    /// to (b) of `Walk::before` alone (W8-04 U3), not to `seen`, which what
    /// acts and (w) read; `None` of one not known.
    gone: Vec<Option<Path>>,
    /// Of the statements put out: the nodes of effects left in their trees
    /// (an element made apart too), the statements that loop or leave.
    events: u32,
    /// The places read by what is left of the trees walked, a range of
    /// each ([`Rest::reads`]); `None` of one not known (`writes::Known`).
    /// False of a read let go in the range of a child taken (`take.rs`).
    pub(crate) reads: Vec<(Option<Path>, bool)>,
    /// The locals of `f` seen where the walk is, and those that became so,
    /// undone when a block ends (V-04): of a local seen, a `Let` writes it.
    visible: Vec<bool>,
    undo: Vec<LocalId>,
    /// The statements put out in the block walked.
    pub(crate) out: Vec<Stmt>,
    /// A statement left (`return`, `break`, `continue`): what follows is
    /// not reached up to the end of the block that opens.
    dead: bool,
    /// By the body of a loop around the node walked, the body of the
    /// function first: the heads of `while`s open in it (`cond.rs`).
    heads: Vec<u32>,
    /// The values a panic shows around the node walked (`Eval::Observed`):
    /// under one, no child is taken out nor taken before another (N6 and
    /// R1 too). It is of a form V-23 lets be evaluated again, evaluated
    /// once already as an operand of the condition, and no backend but the
    /// interpreter evaluates it; a name made there would be read by none.
    observed: u32,
}

/// Why the normalization gives no body of a function: a Core it cannot
/// hold, at a span (memo 3.4): a place of no type to name, an `inout` of no
/// place nor view to take, a block not flattened at a child, a condition
/// of no node that has one. `lower::finish` makes it `LowerFailure::Order`.
#[doc(hidden)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Halt {
    pub at: Span,
    pub what: &'static str,
}

impl std::fmt::Display for Halt {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "the normal form of the order: {}", self.what)
    }
}

type R<T> = Result<T, Halt>;

/// [`Halt`] at `at`, of `what`.
fn internal<T>(at: Span, what: &'static str) -> R<T> {
    Err(Halt { at, what })
}

/// `body` of `f` of `m`, taken out of it (no copy, W8-03 C4c2), in the
/// normal form of the order, of `alias`, the table of the aliases of `f`
/// ([`crate::alias::table`], made before the body is taken: the head of a
/// node reads one before a block of its children is flattened, `{ alias
/// __planar = h[i]; [span(__planar[0]), …] }`), and of `fixed`, its locals
/// nothing writes (`bounds::fixed`): the locals it adds, or why there are
/// none. What a local of a view views is of the statements it puts out, as
/// the verifier's (`Walk::record`).
#[doc(hidden)]
pub fn normalize(m: &Module, f: &FnDef, (alias, fixed): (Table, Vec<bool>), body: &mut Block) -> R<Vec<Local>> {
    let mut w = Walk::new(m, f, alias);
    w.fixed = fixed;
    w.block(body, Role::Dest, true)?;
    Ok(w.locals)
}

impl<'a> Walk<'a> {
    /// The walk of `f` of `m`, of `alias`, its table and its views, at its
    /// start: its parameters seen.
    pub(crate) fn new(m: &'a Module, f: &'a FnDef, alias: Table) -> Walk<'a> {
        let n = f.locals.len();
        let mut visible = vec![false; n];
        f.params.iter().for_each(|p| visible[p.local.0 as usize] = true);
        let (seen, reads, undo, out) = (Seen::new(n), Vec::new(), Vec::new(), Vec::new());
        let known = Known::of(Some(f), m);
        Walk {
            m,
            f,
            alias,
            known,
            fixed: Vec::new(),
            locals: Vec::new(),
            seen,
            gone: Vec::new(),
            events: 0,
            reads,
            visible,
            undo,
            out,
            dead: false,
            heads: vec![0],
            observed: 0,
        }
    }

    /// Block `b`, which opens, its value of `role` stored where it goes when `dest`.
    fn block(&mut self, b: &mut Block, role: Role, dest: bool) -> R<()> {
        let (outer, undo) = (std::mem::take(&mut self.out), self.undo.len());
        self.stmts(std::mem::take(&mut b.stmts))?;
        if let Some(v) = b.value.as_deref_mut().filter(|_| !self.dead) {
            let m = self.mark();
            let rest = self.expr(v, (role, false), dest, false, false)?.0;
            self.done(&rest, m);
        }
        b.stmts = std::mem::replace(&mut self.out, outer);
        if self.close(undo) {
            b.value = None;
        }
        Ok(())
    }

    /// The end of a block that opens or of the arm of a `Logic` (R4), its
    /// locals declared from `undo` on: whether it left, which is so no more.
    fn close(&mut self, undo: usize) -> bool {
        // Past its block a local is no more seen, so a later `Let` of it is a
        // first; where it was declared is kept in `seen` (B-L3).
        self.undo.drain(undo..).for_each(|l| self.visible[l.0 as usize] = false);
        std::mem::take(&mut self.dead)
    }

    /// The statements `list`, those after one that leaves dropped.
    fn stmts(&mut self, list: Vec<Stmt>) -> R<()> {
        for s in list {
            if self.dead {
                break;
            }
            self.stmt(s)?;
        }
        Ok(())
    }

    /// Statement `s`, after the statements it puts out. Of an assignment,
    /// the node of its value and its place (memo 2.4), (DST); of it and of a
    /// `Drop`, what it writes ([`stmt_written`], V-21's and V-29's reading),
    /// of its place before its prefixes are named. A block of `()`
    /// evaluated for its effects leaves nothing. A jump leaves past the
    /// heads it is in ([`Walk::jump`]), a `while` whose head put statements
    /// out is a `while true` (`cond::looped`).
    fn stmt(&mut self, mut s: Stmt) -> R<()> {
        if let StmtKind::Break(n) | StmtKind::Continue(n) = &mut s.kind {
            *n = self.jump(*n);
            let m = self.mark();
            self.put(s, &Rest::default(), m);
            return Ok(());
        }
        let (m, block) = (self.mark(), matches!(&s.kind, StmtKind::Expr(e) if matches!(e.kind, ExprKind::Block(_))));
        let (write, to) = match &s.kind {
            StmtKind::Alias(l, _) => {
                (self.f.locals.get(l.0 as usize).is_some_and(|l| l.kind == LocalKind::Alias { write: true }), None)
            }
            // A `Drop` ends its place's value: a read before it is named (W8-04 U8, N1).
            _ => (true, stmt_written(&s).map(|p| Path::of_place(&self.alias, p))),
        };
        let assign = matches!(&s.kind, StmtKind::Assign(p, _) if p.indexed());
        let (mut stands, head) = (Vec::new(), Head { write, assign, ..Head::at(s.span) });
        stmt_children(&s, &mut |c| stands.push(node::standing(Of::Stmt(&s), &c, false, &self.m.tys)));
        let (mut kids, mut pending) = (Vec::new(), Pending::default());
        stmt_children_mut(&mut s, &mut |c| kids.push(c));
        let node::Kids { rest, opened } = self.kids(kids, &stands, head, &mut pending)?;
        // (DST): a value made where it is assigned reads its place while it is made (V-13).
        let mut whole = false;
        if let (StmtKind::Assign(_, e), Some(to), false) = (&s.kind, &to, self.dead) {
            let views = |t| self.m.facts(t).views;
            paths::built_reads(&self.alias, e, &self.m.tys, &views, &mut |r| {
                whole |= to.iter().any(|to| paths::meets(r.as_ref(), Some(to)))
            });
        }
        match (opened, &mut s.kind) {
            (Some(cond::Opened::Head(arm)), StmtKind::While(c, b)) => cond::looped(c, b, arm),
            (None, _) => {}
            // Never reached (`cond::Opened`): of a statement, only a `while` has a condition.
            _ => return internal(s.span, "a condition opened at a statement of none"),
        };
        let unit = block && matches!(&s.kind, StmtKind::Expr(e) if matches!(e.kind, ExprKind::Lit(Lit::Unit)));
        if self.dead || unit {
            self.reads.truncate(m.reads);
            return Ok(());
        }
        if let StmtKind::Assign(_, e) = &mut s.kind
            && whole
        {
            let t = self.hold(e, Role::Dest);
            self.put(t, &Rest::default(), m);
        }
        // The ends of a `for`, evaluated once before it (§3.5): each not an
        // end it may keep (V-24) to a `let __t`, `lo` first.
        if let StmtKind::ForRange { lo, hi, .. } = &mut s.kind {
            for e in [lo, hi] {
                if !effects::end(e, |l| self.kept(l)) {
                    let t = self.hold(e, Role::Read);
                    self.put(t, &Rest::default(), m);
                }
            }
        }
        self.put(s, &rest, m);
        for to in to.into_iter().flatten() {
            let to = self.known(to);
            self.seen.write(to);
        }
        Ok(())
    }

    /// Statement `s` put out, `rest` left of its tree since `m`: [`Walk::record`]
    /// and its reads let go.
    fn put(&mut self, s: Stmt, rest: &Rest, m: Mark) {
        self.record(&s, rest);
        self.reads.truncate(m.reads);
        self.out.push(s);
    }

    /// Statement `s`, of a tree that leaves `rest`, put out: what it does is
    /// counted, what it writes and declares kept, what it names and views
    /// defined (`Table::record`, of what the verifier reads too). Every
    /// statement put out goes through here (B-M1): at the end
    /// ([`Walk::put`]) or before a child (`Walk::settle`).
    fn record(&mut self, s: &Stmt, rest: &Rest) {
        let m = self.m;
        self.alias.record(s, &m.tys, &|t| m.facts(t).views);
        self.events += u32::from(effects::stmt(s) == Own::Effect) + u32::from(rest.eff || rest.own);
        let first = |l: &LocalId, v: &[bool]| v.get(l.0 as usize) == Some(&false);
        match &s.kind {
            StmtKind::Let(l, _) | StmtKind::Alias(l, _) if first(l, &self.visible) => {
                self.seen.declare(*l);
                self.visible[l.0 as usize] = true;
                self.undo.push(*l);
            }
            // Of a local seen, a `Let` writes it (a second definition, V-04);
            // a local made is declared by its one `Let`, and never written.
            StmtKind::Let(l, _) if (l.0 as usize) < self.visible.len() => self.write(&Place::Local(*l)),
            // An assignment writes its place as it was ([`Walk::stmt`]).
            _ => {}
        }
        self.dead |= s.kind.way().is_some();
    }

    /// The tree of the value of a block is done, `rest` left of it since
    /// `m`: its effects are of what is put out (its writes are seen
    /// already, `Walk::node`).
    fn done(&mut self, rest: &Rest, m: Mark) {
        self.events += u32::from(rest.eff || rest.own);
        self.reads.truncate(m.reads);
    }

    /// Place `p` written, seen.
    fn write(&mut self, p: &Place) {
        for p in Path::of_place(&self.alias, p) {
            let p = self.known(p);
            self.seen.write(p);
        }
    }

    /// `p`, or `None` when it is of no known place in `f` (`writes::Known`).
    fn known(&self, p: Path) -> Option<Path> {
        self.known.path(p)
    }

    /// Local `l`, new.
    fn local(&mut self, l: Local) -> LocalId {
        self.locals.push(l);
        LocalId((self.f.locals.len() + self.locals.len() - 1) as u32)
    }

    /// Whether local `l` may be an end of a `for` (V-24): of a value of its
    /// own, and nothing in `f` writes it, or the walk made it (a `let
    /// __t`, never written).
    fn kept(&self, l: LocalId) -> bool {
        let (i, n) = (l.0 as usize, self.f.locals.len());
        let local = if i < n { self.f.locals.get(i) } else { self.locals.get(i - n) };
        local.is_some_and(|x| x.kind.holds_value()) && (self.made(l) || self.fixed.get(i) == Some(&true))
    }

    /// Whether `l` is a local the walk made.
    fn made(&self, l: LocalId) -> bool {
        l.0 as usize >= self.f.locals.len()
    }
}
