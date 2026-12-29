//! The children of the nodes of Core, listed in one place with their roles
//! (W8-02, D-15), and the traversals on that list: every expression, depth
//! first, in evaluation order (used by reachability, the move bookkeeping,
//! the storage of the locals and tools).
//!
//! A list gives one level: the direct parts of a statement, an expression or
//! a place, in evaluation order (§3.5: an assignment evaluates its place, then
//! its value, then writes). A reader handles [`Child::Block`] in one place, where a
//! scope opens and closes ([`Scope`]); the matches on `StmtKind`, `ExprKind`
//! and `Place` have no `_` arm, so a new form is a compile error in the list.
//!
//! Each list has a shared version ([`Child`], [`Part`]) and a `&mut` one
//! ([`ChildMut`], [`PartMut`]) for the passes that rewrite Core in place;
//! one text makes both (`lists!`), so they cannot differ.

use crate::ir::{Block, Callee, Expr, ExprKind, LocalId, Mode, Place, Stmt, StmtKind, Types};
use crate::prim::Prim;

/// A direct part of a node, with how it is evaluated.
#[derive(Debug, Clone, Copy)]
pub enum Child<'a> {
    Expr(&'a Expr, Eval, Role),
    /// A block: its statements, then its value ([`block_children`]).
    Block(&'a Block, Scope, Eval),
    Place(&'a Place, PlaceRole),
}

impl Child<'_> {
    /// How often it is evaluated: a place, always.
    pub fn eval(&self) -> Eval {
        match *self {
            Child::Expr(_, eval, _) | Child::Block(_, _, eval) => eval,
            Child::Place(..) => Eval::Always,
        }
    }
}

/// A [`Child`] that its reader may change.
#[derive(Debug)]
pub enum ChildMut<'a> {
    Expr(&'a mut Expr, Eval, Role),
    Block(&'a mut Block, Scope, Eval),
    Place(&'a mut Place, PlaceRole),
}

impl ChildMut<'_> {
    /// The same child, shared.
    pub fn shared(&self) -> Child<'_> {
        match self {
            ChildMut::Expr(x, eval, role) => Child::Expr(x, *eval, *role),
            ChildMut::Block(b, scope, eval) => Child::Block(b, *scope, *eval),
            ChildMut::Place(p, role) => Child::Place(p, *role),
        }
    }
}

/// How often a child is evaluated when its parent is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Eval {
    Always,
    /// Once or not at all: the right operand of `&&`/`||`, an arm.
    Conditional,
    /// Zero or more times: the condition and the body of a `while`, the body
    /// of a `for`.
    Loop,
    /// Not by the backends: the values a panic shows (`Panic.shown`).
    Observed,
}

/// Whether a block is a scope: its locals live to its end.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Scope {
    /// A block a backend opens: an arm of an `IfExpr`, a `Switch` or an
    /// `Exits`, the block of an `If`, a `While` or a `ForRange`.
    Opens,
    /// A block expression: it ends neither the life nor the name of the
    /// locals it declares (a Core promise: `span_of` places
    /// `{ let __arr = …; span(__arr) }` at an argument).
    Inline,
}

/// What is done with the value of an expression.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Role {
    Read,
    /// The base of a projection (`Field`, `Index`, `Tag`, `Payload`,
    /// `SpanOf`): of a place, its root is read where the parent is, once
    /// the parent's other children are evaluated (W8-03 N1). The first
    /// argument of a slice is the base of its link too (`paths::is_base`),
    /// but of the role of its mode.
    Base,
    /// Taken by a `move` argument.
    Consume,
    /// Stored where it goes: the value of a `let`, an assignment, a
    /// `return`, an element of a literal.
    Dest,
    /// An `inout` argument: the places it writes are [`written_places`].
    Inout,
}

/// What is done with a place.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PlaceRole {
    /// Evaluated here, written after both children of the assignment.
    Write,
    /// Named by an `Alias` statement: its indices are read there, and it is
    /// used later through the alias.
    Alias,
    /// Address taken by a `RefOf`.
    RefOf,
    /// Its value taken by a `Move`, which leaves it gone.
    Move,
    /// Its value copied by a `Dup`.
    Dup,
    /// Its value ended by a `Drop`.
    Drop,
}

/// A part of a block ([`block_children`]).
#[derive(Debug, Clone, Copy)]
pub enum Part<'a> {
    Stmt(&'a Stmt),
    /// The value, evaluated always once the statements are, with its role.
    Value(&'a Expr, Role),
}

/// A [`Part`] that its reader may change.
#[derive(Debug)]
pub enum PartMut<'a> {
    Stmt(&'a mut Stmt),
    Value(&'a mut Expr, Role),
}

/// The four lists, written once: given the child and the part types, the
/// method that iterates a vector, the names of the four functions and,
/// for the `&mut` version, `mut` (D-15: the two versions give the same
/// children, in the same order, with the same `Eval`, `Scope` and `Role`).
macro_rules! lists {
    ($child:ident, $part:ident, $iter:ident, $stmt:ident, $place:ident, $expr:ident, $block:ident $(, $m:tt)?) => {
        /// The direct parts of `s`, in evaluation order.
        pub fn $stmt<'a>(s: &'a $($m)? Stmt, f: &mut dyn FnMut($child<'a>)) {
            use Eval::{Always, Conditional, Loop};
            let read = |e| $child::Expr(e, Always, Role::Read);
            match &$($m)? s.kind {
                StmtKind::Let(_, e) | StmtKind::Return(Some(e)) | StmtKind::Leave(Some(e)) => {
                    f($child::Expr(e, Always, Role::Dest))
                }
                StmtKind::Assign(p, e) => {
                    f($child::Place(p, PlaceRole::Write));
                    f($child::Expr(e, Always, Role::Dest));
                }
                StmtKind::Alias(_, p) => f($child::Place(p, PlaceRole::Alias)),
                StmtKind::Drop { place, .. } => f($child::Place(place, PlaceRole::Drop)),
                StmtKind::Expr(e) => f(read(e)),
                StmtKind::If(c, a, b) => {
                    f(read(c));
                    f($child::Block(a, Scope::Opens, Conditional));
                    f($child::Block(b, Scope::Opens, Conditional));
                }
                StmtKind::While(c, b) => {
                    f($child::Expr(c, Loop, Role::Read));
                    f($child::Block(b, Scope::Opens, Loop));
                }
                StmtKind::ForRange { lo, hi, body: b, .. } => {
                    f(read(lo));
                    f(read(hi));
                    f($child::Block(b, Scope::Opens, Loop));
                }
                StmtKind::Break(_) | StmtKind::Continue(_) | StmtKind::Return(None) | StmtKind::Leave(None) => {}
            }
        }

        /// The direct parts of place `p` used as `role`: its base is used the
        /// same way, and an index is read.
        pub fn $place<'a>(p: &'a $($m)? Place, role: PlaceRole, f: &mut dyn FnMut($child<'a>)) {
            match p {
                Place::Local(_) => {}
                Place::Field(b, _) | Place::Payload(b, ..) => f($child::Place(b, role)),
                Place::Index(b, i, ..) => {
                    f($child::Place(b, role));
                    f($child::Expr(i, Eval::Always, Role::Read));
                }
                // The choice read, then each alt as the whole (one is used, V-35).
                Place::Pick { choice, alts } => {
                    f($child::Expr(choice, Eval::Always, Role::Read));
                    for a in alts {
                        f($child::Place(a, role));
                    }
                }
            }
        }

        /// The direct parts of `e`, in evaluation order. Of an expression,
        /// only a `Move` and a `Dup` have a [`Child::Place`].
        pub fn $expr<'a>(e: &'a $($m)? Expr, f: &mut dyn FnMut($child<'a>)) {
            use Eval::{Always, Conditional};
            let mut each = |xs: &mut dyn Iterator<Item = &'a $($m)? Expr>, role| {
                xs.for_each(|x| f($child::Expr(x, Always, role)))
            };
            let pair = |a: &'a $($m)? Expr, b: &'a $($m)? Expr| [a, b].into_iter();
            match &$($m)? e.kind {
                ExprKind::Lit(_) | ExprKind::Local(_) | ExprKind::Const(_) | ExprKind::ConstOnPath(_)
                | ExprKind::Unset | ExprKind::FnRef(_) => {}
                ExprKind::Unary(_, x) | ExprKind::Cast(x) | ExprKind::AsClosure(x) => f($child::Expr(x, Always, Role::Read)),
                ExprKind::SpanOf(x)
                | ExprKind::EventRead(x, _) | ExprKind::Tag(x)
                | ExprKind::Field { base: x, .. }
                | ExprKind::Payload { base: x, .. } => f($child::Expr(x, Always, Role::Base)),
                ExprKind::Binary { lhs, rhs, .. } | ExprKind::Cmp { lhs, rhs, .. } => {
                    each(&mut pair(lhs, rhs), Role::Read)
                }
                ExprKind::Index { base, index, .. } => {
                    f($child::Expr(base, Always, Role::Base));
                    f($child::Expr(index, Always, Role::Read));
                }
                ExprKind::Logic { lhs, rhs, .. } => {
                    f($child::Expr(lhs, Always, Role::Read));
                    f($child::Expr(rhs, Conditional, Role::Read));
                }
                // The callee first, then the arguments (§3.5).
                ExprKind::Call { callee, args } => {
                    if let Callee::Value(x) = callee {
                        f($child::Expr(x, Always, Role::Read));
                    }
                    args.$iter().for_each(|a| f($child::Expr(&$($m)? a.expr, Always, arg_role(a.mode))))
                }
                ExprKind::Prim { args, .. } => {
                    args.$iter().for_each(|a| f($child::Expr(&$($m)? a.expr, Always, arg_role(a.mode))))
                }
                // Each as a borrowed argument (`FnDef::env`).
                ExprKind::Closure { caps, .. } => each(&mut caps.$iter(), Role::Read),
                ExprKind::Struct { fields, .. } => each(&mut fields.$iter().map(|(_, x)| x), Role::Dest),
                ExprKind::Event { fields, .. } => each(&mut fields.$iter(), Role::Read),
                ExprKind::Variant { fields: xs, .. } | ExprKind::Array(xs) | ExprKind::Tuple(xs) => {
                    each(&mut xs.$iter(), Role::Dest)
                }
                ExprKind::Repeat { elem, .. } => f($child::Expr(elem, Always, Role::Dest)),
                ExprKind::IfExpr { cond, then, else_ } => {
                    f($child::Expr(cond, Always, Role::Read));
                    f($child::Block(then, Scope::Opens, Conditional));
                    f($child::Block(else_, Scope::Opens, Conditional));
                }
                ExprKind::Switch { scrutinee, arms, default } => {
                    f($child::Expr(scrutinee, Always, Role::Read));
                    let blocks = arms.$iter().map(|(_, b)| b).chain(default);
                    blocks.for_each(|b| f($child::Block(b, Scope::Opens, Conditional)));
                }
                ExprKind::Block(b) => f($child::Block(b, Scope::Inline, Always)),
                ExprKind::Exits { arms } => arms.$iter().for_each(|b| f($child::Block(b, Scope::Opens, Conditional))),
                ExprKind::Build { body, .. } => f($child::Block(body, Scope::Opens, Eval::Loop)),
                ExprKind::Move(p) => f($child::Place(p, PlaceRole::Move)),
                ExprKind::RefOf(p) => f($child::Place(p, PlaceRole::RefOf)),
                ExprKind::Dup(p) => f($child::Place(p, PlaceRole::Dup)),
                ExprKind::Panic { shown, .. } => {
                    shown.$iter().for_each(|x| f($child::Expr(x, Eval::Observed, Role::Read)))
                }
            }
        }

        /// The parts of block `b`, in order: each statement, then the value.
        /// The value goes where the value of the block goes, so it has `role`,
        /// the role of the expression the block is a part of (of a function's
        /// body, `Dest`); a reader that reads no role gives `Read`.
        pub fn $block<'a>(b: &'a $($m)? Block, role: Role, f: &mut dyn FnMut($part<'a>)) {
            b.stmts.$iter().for_each(|s| f($part::Stmt(s)));
            if let Some(v) = &$($m)? b.value {
                f($part::Value(v, role));
            }
        }
    };
}

/// The role of an argument given by `mode`.
fn arg_role(mode: Mode) -> Role {
    match mode {
        Mode::Borrow => Role::Read,
        Mode::Inout => Role::Inout,
        Mode::Move => Role::Consume,
    }
}

lists!(Child, Part, iter, stmt_children, place_children, expr_children, block_children);
lists!(ChildMut, PartMut, iter_mut, stmt_children_mut, place_children_mut, expr_children_mut, block_children_mut, mut);

/// The shared and the `&mut` versions of [`leaving`] and [`left`], from one text (D-15).
macro_rules! leaves {
    ($leaving:ident, $end:ident, $left:ident, $iter:ident, $last:ident, $as:ident $(, $m:tt)?) => {
        /// The blocks of `arms`, the arms of an `Exits`, that end in a `Leave` of
        /// it, to `f`, in order: an arm, or a block of an `If` that ends one, each
        /// of no value (V-07), so none of an `Exits` in them. The one reading of
        /// the `Leave`s of an `Exits` (D-15): its value is the value of one of them
        /// ([`left`]). O(the `If`s at the ends of its arms).
        pub fn $leaving<'a>(arms: &'a $($m)? [Block], f: &mut dyn FnMut(&'a $($m)? Block)) {
            arms.$iter().for_each(|b| $end(b, f));
        }

        fn $end<'a>(b: &'a $($m)? Block, f: &mut dyn FnMut(&'a $($m)? Block)) {
            if b.value.is_some() {
                return;
            }
            match b.stmts.last().map(|s| &s.kind) {
                Some(StmtKind::Leave(_)) => f(b),
                Some(StmtKind::If(..)) => {
                    if let Some(StmtKind::If(_, x, y)) = b.stmts.$last().map(|s| &$($m)? s.kind) {
                        $end(x, f);
                        $end(y, f);
                    }
                }
                _ => {}
            }
        }

        /// The value of the `Leave` block `b` ends in ([`leaving`]), if it has one.
        pub fn $left(b: &$($m)? Block) -> Option<&$($m)? Expr> {
            match b.stmts.$last().map(|s| &$($m)? s.kind) {
                Some(StmtKind::Leave(v)) => v.$as(),
                _ => None,
            }
        }
    };
}

leaves!(leaving, leaving_end, left, iter, last, as_ref);
leaves!(leaving_mut, leaving_end_mut, left_mut, iter_mut, last_mut, as_mut, mut);

/// The node a child is a part of, for [`stand`]: of the value of a block, `Block`.
#[derive(Debug, Clone, Copy)]
pub enum Of<'a> {
    Stmt(&'a Stmt),
    Expr(&'a Expr),
    Place,
    Block,
}

/// The address of the node of a loop, a statement or a `Build` (its low
/// bit set: a node is aligned), by which a walk finds the set a scan made
/// of it before (V-11's `in_loops`). Of another node, 0.
pub fn loop_at(of: Of<'_>) -> usize {
    match of {
        Of::Stmt(s) => std::ptr::from_ref(s) as usize,
        Of::Expr(e) => std::ptr::from_ref(e) as usize | 1,
        Of::Place | Of::Block => 0,
    }
}

/// By loop ([`loop_at`], in order; a `Build` is one), what is written in
/// it, the one scan of V-11 and of the facts of the intervals (D-15): once
/// by function, `wrote` adds to a set what a child of a node writes (past
/// its children, `None`), to the set of the loop when the loop runs the
/// child again (`Eval::Loop`), else to the node's; `join` adds the set of
/// a loop to the one around it. O(N) calls of `wrote` and L of `join` of N
/// nodes and L loops.
pub fn loops<S>(body: &Block, new: &dyn Fn() -> S, wrote: Wrote<'_, S>, join: &dyn Fn(&mut S, &S)) -> Vec<(usize, S)> {
    let mut scan = Scan { new, wrote, join, loops: Vec::new() };
    scan.block(body, &mut new());
    scan.loops.sort_unstable_by_key(|l| l.0);
    scan.loops
}

/// Of [`loops`], what a child of a node writes (past its children, `None`), added to a set.
pub type Wrote<'f, S> = &'f dyn Fn(Of<'_>, Option<&Child<'_>>, &mut S);

/// A list of the children of a node, given each.
type List<'a, 'b> = dyn Fn(&mut dyn FnMut(Child<'a>)) + 'b;

struct Scan<'f, S> {
    new: &'f dyn Fn() -> S,
    wrote: Wrote<'f, S>,
    join: &'f dyn Fn(&mut S, &S),
    loops: Vec<(usize, S)>,
}

impl<S> Scan<'_, S> {
    fn block(&mut self, b: &Block, set: &mut S) {
        block_children(b, Role::Read, &mut |p| match p {
            Part::Stmt(s) => self.children(Of::Stmt(s), set, &|f| stmt_children(s, f)),
            Part::Value(v, _) => self.children(Of::Expr(v), set, &|f| expr_children(v, f)),
        });
    }

    /// The children of `of` `list` gives: of a loop, those it runs again
    /// (`Eval::Loop`) of a set of their own.
    fn children<'a>(&mut self, of: Of<'a>, set: &mut S, list: &List<'a, '_>) {
        let mut inner: Option<S> = None;
        list(&mut |c| {
            let set = match c.eval() {
                Eval::Loop => inner.get_or_insert_with(self.new),
                _ => &mut *set,
            };
            (self.wrote)(of, Some(&c), set);
            match c {
                Child::Expr(x, ..) => self.children(Of::Expr(x), set, &|f| expr_children(x, f)),
                Child::Block(b, ..) => self.block(b, set),
                Child::Place(p, role) => self.children(Of::Place, set, &|f| place_children(p, role, f)),
            }
        });
        (self.wrote)(of, None, set);
        if let Some(inner) = inner {
            (self.join)(set, &inner);
            self.loops.push((loop_at(of), inner));
        }
    }
}

/// Where a child stands in the normal form of the order (W8-03, R1 and R2),
/// the one choice of the normalization and of V-09 and V-10 (D-15). A
/// statement, the value of a block and a child that stands `Own` each begin
/// a tree, whose nodes of effects are counted together; the values a panic
/// shows ([`Eval::Observed`]) are not counted, as no backend but the
/// interpreter evaluates them.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Stand {
    /// At a statement: a form of statements or a node that writes may be here (R1).
    #[default]
    Root,
    /// In the tree of its parent.
    Tree,
    /// In a tree of its own, not at a statement.
    Own,
}

/// How child `c` of `of` stands, and whether its value is stored where the
/// value of `of` goes, given `dest`, whether that of `of` is (of a block,
/// its value). A block is `Own`: each of its statements and its value
/// begin a tree, and its value goes where its parent's goes (of an arm, a
/// block expression), or nowhere (of a statement). The place and the value
/// of an assignment are one tree (§3.5), so are the two ends of a
/// `for` (the lowering takes `lo` before `hi`), and a condition is in the
/// tree of its statement. Of the elements of a literal at a destination,
/// a call of an aggregate and a `Build` are `Own` ([`made_apart`], D2),
/// the others in the tree of the literal.
/// Of a block and of a place, how it stands is read by no one: the parts
/// of a block begin their trees, and a place is in the tree of its
/// statement. Read on a shared borrow of the parent: the normalization of
/// C3 reads it at the stage of the summaries, before it rewrites.
pub fn stand(of: Of<'_>, c: &Child<'_>, dest: bool, tys: &Types) -> (Stand, bool) {
    let (x, role) = match *c {
        Child::Block(..) => return (Stand::Own, matches!(of, Of::Expr(_)) && dest),
        Child::Place(..) => return (Stand::Tree, false),
        Child::Expr(x, _, role) => (x, role),
    };
    match of {
        Of::Block => (Stand::Root, dest),
        Of::Place => (Stand::Tree, false),
        Of::Stmt(s) => match s.kind {
            StmtKind::Let(..) | StmtKind::Assign(..) | StmtKind::Expr(_) | StmtKind::Return(_) | StmtKind::Leave(_) => {
                (Stand::Root, role == Role::Dest)
            }
            StmtKind::If(..) | StmtKind::While(..) | StmtKind::ForRange { .. } => (Stand::Tree, false),
            StmtKind::Alias(..) | StmtKind::Break(_) | StmtKind::Continue(_) => (Stand::Tree, false),
            StmtKind::Drop { .. } => (Stand::Tree, false),
        },
        Of::Expr(e) => match shape(e) {
            Shape::Form => (Stand::Own, false),
            Shape::Literal => (if dest && made_apart(x, tys) { Stand::Own } else { Stand::Tree }, dest),
            Shape::Logic | Shape::Other => (Stand::Tree, false),
        },
    }
}

/// What a node is to the normal form (W8-03).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Shape {
    /// A form of statements: `Block`, `IfExpr`, `Switch`, `Exits`, `Build`.
    Form,
    /// A literal of an aggregate, made where its value goes.
    Literal,
    /// A `Logic`, which the normalization makes a form `IfExpr` when its
    /// right operand puts statements out or is a form or writes (R4).
    Logic,
    Other,
}

/// What `e` is to the normal form; without a `_`, so that a new node must say.
pub fn shape(e: &Expr) -> Shape {
    match e.kind {
        ExprKind::Block(_)
        | ExprKind::IfExpr { .. }
        | ExprKind::Switch { .. }
        | ExprKind::Exits { .. }
        | ExprKind::Build { .. } => Shape::Form,
        ExprKind::Struct { .. }
        | ExprKind::Variant { .. }
        | ExprKind::Event { .. }
        | ExprKind::Array(_)
        | ExprKind::Repeat { .. }
        | ExprKind::Tuple(_) => Shape::Literal,
        ExprKind::Lit(_)
        | ExprKind::Local(_)
        | ExprKind::Const(_)
        | ExprKind::ConstOnPath(_)
        | ExprKind::Unset
        | ExprKind::Unary(..)
        | ExprKind::Cast(_)
        | ExprKind::Binary { .. }
        | ExprKind::Cmp { .. }
        | ExprKind::Call { .. }
        | ExprKind::Prim { .. }
        | ExprKind::Field { .. }
        | ExprKind::Index { .. }
        | ExprKind::SpanOf(_)
        | ExprKind::EventRead(..)
        | ExprKind::Tag(_)
        | ExprKind::Payload { .. }
        | ExprKind::Move(_)
        | ExprKind::RefOf(_)
        | ExprKind::Dup(_)
        | ExprKind::Panic { .. }
        | ExprKind::FnRef(_)
        | ExprKind::Closure { .. }
        | ExprKind::AsClosure(_) => Shape::Other,
        ExprKind::Logic { .. } => Shape::Logic,
    }
}

/// Whether child `c` of `of` is read as a place (N6, V-31): C reads it as
/// an lvalue, so in the normal form it is a [`chain`]. It is the base of a
/// projection (`Field`, `Index`, `Payload`, `Tag`, `SpanOf`, of
/// [`Role::Base`]), the scrutinee of a `Switch`, the value a call calls
/// (C may read it twice), and a borrowed argument of a call or a capture
/// of a closure of an aggregate type. Not a destination, an `inout` argument
/// (a literal of places, §5.3 and §11.6, is of the places it writes) nor a
/// value given by `move`. Without a `_`, so that a new node must say.
pub fn read_as_place(of: Of<'_>, c: &Child<'_>, tys: &Types) -> bool {
    let (Of::Expr(e), Child::Expr(x, _, role)) = (of, c) else { return false };
    match e.kind {
        ExprKind::Field { .. }
        | ExprKind::Index { .. }
        | ExprKind::Payload { .. }
        | ExprKind::EventRead(..)
        | ExprKind::Tag(_)
        | ExprKind::SpanOf(_) => *role == Role::Base,
        // Its one child of an expression; its arms are blocks.
        ExprKind::Switch { .. } => true,
        ExprKind::Call { ref callee, .. } => {
            callee.value().is_some_and(|v| std::ptr::eq(v, *x)) || *role == Role::Read && tys.is_aggregate(x.ty)
        }
        // A capture passed by its address, as a borrowed argument.
        ExprKind::Closure { .. } => Mode::Borrow.by_address(tys, x.ty),
        ExprKind::Lit(_)
        | ExprKind::Local(_)
        | ExprKind::Const(_)
        | ExprKind::ConstOnPath(_)
        | ExprKind::Unset
        | ExprKind::Unary(..)
        | ExprKind::Cast(_)
        | ExprKind::Binary { .. }
        | ExprKind::Cmp { .. }
        | ExprKind::Logic { .. }
        | ExprKind::Prim { .. }
        | ExprKind::Struct { .. }
        | ExprKind::Variant { .. }
        | ExprKind::Event { .. }
        | ExprKind::Array(_)
        | ExprKind::Repeat { .. }
        | ExprKind::Tuple(_)
        | ExprKind::IfExpr { .. }
        | ExprKind::Exits { .. }
        | ExprKind::Block(_)
        | ExprKind::Build { .. }
        | ExprKind::Move(_)
        | ExprKind::RefOf(_)
        | ExprKind::Dup(_)
        | ExprKind::Panic { .. }
        | ExprKind::FnRef(_)
        | ExprKind::AsClosure(_) => false,
    }
}

/// Keep a table and its indices together through normalization. A plain
/// conditional constant may become a panic at the root of a chain.
pub(crate) fn chain_in(e: &Expr, m: &crate::Module) -> bool {
    chain(e)
        || matches!(e.kind, ExprKind::ConstOnPath(id) if m.consts.get(id.0 as usize).is_some_and(|c| !c.replicas.is_empty()))
}

/// Whether `e` is a link of a chain (N6): a local or a constant, or a
/// `Field`, an `Index` or a `Payload` of a base that is one. One level is
/// looked at: the base is a child [`read_as_place`] itself.
pub fn chain(e: &Expr) -> bool {
    match e.kind {
        ExprKind::Local(_)
        | ExprKind::Const(_)
        | ExprKind::Field { .. }
        | ExprKind::Index { .. }
        | ExprKind::Payload { .. } => true,
        ExprKind::Lit(_)
        | ExprKind::ConstOnPath(_)
        | ExprKind::Unset
        | ExprKind::Unary(..)
        | ExprKind::Cast(_)
        | ExprKind::Binary { .. }
        | ExprKind::Cmp { .. }
        | ExprKind::Logic { .. }
        | ExprKind::Call { .. }
        | ExprKind::Prim { .. }
        | ExprKind::SpanOf(_)
        | ExprKind::EventRead(..)
        | ExprKind::Tag(_)
        | ExprKind::Struct { .. }
        | ExprKind::Variant { .. }
        | ExprKind::Event { .. }
        | ExprKind::Array(_)
        | ExprKind::Repeat { .. }
        | ExprKind::Tuple(_)
        | ExprKind::IfExpr { .. }
        | ExprKind::Switch { .. }
        | ExprKind::Exits { .. }
        | ExprKind::Block(_)
        | ExprKind::Build { .. }
        | ExprKind::Move(_)
        | ExprKind::RefOf(_)
        | ExprKind::Dup(_)
        | ExprKind::Panic { .. }
        | ExprKind::FnRef(_)
        | ExprKind::Closure { .. }
        | ExprKind::AsClosure(_) => false,
    }
}

/// Of an element of a literal at a destination, whether it is made apart
/// from the other elements, so that its tree is its own: a call of an
/// aggregate type (D2), which the C backend puts in a statement before the
/// initializer, in the order written, and a `Build`, made in its part
/// (once for a `Repeat`). The other elements are of the tree
/// of the literal: the order of an initializer is not relied on (C leaves
/// it open; clang and gcc evaluate a struct in the order its fields are
/// declared). A node of effects in that tree before such a call is V-10
/// (`normal.rs`), as the call would be evaluated first. A `Build` so is a
/// form not at a root, which the normalization leaves there (V-09).
pub fn made_apart(x: &Expr, tys: &Types) -> bool {
    matches!(x.kind, ExprKind::Build { .. }) || tys.is_aggregate(x.ty) && matches!(x.kind, ExprKind::Call { .. })
}

/// Whether `x`, standing `here` ([`stand`]), is a `Build` made apart: made
/// in its part of a literal at a destination (V-09), where it stands, and
/// one element made apart whatever its body does, as a call is.
pub fn built_apart(x: &Expr, here: (Stand, bool)) -> bool {
    here == (Stand::Own, true) && matches!(x.kind, ExprKind::Build { .. })
}

/// The places an `inout` argument `e` writes, given to `f`, each an
/// expression that is a place ([`Expr::as_place`]); whether `e` is of the
/// forms that write places: a place, a span over a place, a slice of one (a
/// partial view, R-31), or (planar channels, §5.3) an array literal of those,
/// and a literal of a generated `Out` of those (§11.6); of a block, its
/// value (`{ alias r = g[next(inout i)]; [span(r[0]), span(r[1])] }`), of
/// no root a `Let` of the block declares (a write to it would be lost).
pub fn written_places<'a>(e: &'a Expr, f: &mut dyn FnMut(&'a Expr)) -> bool {
    match &e.kind {
        ExprKind::SpanOf(inner) => inner.as_place().map(|_| f(inner)).is_some(),
        _ if e.as_place().is_some() => {
            f(e);
            true
        }
        ExprKind::Block(b) => b.value.as_ref().is_some_and(|v| {
            let mut outside = true;
            let lets = |l| b.stmts.iter().any(|s| matches!(s.kind, StmtKind::Let(k, _) if k == l));
            written_places(v, &mut |p| {
                outside &= !p.place_root().is_some_and(lets);
                f(p)
            }) && outside
        }),
        // A projection of no place: of a value.
        ExprKind::Field { .. } | ExprKind::Index { .. } => false,
        _ => {
            let (n, mut k, mut all) = (written_kids(e), 0, true);
            expr_children(e, &mut |c| {
                if let Child::Expr(x, ..) = c
                    && k < n
                {
                    all = written_places(x, f) && all;
                }
                k += 1;
            });
            n > 0 && all
        }
    }
}

/// How many of the first children of `e` ([`expr_children`]) an `inout`
/// argument `e` writes through, the one choice of [`written_places`] and of
/// the roles of the normalization: the base of a place, the place of a span,
/// the first argument of a slice, the value of a block, and every element of
/// an array literal and of a literal of a generated `Out`. The other children
/// (an index, the range of a slice) are read.
pub fn written_kids(e: &Expr) -> usize {
    match &e.kind {
        ExprKind::Field { .. }
        | ExprKind::Index { .. }
        | ExprKind::SpanOf(_)
        | ExprKind::Block(_)
        | ExprKind::Prim { prim: Prim::Slice, .. } => 1,
        ExprKind::Array(_) | ExprKind::Struct { .. } => usize::MAX,
        _ => 0,
    }
}

/// The place statement `s` writes itself, apart from what its children write
/// (the `inout` arguments of a call): of an `Assign`, its place; of a
/// `Drop`, the place whose value it ends (of a `Move`, [`expr_written`]).
/// The one choice of the table of what a call writes and of V-21; every
/// form is named, so a new one is a compile error here.
pub fn stmt_written(s: &Stmt) -> Option<&Place> {
    match &s.kind {
        StmtKind::Assign(p, _) | StmtKind::Drop { place: p, .. } => Some(p),
        StmtKind::Let(..) | StmtKind::Alias(..) | StmtKind::Expr(_) | StmtKind::If(..) | StmtKind::While(..) => None,
        StmtKind::ForRange { .. } | StmtKind::Break(_) | StmtKind::Continue(_) | StmtKind::Return(_) => None,
        StmtKind::Leave(_) => None,
    }
}

/// The place expression `e` writes itself, apart from what its children
/// write: of a `Move`, the place whose value it takes, which ends there as
/// a `Drop`'s does ([`stmt_written`]). The one choice of the table of what a
/// call writes and of V-21.
pub fn expr_written(e: &Expr) -> Option<&Place> {
    match &e.kind {
        // Count the whole bulk argument: writes via the result's pointer
        // have the result as their root, not this parameter (V-29).
        ExprKind::Move(p) | ExprKind::RefOf(p) => Some(p),
        _ => None,
    }
}

/// Whether `stmts[k]` is the `Drop` of an overwrite: the next statement is
/// an `Assign` of the same place as written ([`Place::same_text`]). Its
/// `Drop` leaves the state of the root as it is; another `Drop` of a path
/// leaves it partly (W8-04 U5, `design/04-core.md`).
pub fn overwritten(stmts: &[Stmt], k: usize) -> bool {
    let Some(StmtKind::Drop { place, .. }) = stmts.get(k).map(|s| &s.kind) else { return false };
    matches!(stmts.get(k + 1).map(|s| &s.kind), Some(StmtKind::Assign(q, _)) if place.same_text(q))
}

pub fn walk_block(b: &Block, f: &mut dyn FnMut(&Expr)) {
    decls_block(b, false, &mut exprs(f));
}

pub fn walk_stmt(s: &Stmt, f: &mut dyn FnMut(&Expr)) {
    decls_stmt(s, false, &mut exprs(f));
}

pub fn walk_expr(e: &Expr, f: &mut dyn FnMut(&Expr)) {
    decls_child(Child::Expr(e, Eval::Always, Role::Read), false, &mut exprs(f));
}

/// The walks of a backend: those of [`walk_block`], [`walk_expr`] and
/// [`walk_decls`] less the values a panic shows ([`Eval::Observed`]), which
/// no backend evaluates (R-596: a `const` read there only is not named).
pub fn built_block(b: &Block, f: &mut dyn FnMut(&Expr)) {
    decls_block(b, true, &mut exprs(f));
}

pub fn built_expr(e: &Expr, f: &mut dyn FnMut(&Expr)) {
    decls_child(Child::Expr(e, Eval::Always, Role::Read), true, &mut exprs(f));
}

pub fn built_decls<'a>(b: &'a Block, f: &mut dyn FnMut(Met<'a>)) {
    decls_block(b, true, f);
}

/// [`walk_decls`] of an expression.
pub fn expr_decls<'a>(e: &'a Expr, f: &mut dyn FnMut(Met<'a>)) {
    decls_child(Child::Expr(e, Eval::Always, Role::Read), false, f);
}

/// The expressions a walk meets, to `f`.
fn exprs<'f>(f: &'f mut dyn FnMut(&Expr)) -> impl FnMut(Met<'_>) + 'f {
    move |m| {
        if let Met::Expr(e) = m {
            f(e)
        }
    }
}

/// What [`walk_decls`] meets: every expression, depth first, in evaluation
/// order (what [`walk_block`] gives), and the statements that declare a local.
pub enum Met<'a> {
    Expr(&'a Expr),
    /// A `Let` or an `Alias` after its value or place, a `ForRange` first.
    Decl(&'a Stmt, LocalId),
}

/// The walk of `b` with the declarations ([`Met`]): a reader
/// tells which declaration of a local a read is of (the C backend, R-523, by
/// [`built_decls`]: a local a flow binds in several blocks, read in some only).
pub fn walk_decls<'a>(b: &'a Block, f: &mut dyn FnMut(Met<'a>)) {
    decls_block(b, false, f);
}

/// The walk of `b`; of a backend (`built`), not into the values a panic shows.
fn decls_block<'a>(b: &'a Block, built: bool, f: &mut dyn FnMut(Met<'a>)) {
    block_children(b, Role::Read, &mut |p| match p {
        Part::Stmt(s) => decls_stmt(s, built, f),
        Part::Value(v, _) => decls_child(Child::Expr(v, Eval::Always, Role::Read), built, f),
    });
}

fn decls_stmt<'a>(s: &'a Stmt, built: bool, f: &mut dyn FnMut(Met<'a>)) {
    if let StmtKind::ForRange { local, .. } = s.kind {
        f(Met::Decl(s, local));
    }
    stmt_children(s, &mut |c| decls_child(c, built, f));
    if let StmtKind::Let(l, _) | StmtKind::Alias(l, _) = s.kind {
        f(Met::Decl(s, l));
    }
}

/// The one place a walk leaves out what no backend evaluates (D-15).
fn decls_child<'a>(c: Child<'a>, built: bool, f: &mut dyn FnMut(Met<'a>)) {
    if built && c.eval() == Eval::Observed {
        return;
    }
    match c {
        Child::Expr(x, ..) => {
            f(Met::Expr(x));
            expr_children(x, &mut |c| decls_child(c, built, f));
        }
        Child::Block(b, ..) => decls_block(b, built, f),
        Child::Place(p, role) => place_children(p, role, &mut |c| decls_child(c, built, f)),
    }
}
