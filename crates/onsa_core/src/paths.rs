//! The places read and written, as a root and its steps ([`Path`]), and
//! whether two may share storage ([`disjoint`]): the one test of the
//! normalization and of V-21 and V-24 (D-15). It is the rule of the
//! checks (S-796): an index is the same as any other, whatever its value,
//! so only two different fields at the same step part two places.
//! A local of `LocalKind::Alias` stands for the place it names
//! ([`alias::resolve`]), and a local of a span of one place, under a step,
//! for that place ([`Table::viewed`]); one of a view the table defines, read,
//! for what it views ([`Table::views`]).

use onsa_sema::overlap::{self, Meet};

use crate::alias::{self, Table};
use crate::ir::{Block, CTy, Callee, Expr, ExprKind, LocalId, Mode, Place, Types};
use crate::owns;
use crate::prim::Prim;
use crate::walk::{
    Child, ChildMut, Eval, Part, PlaceRole, Role, Scope, block_children, expr_children, expr_children_mut,
    place_children, stmt_children,
};

/// A place without its indices: the local and the steps from it, outermost
/// last. Its root is no alias of the table it was made with, nor a span of
/// one place under a step.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Path {
    pub root: LocalId,
    pub steps: Vec<Step>,
}

/// A step into a value: a field of a struct or an element of a tuple, an
/// element of an array at any index, or a field of a variant of an enum
/// (its tag and the field).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Step {
    Field(u32),
    Index,
    Payload(u32, u32),
}

impl Path {
    /// The paths of place `p`, through the aliases and the views of `t`:
    /// one, or of a `Pick` (its alias too) one by alt, the union (V-21).
    pub fn of_place(t: &Table, p: &Place) -> Vec<Path> {
        path(t, p, &[])
    }

    /// The paths of expression `e` if the bottom of its chain ([`link`]) is a
    /// local, through the aliases and the views of `t`; `None` otherwise. A
    /// view adds no step: `slice(span(a), lo, hi)[c]` is `a[lo + c]`.
    pub fn of_expr(t: &Table, e: &Expr) -> Option<Vec<Path>> {
        let mut steps = Vec::new();
        match &bottom(e, &mut steps).kind {
            ExprKind::Local(l) => Some(path(t, &Place::Local(*l), &steps)),
            _ => None,
        }
    }

    /// Of [`Path::of_place`], the path when it is one, not of a `Pick`:
    /// what a fact or a state of one path is of (V-11).
    pub fn one(mut paths: Vec<Path>) -> Option<Path> {
        paths.pop().filter(|_| paths.is_empty())
    }
}

/// The paths of place `p` and then of `more`, outermost first (as [`bottom`]
/// gives them), its root through the aliases of `t`, and through the span
/// of one place it is when it has a step (memo 2.5; a local alone is the
/// view, which a `Let` writes): one by alt of a `Pick` ([`Place::alts`]).
fn path(t: &Table, p: &Place, more: &[Step]) -> Vec<Path> {
    let (p, mut out) = (alias::resolve(t, p), Vec::new());
    p.alts(&mut |p| {
        let mut steps = Vec::new();
        push_steps(p, &mut steps);
        steps.extend(more.iter().rev());
        out.push(match t.viewed(p.root()) {
            Some(v) if !steps.is_empty() => Path { root: v.root, steps: [&v.steps[..], &steps[..]].concat() },
            _ => Path { root: p.root(), steps },
        })
    });
    out
}

/// The steps of `p`, outermost last, after `out`'s.
fn push_steps(p: &Place, out: &mut Vec<Step>) {
    match p {
        Place::Local(_) => {}
        Place::Field(b, i) => {
            push_steps(b, out);
            out.push(Step::Field(*i));
        }
        Place::Index(b, ..) => {
            push_steps(b, out);
            out.push(Step::Index);
        }
        Place::Payload(b, tag, i) => {
            push_steps(b, out);
            out.push(Step::Payload(*tag, *i));
        }
        // None under a step, nor here ([`Place::alts`], V-35).
        Place::Pick { .. } => {}
    }
}

/// Of `e`, whether it is a link of the chain of a place read, and its step:
/// `None` of one of no step (a view, a tag, read whole). Its base
/// is its first child ([`base`]), of `Role::Base` but of a slice, whose
/// first argument it is. Every form named, so a new one is a compile error
/// here: the one choice of [`Path::of_expr`], [`outermost`], the spine of
/// the normalization and the bases it walks (D-15). [`Expr::as_place`] is
/// of its links of a field and an index alone, a place written; a payload
/// is a step of a place of the lowering's (`Place::Payload`), never written.
pub fn link(e: &Expr) -> Option<Option<Step>> {
    match &e.kind {
        ExprKind::Field { index, .. } => Some(Some(Step::Field(*index))),
        ExprKind::Index { .. } => Some(Some(Step::Index)),
        &ExprKind::Payload { tag, index, .. } => Some(Some(Step::Payload(tag, index))),
        ExprKind::SpanOf(_) | ExprKind::EventRead(..) | ExprKind::Tag(_) => Some(None),
        ExprKind::Prim { prim: Prim::Slice, .. } => Some(None),
        ExprKind::Lit(_) | ExprKind::Local(_) | ExprKind::Const(_) | ExprKind::ConstOnPath(_) | ExprKind::Unset => None,
        ExprKind::Unary(..) | ExprKind::Binary { .. } | ExprKind::Cmp { .. } | ExprKind::Logic { .. } => None,
        ExprKind::Cast(_) | ExprKind::FnRef(_) | ExprKind::Closure { .. } | ExprKind::AsClosure(_) => None,
        ExprKind::Call { .. }
        | ExprKind::Prim { .. }
        | ExprKind::Struct { .. }
        | ExprKind::Event { .. }
        | ExprKind::Variant { .. } => None,
        ExprKind::Array(_) | ExprKind::Repeat { .. } | ExprKind::Tuple(_) | ExprKind::IfExpr { .. } => None,
        ExprKind::Switch { .. } | ExprKind::Block(_) | ExprKind::Build { .. } | ExprKind::Panic { .. } => None,
        ExprKind::Exits { .. } => None,
        // Its place is a child of a place ([`reads`]).
        ExprKind::Move(_) | ExprKind::Dup(_) | ExprKind::RefOf(_) => None,
    }
}

/// Of a link ([`link`]), whether its child `c`, its `k`th, is its base: its
/// first, an expression, whatever its role (a slice's first argument is of
/// `Role::Read`). The one choice of [`base`] and of the bases `Walk::kids`
/// and [`reads`] walk (D-15). A base so is of a link, at the head of a
/// chain or a base itself ([`outermost`]); the role `Role::Base` is of the
/// form of a node alone.
pub fn is_base(k: usize, c: &Child<'_>) -> bool {
    k == 0 && matches!(c, Child::Expr(..))
}

/// The base of link `e` ([`link`]), [`is_base`].
pub fn base(e: &Expr) -> Option<&Expr> {
    link(e).and_then(|_| first(e))
}

/// The child of `e` that is its base if it is a link ([`is_base`]).
fn first(e: &Expr) -> Option<&Expr> {
    let (mut k, mut first) = (0, None);
    expr_children(e, &mut |c| {
        if is_base(k, &c)
            && let Child::Expr(x, ..) = c
        {
            first = Some(x);
        }
        k += 1;
    });
    first
}

/// [`base`], to change.
pub fn base_mut(e: &mut Expr) -> Option<&mut Expr> {
    link(e)?;
    let (mut k, mut first) = (0, None);
    expr_children_mut(e, &mut |c| {
        if let ChildMut::Expr(x, eval, role) = c
            && is_base(k, &Child::Expr(x, eval, role))
        {
            first = Some(x);
        }
        k += 1;
    });
    first
}

/// The bottom of the chain of `e`, the first of its bases no link, its
/// steps pushed to `steps`, outermost first.
fn bottom<'e>(mut e: &'e Expr, steps: &mut Vec<Step>) -> &'e Expr {
    while let Some(step) = link(e)
        && let Some(b) = first(e)
    {
        steps.extend(step);
        e = b;
    }
    e
}

/// Whether places `a` and `b` share no storage: their roots differ, or at a
/// step both have they are apart ([`meet`]: different fields, or different
/// fields of one variant) before any over. Otherwise they may overlap: one
/// a prefix of the other, apart only by indices, or by variants (their
/// payloads share storage, as the members of a C union).
pub fn disjoint(a: &Path, b: &Path) -> bool {
    a.root != b.root
        || (a.steps.iter().zip(&b.steps)).map(|(&x, &y)| meet(x, y)).find(|&m| m != Meet::Next) == Some(Meet::Apart)
}

/// The relation of steps `a` and `b` ([`overlap::meet`], D-15).
pub fn meet(a: Step, b: Step) -> Meet {
    overlap::meet(a.shared(), b.shared())
}

impl Step {
    /// The shared step of this one: a payload of its tag and field.
    fn shared(self) -> overlap::Step<u32> {
        match self {
            Step::Field(i) => overlap::Step::Field(i),
            Step::Index => overlap::Step::Index,
            Step::Payload(t, i) => overlap::Step::Payload(Some((t, i))),
        }
    }
}

/// Whether two places of which `None` is of no known place may share
/// storage: one of no known place meets all.
pub fn meets(a: Option<&Path>, b: Option<&Path>) -> bool {
    a.zip(b).is_none_or(|(a, b)| !disjoint(a, b))
}

/// The places child `c` reads, given to `f` (V-30, V-13, `None` of one no
/// path knows): of each chain in it, what its outermost link reads
/// ([`outermost`]), and those in its indices. A block is looked into, its
/// statements too. `views` says of a type whether it holds a view.
pub fn reads(t: &Table, c: Child<'_>, tys: &Types, views: &dyn Fn(CTy) -> bool, f: &mut dyn FnMut(Option<Path>)) {
    match c {
        Child::Expr(x, ..) => read(t, x, false, tys, views, f),
        Child::Block(b, ..) => block_children(b, Role::Read, &mut |p| match p {
            Part::Stmt(s) => stmt_children(s, &mut |c| reads(t, c, tys, views, f)),
            Part::Value(v, _) => read(t, v, false, tys, views, f),
        }),
        // Of a place, the indices of it and of its prefixes are read.
        Child::Place(p, _) => place_children(p, PlaceRole::Write, &mut |c| reads(t, c, tys, views, f)),
    }
}

/// The places value `v`, of an aggregate, reads while it is made where it
/// goes (§12.7, S-76), given to `f` (`None` of one no path knows): of each
/// tail ([`owns::tails`]), of a call, what each argument passed by its
/// address ([`crate::ir::Mode::by_address`]) or of a type that holds a view
/// is, and the value it calls of such a type ([`tails`]); of a literal, all it reads ([`reads`]); of a `Build`,
/// all its body reads and the places it writes ([`crate::writes`]); of a read of a
/// place, nothing (C copies a place to itself too). An argument passed by
/// value is read before the call (S-1294). The one test of (DST) and of V-13 (D-15).
// S-1294 (§12.7): the arguments the destination is read from are those that
// pass a place (by address, or of a type that holds a view); one passed by
// value is read before the call.
pub fn built_reads(t: &Table, v: &Expr, tys: &Types, views: &dyn Fn(CTy) -> bool, f: &mut dyn FnMut(Option<Path>)) {
    if !tys.is_aggregate(v.ty) {
        return;
    }
    let mut ends = Vec::new();
    owns::tails(v, &mut |e| ends.push(e));
    for e in ends {
        match &e.kind {
            ExprKind::Call { args, .. } | ExprKind::Prim { args, .. } => {
                addressed(t, e, args, tys, views, &mut |_, _, p| f(p));
            }
            ExprKind::Struct { .. }
            | ExprKind::Event { .. }
            | ExprKind::Variant { .. }
            | ExprKind::Array(_)
            | ExprKind::Tuple(_)
            | ExprKind::Repeat { .. } => reads(t, Child::Expr(e, Eval::Always, Role::Dest), tys, views, f),
            // Made in place too: all its body reads, and what it writes out of
            // itself, whole through an `inout` argument (no table of callees).
            ExprKind::Build { body, .. } => {
                let c = Child::Block(body, Scope::Opens, Eval::Loop);
                reads(t, c, tys, views, f);
                crate::writes::each(&crate::writes::Writes::default(), t, c, f);
            }
            // A read of a place, or of no aggregate made; a tail is no form, nor a panic.
            ExprKind::Lit(_) | ExprKind::Local(_) | ExprKind::Const(_) | ExprKind::Unset => {}
            ExprKind::ConstOnPath(_) => {}
            ExprKind::Unary(..) | ExprKind::Binary { .. } | ExprKind::Cmp { .. } | ExprKind::Logic { .. } => {}
            ExprKind::Cast(_) | ExprKind::FnRef(_) | ExprKind::Closure { .. } | ExprKind::AsClosure(_) => {}
            ExprKind::Field { .. } | ExprKind::Index { .. } | ExprKind::Payload { .. } | ExprKind::SpanOf(_) => {}
            ExprKind::EventRead(..) => {}
            ExprKind::Tag(_) | ExprKind::Move(_) | ExprKind::Dup(_) | ExprKind::RefOf(_) | ExprKind::Panic { .. } => {}
            ExprKind::IfExpr { .. } | ExprKind::Switch { .. } | ExprKind::Exits { .. } | ExprKind::Block(_) => {}
        }
    }
}

/// The places passed by address, including views and captures (V-13, V-38).
pub(crate) fn addressed(
    t: &Table,
    e: &Expr,
    args: &[crate::ir::Arg],
    tys: &Types,
    views: &dyn Fn(CTy) -> bool,
    each: &mut dyn FnMut(&Expr, Mode, Option<Path>),
) {
    let callee = match &e.kind {
        ExprKind::Call { callee: Callee::Value(x), .. } if views(x.ty) => Some(&**x),
        _ => None,
    };
    let by_ref = args.iter().filter(|a| views(a.expr.ty) || a.mode.by_address(tys, a.expr.ty));
    for (x, mode) in callee.into_iter().map(|x| (x, Mode::Borrow)).chain(by_ref.map(|a| (&a.expr, a.mode))) {
        let f = &mut |p| each(x, mode, p);
        match whole(x) {
            Some((p, _)) => Path::of_place(t, p).into_iter().for_each(|p| resolved(t, p, f)),
            None => _ = tails(t, x, &mut Vec::new(), tys, views, f),
        }
    }
}

/// The place node `e` reads whole, and whether it is gone after: of a
/// `Move` (gone) and of a `Dup` or a `RefOf`. The one choice of [`reads`] and of
/// the reads the normalization keeps (`Walk::node`, D-15).
pub fn whole(e: &Expr) -> Option<(&Place, bool)> {
    match &e.kind {
        ExprKind::Move(p) => Some((p, true)),
        ExprKind::Dup(p) | ExprKind::RefOf(p) => Some((p, false)),
        _ => None,
    }
}

/// [`reads`] of `e`, a base when `base`.
fn read(t: &Table, e: &Expr, base: bool, tys: &Types, views: &dyn Fn(CTy) -> bool, f: &mut dyn FnMut(Option<Path>)) {
    let place = outermost(t, e, base, tys, views, f);
    if let Some((p, _)) = whole(e) {
        Path::of_place(t, p).into_iter().for_each(|p| resolved(t, p, f));
    }
    let mut k = 0;
    expr_children(e, &mut |c| {
        match c {
            Child::Expr(x, ..) => read(t, x, place && is_base(k, &c), tys, views, f),
            c => reads(t, c, tys, views, f),
        }
        k += 1;
    });
}

/// Of `e`, a base when `base`: the places it reads at its head, given to
/// `f`, and whether its first child is a base. A local, and a link not a
/// base, read what the bottom of their chain is (§5.2), its steps after:
/// of a local, its path; of a view no place is, the places of each value
/// it may be (the tails of a block and of the arms of a form, every one),
/// and of another view, `None`; of a value of no view, nothing. The links
/// below a link are bases, so the chain is walked down once (W8-03 C4c2):
/// of one that reads nothing, each of them is of the same bottom, and would
/// read nothing either. The one choice of [`reads`] and of the reads the
/// normalization keeps (W8-03 C3, C4b3, D-15).
pub fn outermost(
    t: &Table,
    e: &Expr,
    base: bool,
    tys: &Types,
    views: &dyn Fn(CTy) -> bool,
    f: &mut dyn FnMut(Option<Path>),
) -> bool {
    let link = link(e).is_some();
    if base || !link && !matches!(e.kind, ExprKind::Local(_)) {
        return base && link;
    }
    tails(t, e, &mut Vec::new(), tys, views, f);
    link
}

/// What [`outermost`] reads of the chain of `e`, `steps` below it, and
/// whether it reads: of a literal of views, each of its views whole; of a
/// closure, each place it captures by its address whole; of a function
/// pointer as a closure, what the pointer reads. The one walk of what a
/// local of a view views too (`Table::record`).
pub(crate) fn tails(
    t: &Table,
    e: &Expr,
    steps: &mut Vec<Step>,
    tys: &Types,
    views: &dyn Fn(CTy) -> bool,
    f: &mut dyn FnMut(Option<Path>),
) -> bool {
    let n = steps.len();
    let x = bottom(e, steps);
    let mut arms = |blocks: &mut dyn Iterator<Item = &Block>| {
        let mut read = false;
        blocks.filter_map(|b| b.value.as_deref()).for_each(|v| read |= tails(t, v, steps, tys, views, f));
        read
    };
    let read = match &x.kind {
        ExprKind::Local(l) => {
            path(t, &Place::Local(*l), steps).into_iter().for_each(|p| resolved(t, p, f));
            true
        }
        _ if !views(x.ty) => false,
        ExprKind::Block(b) => arms(&mut std::iter::once(b)),
        ExprKind::IfExpr { then, else_, .. } => arms(&mut [then, else_].into_iter()),
        ExprKind::Switch { arms: a, default, .. } => arms(&mut a.iter().map(|a| &a.1).chain(default)),
        ExprKind::Exits { arms: a } => {
            let mut read = false;
            crate::walk::leaving(a, &mut |b| {
                crate::walk::left(b).into_iter().for_each(|v| read |= tails(t, v, steps, tys, views, f))
            });
            read
        }
        ExprKind::Struct { .. } | ExprKind::Array(_) => {
            let mut read = false;
            expr_children(x, &mut |c| match c {
                Child::Expr(v, ..) if views(v.ty) => read |= tails(t, v, &mut Vec::new(), tys, views, f),
                _ => {}
            });
            read
        }
        ExprKind::Closure { caps, .. } => {
            let by_address = caps.iter().filter(|c| Mode::Borrow.by_address(tys, c.ty));
            by_address.fold(false, |read, c| tails(t, c, &mut Vec::new(), tys, views, f) | read)
        }
        ExprKind::AsClosure(p) => tails(t, p, &mut Vec::new(), tys, views, f),
        _ => {
            f(None);
            true
        }
    };
    steps.truncate(n);
    read
}

/// Path `p` given to `f`, of a root a local of a view of `t` (no parameter,
/// [`Table::views`]) each place it views whole: the one reading of a view
/// of [`reads`] and [`built_reads`] (W8-05 U3f). Of a local of a view `t`
/// does not define (an empty table), `p` itself.
fn resolved(t: &Table, p: Path, f: &mut dyn FnMut(Option<Path>)) {
    match t.views(p.root) {
        Some(places) => places.iter().cloned().for_each(f),
        None => f(Some(p)),
    }
}
