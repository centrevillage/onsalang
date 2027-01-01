//! Places (§5.1, §5.2): a local and the projections
//! that reach a part of it. It reads the syntax tree and the names only, not
//! the walk (W8-05 makes it public): the projections of a pattern, the
//! sources of a head (what a partial view, a tail or an element of a
//! literal stands for is `crate::sources`'; the index of §7 is `deps.rs`').

use onsa_diag::Span;
use onsa_diag::internal::bug;
use onsa_syntax::ast::{Ast, ExprId, ExprKind, HolePath, PatId, PatKind};
use serde::{Deserialize, Serialize};

use super::deps::Deps;
use crate::binding::{Head, HeadRow};
use crate::body::{BodyInfo, LocalId};
use crate::names::body::{BodyNames, Origin, PathRes};
use crate::overlap::{Key, Step};

/// A place (§5.1): a local and its projections, outermost last.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) struct Place {
    pub(super) root: LocalId,
    pub(super) proj: Vec<Proj>,
}

/// One step into a value: a field, a tuple element, an element of an
/// array at an index, and (a pattern's) into the payload of a variant, which
/// stands for the whole of the enum value (§5.2, S-796): no step follows it.
/// A path of fields taken out is of these too ([`crate::body::Taken`]).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Proj {
    Field(String),
    Elem(u32),
    Index,
    Payload,
}

impl Proj {
    /// The shared step of this one ([`crate::overlap`]): of a field and a
    /// tuple element by itself, of a payload the whole of the enum value.
    pub(super) fn step(&self) -> Step<&Proj> {
        match self {
            Proj::Field(_) | Proj::Elem(_) => Step::Field(self),
            Proj::Index => Step::Index,
            Proj::Payload => Step::Payload(None),
        }
    }
}

/// Two fields of one kind apart when different; a name and a number not.
impl Key for &Proj {
    fn apart(self, other: Self) -> bool {
        match (self, other) {
            (Proj::Field(a), Proj::Field(b)) => a != b,
            (Proj::Elem(a), Proj::Elem(b)) => a != b,
            _ => false,
        }
    }
}

impl Place {
    /// This place and then the steps `proj` (none after a payload).
    pub(super) fn then(&self, proj: &[Proj]) -> Place {
        let mut p = self.clone();
        for step in proj {
            if p.proj.last() == Some(&Proj::Payload) {
                break;
            }
            p.proj.push(step.clone());
        }
        p
    }

    /// Whether every step is a field or a tuple element (no element, no
    /// payload): a path a value is taken out of (§5.2, S-85, S-1034), the
    /// whole too. The one test of it.
    pub(super) fn fields(&self) -> bool {
        self.proj.iter().all(|s| matches!(s, Proj::Field(_) | Proj::Elem(_)))
    }
}

/// The place `e` is, through parentheses: a local, and its fields, tuple
/// elements and elements (§5.2); `None` for any other value (a call, a
/// literal, a constant, a function item, a block, an `if` or a `match`). The
/// form is [`BodyNames::place_root`]'s, the one definition of it.
pub(super) fn place_of(ast: &Ast, names: &BodyNames, e: ExprId) -> Option<Place> {
    let (root, b) = names.place_root(ast, e)?;
    let (mut proj, mut x) = (Vec::new(), e);
    while x != root {
        let (base, step) = match &ast.expr(x).kind {
            ExprKind::Field { base, name } => (*base, Proj::Field(name.name.clone())),
            ExprKind::TupleIndex { base, index, .. } => (*base, Proj::Elem(*index)),
            ExprKind::Index { base, .. } => (*base, Proj::Index),
            _ => bug(Some(ast.expr(x).span), "a step of a place `place_root_node` does not take"),
        };
        proj.push(step);
        x = base;
    }
    proj.reverse();
    Some(Place { root: LocalId(b.0), proj })
}

pub(crate) fn fields_of(ast: &Ast, names: &BodyNames, e: ExprId) -> Option<Vec<Proj>> {
    let place = place_of(ast, names, e)?;
    place.fields().then_some(place.proj)
}

/// What [`pattern_places`] gives each element to.
pub(super) type Reads<'a> = dyn FnMut(Option<LocalId>, &[Proj], PatId) + 'a;

/// Each element the pattern `p` reads (S-803's D1, D2), with its
/// projection from the value the pattern matches (§5.4) and its
/// pattern: a local it binds (`Some`), a literal or constant it compares
/// and a variant whose value it reads whole at its position (`None`, a
/// variant before the locals of its payload, [`Proj::Payload`]); `_` none.
/// Each branch of a choice has its own.
pub(crate) fn pattern_places(ast: &Ast, info: &BodyInfo, p: PatId, proj: &mut Vec<Proj>, f: &mut Reads<'_>) {
    let kind = &ast.pat(p).kind;
    if matches!(kind, PatKind::TupleStruct { .. } | PatKind::Lit(_) | PatKind::Neg(_) | PatKind::Path(_)) {
        f(None, proj, p);
    }
    let mut each = |step: Proj, q: PatId, proj: &mut Vec<Proj>| {
        let n = proj.len();
        if proj.last() != Some(&Proj::Payload) {
            proj.push(step);
        }
        pattern_places(ast, info, q, proj, f);
        proj.truncate(n);
    };
    match kind {
        PatKind::Bind(_) => match info.pat_locals.get(&p) {
            Some(&l) => f(Some(l), proj, p),
            None => bug(Some(ast.pat(p).span), "a binding with no local"),
        },
        PatKind::Tuple(ps) => (ps.iter().enumerate()).for_each(|(i, &q)| each(Proj::Elem(i as u32), q, proj)),
        PatKind::TupleStruct { elems, .. } => elems.iter().for_each(|&q| each(Proj::Payload, q, proj)),
        PatKind::Struct { fields, .. } => fields.iter().for_each(|(n, q)| each(Proj::Field(n.name.clone()), *q, proj)),
        PatKind::Or(ps) => ps.iter().for_each(|&q| pattern_places(ast, info, q, proj, f)),
        PatKind::Wild | PatKind::Lit(_) | PatKind::Neg(_) | PatKind::Path(_) => {}
    }
}

/// The place a hole of a string literal names (§2.4, S-803): of its last
/// record a local, then the names after it, a tuple element by the types
/// stage's one test (`check_hole`); `None` of any other hole.
pub(super) fn hole_place(names: &BodyNames, e: ExprId, k: u32, hole: &HolePath) -> Option<Place> {
    let (at, PathRes::Local(b)) = names.interp.get(&(e, k))?.last()? else { return None };
    let proj = (hole.segments[*at as usize + 1..].iter())
        .map(|(s, index)| index.map_or_else(|| Proj::Field(s.name.clone()), Proj::Elem))
        .collect();
    Some(Place { root: LocalId(b.0), proj })
}

/// The text of the place `base` then `proj` (up to a payload): a note's.
pub(super) fn path_text(base: &str, proj: &[Proj]) -> String {
    let mut s = base.to_string();
    for step in proj.iter().take_while(|&p| p != &Proj::Payload) {
        match step {
            Proj::Field(n) => s += &format!(".{n}"),
            Proj::Elem(i) => s += &format!(".{i}"),
            _ => s += "[_]",
        }
    }
    s
}

/// The places a head borrows, each with its text ([`head_places`]).
pub(super) type Borrowed = Vec<(Place, Span)>;

/// The places of the sources of `head` at a borrow row (S-604: of each
/// tail; a view's base, S-217), with their text; `None` at an owned row.
pub(super) fn head_places((ast, names, info): (&Ast, &BodyNames, &BodyInfo), head: Head) -> Option<Borrowed> {
    let Some(HeadRow::Borrow { sources, .. }) = info.heads.get(&head) else { return None };
    let place = |&s: &ExprId| match place_of(ast, names, s) {
        Some(p) => (p, ast.expr(s).span),
        None => bug(Some(ast.expr(s).span), "a source no place"),
    };
    Some(sources.iter().map(place).collect())
}

/// The head that binds `l` (§5.4: a `let`, a `for`, an arm of a `match`)
/// and the places it borrows directly ([`head_places`], a `for`'s too;
/// `None` at an owned row); `None` of a binding no head binds (a parameter,
/// a `var`). A chain of borrow bindings goes on from the roots of those places.
pub(super) fn bound_by(cx: (&Ast, &BodyNames, &BodyInfo), l: LocalId) -> Option<(Head, Option<Borrowed>)> {
    let head = match cx.1.bindings[l.0 as usize].origin {
        Origin::Let(s) => Head::Let(s),
        Origin::For(s) => Head::For(s),
        Origin::Arm { scrutinee, .. } => Head::Match { scrutinee },
        _ => return None,
    };
    Some((head, head_places(cx, head)))
}

/// The numbers of some places by their roots ([`Deps::origins`]): a place
/// meets only those of a root in common, which are asked before
/// [`Deps::meets`] (its ways are long): each root and number, in order.
/// Made in `O(n log n)` of the places and their roots, asked by a binary search.
pub(super) struct ByRoot(Vec<(LocalId, usize)>);

impl ByRoot {
    /// Of the places `places`, by their order.
    pub(super) fn new<'p>(deps: &Deps, places: impl IntoIterator<Item = &'p Place>) -> ByRoot {
        let mut of = Vec::new();
        for (k, p) in places.into_iter().enumerate() {
            of.extend(deps.origins(p.root).map(|r| (r, k)));
        }
        of.sort_unstable();
        ByRoot(of)
    }

    /// The numbers of the places of the root `r`, in order.
    fn of(&self, r: LocalId) -> impl Iterator<Item = usize> + '_ {
        let start = self.0.partition_point(|&(x, _)| x < r);
        self.0[start..].iter().take_while(move |&&(x, _)| x == r).map(|&(_, k)| k)
    }

    /// The numbers of the places with a root of `l` in common, in order,
    /// once each: of one root, as kept (a search that stops at the first
    /// goes no further).
    pub(super) fn sharing<'s>(&'s self, deps: &Deps, l: LocalId) -> impl Iterator<Item = usize> + use<'s> {
        let mut roots = deps.origins(l).peekable();
        let first = roots.next();
        let (one, more) = match roots.peek() {
            Some(_) => {
                let mut all: Vec<usize> = first.into_iter().chain(roots).flat_map(|r| self.of(r)).collect();
                all.sort_unstable();
                all.dedup();
                (None, all)
            }
            None => (first, Vec::new()),
        };
        one.into_iter().flat_map(|r| self.of(r)).chain(more)
    }
}
