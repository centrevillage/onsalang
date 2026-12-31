//! The E0504 of an arm (§7, S-623): its guard reads a name that two
//! alternatives of its pattern, able to match one value, bind to different
//! parts of it. A choice binds with the first alternative that matches and
//! the guard is evaluated once, so the guard would read the part of that
//! alternative only.
//!
//! The alternatives are compared on the tree of the pattern, a pair of nodes
//! at one place at a time, and never opened into their forms: a value
//! matches a tuple, a variant or a struct when each of its parts matches the
//! part of the pattern, so whether two forms can match one value and bind
//! the name at different places is asked of each part apart. For one name
//! a pair of nodes is met at most once (it is reached from the one pair of
//! its parents): O(nodes²), no table. Two nodes whose forms all bind the
//! name at one place each are answered from those places, and the parts
//! that do not hold the name are compared before the one that does, so a
//! choice of alternatives that differ by a literal beside the name is not
//! walked into. The recursion is as deep as the pattern (§2.5).

use super::patterns::literal_value;
use crate::exhaust::P;
use crate::pat::each_bind;

use super::*;

/// A node of a pattern as the comparison reads it.
enum Node<'p> {
    /// Any value as far as this check reads: `_`, a binding, a constant
    /// (whose value is not looked at, §7).
    Any,
    /// The value of a literal ([`literal_value`]).
    Lit(P),
    /// A tuple or a struct (`None`) or a variant (of its index), and its parts.
    Ctor(Option<u32>, Parts<'p>),
    Or(&'p [PatId]),
}

/// The parts of a [`Node::Ctor`].
enum Parts<'p> {
    /// The elements of a tuple or a variant, by place.
    Places(&'p [PatId]),
    /// The fields of a struct, by name: one not written is a `_`.
    Fields(&'p [(Ident, PatId)]),
}

/// A step from a node to one of its parts: the place of an element or the
/// name of a field.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Key<'p> {
    At(usize),
    Field(&'p str),
}

/// The parts of two nodes of one constructor side by side: `None` is a part
/// the second does not write (a `_`). A field only the second writes is not
/// in them: it meets the `_` of the first, and the `x` it may hold is at
/// another place than that of the first.
type Pairs = Vec<(Option<PatId>, Option<PatId>)>;

impl<'p> Parts<'p> {
    fn each(&self) -> Vec<(Key<'p>, PatId)> {
        match self {
            Parts::Places(ps) => ps.iter().enumerate().map(|(i, &p)| (Key::At(i), p)).collect(),
            Parts::Fields(fs) => fs.iter().map(|f| (Key::Field(f.0.name.as_str()), f.1)).collect(),
        }
    }

    /// `None` when the two do not have the shape of one type: a pattern
    /// against a value of a type that failed (§18.1) is not compared.
    fn pairs(&self, other: &Parts<'_>) -> Option<Pairs> {
        match (self, other) {
            (Parts::Places(a), Parts::Places(b)) if a.len() == b.len() => {
                Some(a.iter().zip(b.iter()).map(|(&p, &q)| (Some(p), Some(q))).collect())
            }
            (Parts::Fields(a), Parts::Fields(b)) => {
                let find = |n: &Ident| b.iter().find(|f| f.0.name == n.name).map(|f| f.1);
                Some(a.iter().map(|(n, p)| (Some(*p), find(n))).collect())
            }
            _ => None,
        }
    }
}

/// Where the forms of a node bind `x`.
#[derive(Clone, Copy, PartialEq)]
enum Place {
    /// At one place, the same in every form (a number of [`Choice::paths`]).
    One(u32),
    /// At places that differ from one form to another.
    Many,
}

/// The pattern of an arm, read for one name `x` its guard reads.
struct Choice<'c> {
    ast: &'c Ast,
    info: &'c BodyInfo,
    x: LocalId,
    /// The nodes that bind `x` or hold one that does, and where.
    holds: HashMap<PatId, Place>,
    /// The paths from a node down to `x`, each a step and the rest: the
    /// number of one is its index plus one, `0` is `x` itself.
    paths: HashMap<(Key<'c>, u32), u32>,
}

impl<'c> Choice<'c> {
    fn new(ast: &'c Ast, info: &'c BodyInfo, x: LocalId, pat: PatId) -> Self {
        let mut c = Choice { ast, info, x, holds: HashMap::default(), paths: HashMap::default() };
        c.mark(pat);
        c
    }

    /// Where `p` holds `x`, kept in [`Choice::holds`] for `p` and its parts.
    fn mark(&mut self, p: PatId) -> Option<Place> {
        let place = match self.node(p) {
            _ if self.binds(p) => Some(Place::One(0)),
            Node::Ctor(_, parts) => {
                let mut found = None;
                for (key, q) in parts.each() {
                    if let Some(at) = self.mark(q) {
                        found = Some(match at {
                            Place::One(rest) => {
                                let next = self.paths.len() as u32 + 1;
                                Place::One(*self.paths.entry((key, rest)).or_insert(next))
                            }
                            Place::Many => Place::Many,
                        });
                    }
                }
                found
            }
            Node::Or(ps) => {
                let places: Vec<Place> = ps.iter().filter_map(|&q| self.mark(q)).collect();
                places.first().map(|&first| if places.iter().all(|&o| o == first) { first } else { Place::Many })
            }
            _ => None,
        };
        if let Some(at) = place {
            self.holds.insert(p, at);
        }
        place
    }

    fn binds(&self, p: PatId) -> bool {
        self.info.pat_locals.get(&p) == Some(&self.x)
    }

    fn holds(&self, p: PatId) -> bool {
        self.holds.contains_key(&p)
    }

    fn node(&self, p: PatId) -> Node<'c> {
        let ctor = || self.info.pat_ctors.get(&p).copied();
        match &self.ast.pat(p).kind {
            PatKind::Lit(l) => Node::Lit(literal_value(l, false)),
            PatKind::Neg(l) => Node::Lit(literal_value(l, true)),
            PatKind::Tuple(ps) => Node::Ctor(None, Parts::Places(ps)),
            PatKind::Struct { fields, .. } => Node::Ctor(None, Parts::Fields(fields)),
            PatKind::Path(_) if ctor().is_some() => Node::Ctor(ctor(), Parts::Places(&[])),
            PatKind::TupleStruct { elems, .. } if ctor().is_some() => Node::Ctor(ctor(), Parts::Places(elems)),
            PatKind::Or(ps) => Node::Or(ps),
            _ => Node::Any,
        }
    }

    /// Whether the nodes `p` and `q` at one place can match one value
    /// (`None` is a `_`). Two that have not the shape of one type cannot.
    fn meet(&self, p: Option<PatId>, q: Option<PatId>) -> bool {
        let (Some(p), Some(q)) = (p, q) else { return true };
        match (self.node(p), self.node(q)) {
            (Node::Any, _) | (_, Node::Any) => true,
            (Node::Or(ps), _) => ps.iter().any(|&a| self.meet(Some(a), Some(q))),
            (_, Node::Or(qs)) => qs.iter().any(|&b| self.meet(Some(p), Some(b))),
            // A string with an interpolation has no value known here.
            (Node::Lit(P::Const), Node::Lit(_)) | (Node::Lit(_), Node::Lit(P::Const)) => true,
            (Node::Lit(a), Node::Lit(b)) => a == b,
            (Node::Ctor(s, ps), Node::Ctor(t, qs)) => {
                s == t && ps.pairs(&qs).is_some_and(|w| w.into_iter().all(|(a, b)| self.meet(a, b)))
            }
            _ => false,
        }
    }

    /// Whether forms of `p` and `q`, nodes at one place that both hold `x`,
    /// can match one value and bind `x` at different places.
    fn cross(&self, p: PatId, q: PatId) -> bool {
        if let (Place::One(a), Place::One(b)) = (self.holds[&p], self.holds[&q]) {
            return a != b && self.meet(Some(p), Some(q));
        }
        match (self.node(p), self.node(q)) {
            (Node::Or(ps), _) => ps.iter().any(|&a| self.holds(a) && self.cross(a, q)),
            (_, Node::Or(qs)) => qs.iter().any(|&b| self.holds(b) && self.cross(p, b)),
            (Node::Ctor(s, ps), Node::Ctor(t, qs)) if s == t => {
                let Some(pairs) = ps.pairs(&qs) else { return false };
                // The part that holds `x` in each: the same one is asked
                // again after the others, two different ones bind it at
                // different places.
                let has = |r: Option<PatId>| r.is_some_and(|r| self.holds(r));
                let same = pairs.iter().position(|w| has(w.0)).filter(|&i| has(pairs[i].1));
                let mut others = pairs.iter().enumerate().filter(|&(i, _)| Some(i) != same);
                others.all(|(_, &(a, b))| self.meet(a, b))
                    && same.is_none_or(|i| self.cross(pairs[i].0.unwrap(), pairs[i].1.unwrap()))
            }
            (Node::Ctor(..), Node::Ctor(..)) => false,
            // `x` itself against `x` deeper in the other.
            _ => self.meet(Some(p), Some(q)),
        }
    }

    /// Two alternatives of a choice in `p`, which holds `x`, that can match
    /// one value and bind `x` at different places: the first pair of one
    /// choice, the outer choices first.
    fn conflict(&self, p: PatId) -> Option<(PatId, PatId)> {
        if self.holds.get(&p) != Some(&Place::Many) {
            return None;
        }
        match self.node(p) {
            Node::Or(ps) => {
                let ps: Vec<PatId> = ps.iter().copied().filter(|&a| self.holds(a)).collect();
                for (i, &a) in ps.iter().enumerate() {
                    if let Some(&b) = ps[i + 1..].iter().find(|&&b| self.cross(a, b)) {
                        return Some((a, b));
                    }
                }
                ps.iter().find_map(|&a| self.conflict(a))
            }
            Node::Ctor(_, parts) => parts.each().into_iter().find(|q| self.holds(q.1)).and_then(|q| self.conflict(q.1)),
            _ => None,
        }
    }
}

impl Checker<'_> {
    /// The E0504 of the arm of the pattern `pat` and the guard `g` of a
    /// `match` of a value of type `st` (§7, S-623), at the first read in `g`
    /// of a name it finds: none when the guard reads no name an alternative
    /// of a choice binds, nor when the arms are not judged (a value of a
    /// type that failed, §18.1).
    pub(super) fn choice_guard(&mut self, pat: PatId, g: ExprId, st: TyId) -> R<()> {
        if !self.judges_arms(st) {
            return Ok(());
        }
        let (mut all, mut outer) = (Vec::new(), HashSet::default());
        each_bind(self.ast, pat, true, &mut |q, _| all.push(q));
        each_bind(self.ast, pat, false, &mut |q, _| {
            outer.insert(q);
        });
        let chosen: HashSet<LocalId> =
            all.iter().filter(|q| !outer.contains(*q)).filter_map(|q| self.info.pat_locals.get(q).copied()).collect();
        if chosen.is_empty() {
            return Ok(());
        }
        let mut asked = HashSet::default();
        for (at, x) in self.guard_reads(g) {
            if !chosen.contains(&x) || !asked.insert(x) {
                continue;
            }
            if let Some(pair) = Choice::new(self.ast, &self.info, x, pat).conflict(pat) {
                return Err(self.split_name(at, pair));
            }
        }
        Ok(())
    }

    /// The locals the expression `g` reads, at each read, in the order of
    /// the text: a name of a hole of a string too (§2.4), at its first
    /// name.
    fn guard_reads(&self, g: ExprId) -> Vec<(Span, LocalId)> {
        let (mut out, mut work) = (Vec::new(), vec![g]);
        while let Some(e) = work.pop() {
            let expr = self.expr(e);
            if let Some(&Target::Local(l)) = self.info.targets.get(&e) {
                out.push((expr.span, l));
            }
            if let ExprKind::Lit(Lit::Str(s)) = &expr.kind {
                for (k, seg) in (0..).zip(&s.segments) {
                    if let (StrSeg::Interp(hole), Some(&Target::Local(l))) = (seg, self.info.hole_targets.get(&(e, k)))
                    {
                        out.push((hole.segments[0].0.span, l));
                    }
                }
            }
            work.extend(self.ast.work_exprs(e).into_iter().rev());
        }
        out
    }

    /// The E0504 at the read `span` of a name that the alternatives `a` and
    /// `b` bind to different parts. No candidate: the arm is written for
    /// each alternative (§7).
    fn split_name(&mut self, span: Span, (a, b): (PatId, PatId)) -> Stop {
        let name = self.src(span);
        let message = format!(
            "the guard reads `{name}`, which two alternatives able to match one value bind to different parts; \
             it is read from the first alternative that matches (§7)"
        );
        let d = Diagnostic::new(Stage::Types, Code::E0504, span, message)
            .with_found(name.clone())
            .with_note(self.ast.pat(a).span, format!("this alternative binds `{name}` to one part"))
            .with_note(self.ast.pat(b).span, "this one, which can match the same value, to another")
            .with_rule("write an arm for each alternative, each with the guard");
        self.diag(d)
    }
}
