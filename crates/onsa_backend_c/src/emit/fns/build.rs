//! The literals at a destination built element by element (D-03's (2)):
//! each element written into its part of the place, in the order written.

use super::dest::Dest;
use super::*;
use onsa_core::walk::made_apart;

/// The literals of one at a destination that are built element by element
/// ([`FnEmitter::apart`]).
pub(super) type Apart = HashSet<*const Expr>;

/// The length above which a `Repeat` is a loop built in its place
/// ([`FnEmitter::fill`]), not an initializer ([`FnEmitter::expr`]): the one
/// value both read (another in one only recurses without end).
pub(super) const REPEAT_INIT_MAX: u32 = 8;

impl<'a, 'm> FnEmitter<'a, 'm> {
    /// Of the literal `e` at a destination, the literals in it (itself too)
    /// built element by element, when it holds, through literals, (i) an
    /// element made apart (an aggregate call, D2: built in its part, not in
    /// a temporary copied), (ii) a `Repeat` of more than 8 (a loop), or
    /// (iii) a variant of a short payload ([`Cx::short`], R-550). Else none:
    /// its initializer, as before. A struct of a bulk region is not (its
    /// copy is E0200), nor is what it holds. Found once from the leaves.
    pub(super) fn apart(&self, e: &Expr) -> Option<Apart> {
        let mut set = Apart::new();
        (shape(e) == Shape::Literal && self.mark(e, &mut set)).then_some(set)
    }

    /// Whether `e` is built apart or is a literal that holds one; each such
    /// literal into `set`. The element of a `Repeat` is evaluated once and
    /// copied ([`Self::once`]), never built in its parts.
    fn mark(&self, e: &Expr, set: &mut Apart) -> bool {
        let mut any = |xs: &mut dyn Iterator<Item = &Expr>| xs.fold(false, |a, x| self.mark(x, set) | a);
        let apart = match &e.kind {
            ExprKind::Struct { ty, fields } => {
                !self.cx.bulk.contains_key(ty) && any(&mut fields.iter().map(|(_, x)| x))
            }
            ExprKind::Tuple(xs) | ExprKind::Array(xs) => any(&mut xs.iter()),
            ExprKind::Variant { ty, tag, fields } => any(&mut fields.iter()) | self.cx.short.contains(&(*ty, *tag)),
            ExprKind::Repeat { n, .. } => *n > REPEAT_INIT_MAX,
            _ => return made_apart(e, &self.cx.m.tys),
        };
        if apart {
            set.insert(e);
        }
        apart
    }

    /// Build the literal `e` of `set` into `d`, [`Self::written_apart`]: of
    /// a variant, its tag first (`(E){ .tag = N }`, which initializes the
    /// union, R-550), then its elements ([`Self::fill`]).
    pub(super) fn build(&mut self, d @ (_, ty, _): Dest<'_>, e: &Expr, set: &Apart) -> R<()> {
        let target = self.written_apart(d);
        if let ExprKind::Variant { tag, .. } = e.kind {
            let tn = self.cx.names.name(ty);
            self.line(&format!("{target} = (({tn}){{ .tag = {tag} }});"));
        }
        self.fill(&target, e, set)
    }

    /// The C lvalue of `d`, written in its parts ([`Self::build`],
    /// `build_into`): a place whose text checks or computes an index named
    /// once (`T* p = &…;`, W8-03's B5), its check run once and its index
    /// read before a part is written. Named before the value is made, as
    /// §3.5 has it after: the value writes no place an index reads (V-30),
    /// has no effect when the place has one (V-10), and writes `d` only
    /// once it is named.
    pub(super) fn written_apart(&mut self, (target, ty, place): Dest<'_>) -> String {
        match place {
            Some(p) if !simple(p) => {
                let (p, tn) = self.temp(ty);
                self.line(&format!("{tn}* {p} = &{target};"));
                format!("(*{p})")
            }
            _ => target.to_string(),
        }
    }

    /// `T name;` and the literal `e` of `set` built into it; of a variant,
    /// `E name = { .tag = N };` (an enum declared with no initializer and
    /// written in its parts is gcc's `-Wmaybe-uninitialized`, R-550).
    pub(super) fn build_new(&mut self, name: &str, ty: CTy, e: &Expr, set: &Apart) -> R<()> {
        let tn = self.cx.names.name(ty);
        match e.kind {
            ExprKind::Variant { tag, .. } => self.line(&format!("{tn} {name} = {{ .tag = {tag} }};")),
            _ => self.line(&format!("{tn} {name};")),
        }
        self.fill(name, e, set)
    }

    /// The elements of the literal `e` into their parts of `target`, in the
    /// order written, which is Core's (V-10): one of `set` built apart again,
    /// another assigned ([`Self::assign_value`]). A `Repeat` is a loop of
    /// its element, evaluated once (§3.5).
    // SPEC-GAP(S-1266): an element that panics leaves the parts before it
    // written: the value of the place after a panic is not promised.
    fn fill(&mut self, target: &str, e: &Expr, set: &Apart) -> R<()> {
        let base = (target.to_string(), false);
        let parts: Vec<(String, &Expr)> = match &e.kind {
            ExprKind::Struct { fields, .. } => {
                fields.iter().map(|(k, x)| Ok((self.field_access(&base, e.ty, *k)?, x))).collect::<R<_>>()?
            }
            ExprKind::Tuple(xs) => {
                (0..).zip(xs).map(|(i, x)| Ok((self.field_access(&base, e.ty, i)?, x))).collect::<R<_>>()?
            }
            ExprKind::Array(xs) => (0..)
                .zip(xs)
                .map(|(i, x): (u32, _)| {
                    Ok((self.index_access(target, e.ty, &i.to_string(), e.span, Bounds::Known)?, x))
                })
                .collect::<R<_>>()?,
            ExprKind::Variant { tag, fields, .. } => (0..)
                .zip(fields)
                .map(|(i, x)| Ok((self.payload_access(target, e.ty, *tag, i)?, x)))
                .collect::<R<_>>()?,
            ExprKind::Repeat { elem, n } => {
                let v = self.once(elem)?;
                self.open("{");
                self.line("uint32_t onsa_i;");
                self.line(&format!("for (onsa_i = 0; onsa_i < {n}; onsa_i++) {target}.a[onsa_i] = {v};"));
                self.close("}");
                return Ok(());
            }
            _ => return Err(internal("a literal built apart that is no literal")),
        };
        for (t, x) in parts {
            let d = (t.as_str(), x.ty, None);
            if set.contains(&(x as *const Expr)) {
                self.build(d, x, set)?;
            } else {
                self.assign_value(d, x, false)?;
            }
        }
        Ok(())
    }
}

/// Whether the C text of `p` is a name and its parts only: a local, its
/// fields and payloads, and indexes known in range of a literal, a
/// constant or a local (W8-03's B5). Another is named before it is written
/// more than once ([`FnEmitter::build`]).
fn simple(p: &Place) -> bool {
    match p {
        Place::Local(_) => true,
        Place::Field(b, _) | Place::Payload(b, ..) => simple(b),
        Place::Pick { .. } => false,
        Place::Index(b, i, _, bounds) => {
            *bounds == Bounds::Known
                && matches!(i.kind, ExprKind::Lit(_) | ExprKind::Const(_) | ExprKind::Local(_))
                && simple(b)
        }
    }
}
