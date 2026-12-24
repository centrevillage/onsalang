//! The literals at a destination built element by element (D-03's (2)):
//! each element written into its part of the place, in the order written.

use super::dest::Dest;
use super::*;
use onsa_core::walk::{chain, made_apart};

/// The literals of one at a destination that are built element by element
/// ([`FnEmitter::apart`]).
pub(super) type Apart = HashSet<*const Expr>;

/// Only large elements need a destination to bound the frame (R-655).
/// A short initializer holds at most 8 × 4096 bytes. Keeping small elements
/// local lets the C compiler vectorize repeated writes to state in a tick.
const MAX_LOCAL_REPEAT_BYTES: u32 = 4096;

impl<'a, 'm> FnEmitter<'a, 'm> {
    fn large_element(&self, elem: &Expr) -> bool {
        onsa_core::size_align(self.cx.m, elem.ty).0 > MAX_LOCAL_REPEAT_BYTES
    }

    /// Both `mark` and `expr` must choose the same repeats to build apart.
    /// At zero, evaluate and discard the element in `expr`.
    pub(super) fn repeat_apart(&self, elem: &Expr, n: u32) -> bool {
        n > 8 || n != 0 && self.large_element(elem)
    }

    /// Mark literals that need separate writes, up through their parents.
    pub(super) fn apart(&self, e: &Expr) -> Option<Apart> {
        let mut set = Apart::new();
        (shape(e) == Shape::Literal && self.mark(e, &mut set)).then_some(set)
    }

    /// Mark enclosing literals for calls returning aggregates, builds and
    /// variants needing separate initialization. Aggregate places, constants
    /// and `Move` also need field writes to avoid a parent-sized temporary.
    /// A repeat stops the walk: above `MAX_LOCAL_REPEAT_BYTES` build into
    /// element zero, otherwise only long repeats need separate writes.
    fn mark(&self, e: &Expr, set: &mut Apart) -> bool {
        let mut any = |xs: &mut dyn Iterator<Item = &Expr>| xs.fold(false, |a, x| self.mark(x, set) | a);
        let apart = match &e.kind {
            ExprKind::Struct { fields, .. } => any(&mut fields.iter().map(|(_, x)| x)),
            ExprKind::Tuple(xs) | ExprKind::Array(xs) => any(&mut xs.iter()),
            ExprKind::Variant { ty, tag, fields } => any(&mut fields.iter()) | self.cx.short.contains(&(*ty, *tag)),
            ExprKind::Repeat { elem, n } => self.repeat_apart(elem, *n),
            _ => {
                let tys = &self.cx.m.tys;
                return made_apart(e, tys)
                    || tys.is_aggregate(e.ty) && (chain(e) || matches!(e.kind, ExprKind::Move(_)));
            }
        };
        if apart {
            set.insert(e);
        }
        apart
    }

    /// Initialize the union too (R-550), without an enum-sized temporary.
    pub(super) fn build(&mut self, d: Dest<'_>, e: &Expr, set: &Apart, skip: &Apart) -> R<()> {
        let target = self.written_apart(d);
        if let ExprKind::Variant { tag, .. } = e.kind {
            self.line(&format!("memset(&{target}, 0, sizeof {target});"));
            self.line(&format!("{target}.tag = {tag};"));
        }
        self.fill(&target, e, set, skip)
    }

    /// The C lvalue of `d`, written in its parts ([`Self::build`],
    /// `build_into`): a place whose text checks or computes an index named
    /// once (`T* p = &…;`, W8-03's B5), its check run once and its index
    /// read before a part is written (§3.5). The value writes no place an
    /// index reads (V-30) and has no effect when the place has one (V-10).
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
        self.fill(name, e, set, &Apart::new())
    }

    /// The elements of the literal `e` into their parts of `target`, in the
    /// order written, which is Core's (V-10): one of `set` built apart again,
    /// another assigned ([`Self::assign_value`]). A `Repeat` is a loop of
    /// its element, evaluated once (§3.5).
    /// A panic may leave earlier parts written: §9.2 promises no value
    /// for places written by the interrupted call.
    fn fill(&mut self, target: &str, e: &Expr, set: &Apart, skip: &Apart) -> R<()> {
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
                // Finish the first element (including any inner loops) before
                // opening the copy loop, so their indices never nest.
                let (start, v) = if self.large_element(elem) {
                    let first = format!("{target}.a[0]");
                    self.assign_into(&first, elem.ty, elem)?;
                    if *n == 1 {
                        return Ok(());
                    }
                    (1, first)
                } else {
                    (0, self.once(elem)?)
                };
                self.open("{");
                self.line("uint32_t onsa__i;");
                self.line(&format!("for (onsa__i = {start}; onsa__i < {n}; onsa__i++) {target}.a[onsa__i] = {v};"));
                self.close("}");
                return Ok(());
            }
            _ => return Err(internal("a literal built apart that is no literal")),
        };
        for (t, x) in parts {
            if skip.contains(&std::ptr::from_ref(x)) {
                continue;
            }
            let d = (t.as_str(), x.ty, None);
            if set.contains(&(x as *const Expr)) {
                self.build(d, x, set, skip)?;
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
