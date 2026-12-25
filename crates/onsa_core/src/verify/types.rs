//! The checks of the verifier where a node is, form by form (V-01, V-03,
//! V-05 to V-08): the type of a child is the `ty` of the child, which the walk
//! (`scope.rs`) has checked.

use onsa_sema::widens;

use super::{R, Rule, V};
use crate::bounds::{Base, Unbounded};
use crate::ir::*;
use crate::layout::DropKind;
use crate::prim::scalar;
use crate::walk::{PlaceRole, written_places};

impl<'a> V<'a> {
    pub(super) fn same(&self, a: CTy, b: CTy, what: &str) -> R<()> {
        if a == b {
            Ok(())
        } else {
            Err(self.err(
                Rule::V01,
                format!(
                    "{what}: type mismatch `{}` vs `{}`",
                    crate::dump::type_name(self.m, a),
                    crate::dump::type_name(self.m, b)
                ),
            ))
        }
    }

    /// That `t` is the type `want` (the type of a literal of a struct, an
    /// enum or a span), which the verifier compares by kind, adding no type.
    fn is(&self, want: &TyKind, t: CTy, what: &str) -> R<()> {
        if self.kind(t)? == want {
            Ok(())
        } else {
            Err(self.err(
                Rule::V01,
                format!(
                    "{what}: type mismatch `{}` vs `{}`",
                    crate::dump::kind_name(self.m, want),
                    crate::dump::type_name(self.m, t)
                ),
            ))
        }
    }

    /// A block in value position must produce `ty` or diverge.
    fn value_block(&self, b: &Block, ty: CTy, what: &str) -> R<()> {
        if b.diverges() {
            return Ok(());
        }
        match &b.value {
            Some(v) => self.same(v.ty, ty, what),
            None => self.same(Types::UNIT, ty, what),
        }
    }

    pub(super) fn stmt_here(&self, s: &Stmt) -> R<()> {
        match &s.kind {
            StmtKind::Let(l, e) => {
                let lt = self.local_ty(*l)?;
                if self.lets.get(l.0 as usize).is_some_and(Option::is_some) || self.visible[l.0 as usize] {
                    self.closure_local(*l, "defined again")?;
                }
                if let ExprKind::Unset = e.kind {
                    self.unset(*l, lt)?;
                }
                self.same(e.ty, lt, "let")
            }
            StmtKind::Assign(p, e) => {
                let pt = self.place_ty(p)?;
                if let Place::Field(b, i) = p {
                    self.below(self.place_ty(b)?, *i, e)?;
                }
                self.same(e.ty, pt, "assignment")
            }
            // The place an alias written through names is written (V-05, V-21, V-28).
            StmtKind::Alias(l, p) => {
                self.closure_local(p.root(), "named by an alias")?;
                if self.alias_kind(*l) == Some(true) {
                    self.writable(p.root())?;
                }
                self.same(self.place_ty(p)?, self.local_ty(*l)?, "alias")?;
                self.unbounded(Unbounded::Alias(*l, p), "an alias written through names")
            }
            StmtKind::Expr(_) => Ok(()),
            StmtKind::If(c, ..) => self.same(c.ty, Types::BOOL, "if condition"),
            StmtKind::While(c, _) => self.same(c.ty, Types::BOOL, "while condition"),
            StmtKind::ForRange { local: l, lo, hi, .. } => {
                let lt = lo.ty;
                if !self.tys_of(lt)?.is_int(lt) {
                    return Err(self.err(Rule::V01, "for range bounds must be integers"));
                }
                self.same(lt, hi.ty, "for range bounds")?;
                let vt = self.local_ty(*l)?;
                self.same(lt, vt, "for variable")
            }
            // V-07: of a loop around, found where it leaves (`V::target`).
            StmtKind::Break(_) | StmtKind::Continue(_) => Ok(()),
            // At the end of an arm of an `Exits` (`V::end`), so in no loop of it.
            StmtKind::Leave(_) => match self.end {
                true => Ok(()),
                false => Err(self.err(Rule::V07, "a `Leave` not at the end of an arm of an `Exits`")),
            },
            StmtKind::Drop { place, via, .. } => {
                // V-06: a drop frees (`Alloc`, §12.2), which an rt function does not.
                if self.f.is_some_and(|f| f.rt) {
                    return Err(self.err(Rule::V06, "rt function drops a value"));
                }
                self.dropped(self.place_ty(place)?, *via)
            }
            StmtKind::Return(e) => {
                let ret = self.f.map_or(Types::UNIT, |f| f.ret);
                match e {
                    Some(e) => self.same(e.ty, ret, "return"),
                    None => self.same(Types::UNIT, ret, "return without a value"),
                }
            }
        }
    }

    /// V-27: an `Unset` defines a local of a value of a Copy type (so of
    /// no field below a length: no state is Copy, V-26) in a function
    /// lowering makes (`V::made`).
    fn unset(&self, l: LocalId, t: CTy) -> R<()> {
        let value = self.f.is_some_and(|f| f.locals[l.0 as usize].kind == LocalKind::Value);
        match self.made && value && self.m.facts(t).copy {
            true => Ok(()),
            false => Err(self.err(
                Rule::V27,
                format!("an `Unset` of the local {}, not of a value of a Copy type of a function lowering makes", l.0),
            )),
        }
    }

    /// V-12: the kind of drop of `t` is not `None`; of `Parts`, `via` is a
    /// function lowering made to drop a `t` (no declaration, one `move`
    /// parameter of `t`, of `()`), of another kind none.
    fn dropped(&self, t: CTy, via: Option<FnId>) -> R<()> {
        let name = crate::dump::type_name(self.m, t);
        let bad = match (self.m.facts(t).drop, via) {
            (DropKind::None, _) => "of no kind of drop",
            (DropKind::Parts, None) => "of parts, with no `__drop`",
            (DropKind::Parts, Some(f)) => {
                let g = self.callee(f)?;
                let one = matches!(&g.params[..], [p] if p.mode == Mode::Move && p.ty == t);
                match g.decl.is_none() && one && g.ret == Types::UNIT {
                    true => return Ok(()),
                    false => "of parts, by a function that drops no value of it",
                }
            }
            (DropKind::Free | DropKind::RefCount | DropKind::User, Some(_)) => "of a leaf, with a `__drop`",
            (DropKind::Free | DropKind::RefCount | DropKind::User, None) => return Ok(()),
        };
        Err(self.err(Rule::V12, format!("a drop of `{name}`, {bad}")))
    }

    /// Of the root first: a local outside a function is its own error.
    fn place_ty(&self, p: &Place) -> R<CTy> {
        self.local_ty(p.root())?;
        self.of(self.parts().place(self.f.map_or(&[], |f| &f.locals), p))
    }

    pub(super) fn place_here(&self, p: &Place, role: PlaceRole) -> R<()> {
        match (p, role) {
            // The root of a place written: seen (an assignment defines no local) and writable.
            (Place::Local(l), PlaceRole::Write) => {
                self.read_local(*l, "written")?;
                self.writable(*l)
            }
            (Place::Local(l), PlaceRole::RefOf) => {
                self.read_local(*l, "addressed")?;
                self.writable(*l)
            }
            (Place::Local(l), PlaceRole::Alias) => self.read_local(*l, "named by an alias").map(|_| ()),
            (Place::Local(l), PlaceRole::Move) => self.read_local(*l, "moved").map(|_| ()),
            (Place::Local(l), PlaceRole::Dup) => self.read_local(*l, "copied").map(|_| ()),
            (Place::Local(l), PlaceRole::Drop) => self.read_local(*l, "dropped").map(|_| ()),
            // A `Pick` is of V-35.
            (Place::Field(..) | Place::Payload(..) | Place::Pick { .. }, _) => Ok(()),
            (Place::Index(b, i, _, bounds), _) => {
                if *bounds == Bounds::Known {
                    self.known(i, self.place_ty(b)?, Base::Place(b))?;
                }
                self.same(i.ty, Types::U32, "index")
            }
        }
    }

    /// The call of `g` by its name, of type `ty` (V-01, V-06, V-37), of a
    /// function of no environment (V-32).
    fn call(&self, g: FnId, args: &[Arg], ty: CTy) -> R<()> {
        let callee = self.callee(g)?;
        if callee.env != 0 {
            return Err(self.err(Rule::V32, format!("a call by name of `{}`, of an environment", callee.name)));
        }
        if self.f.is_some_and(|f| f.rt) && !callee.rt {
            return Err(self.err(Rule::V06, format!("rt function calls non-rt `{}`", callee.name)));
        }
        let params: Vec<(Mode, CTy)> = callee.params.iter().map(|p| (p.mode, p.ty)).collect();
        self.args(args, &params)?;
        self.same(callee.ret, ty, "call result")?;
        // V-37: of a parameter of a record, the argument is proved of it.
        if let Some((_, p)) = args.iter().zip(&callee.params).find(|(a, p)| !self.env.given(g, p.local, &a.expr)) {
            let msg =
                format!("an argument of the parameter {} of `{}` not proved of its record", p.local.0, callee.name);
            return Err(self.err(Rule::V37, msg));
        }
        Ok(())
    }

    fn args(&self, args: &[Arg], params: &[(Mode, CTy)]) -> R<()> {
        if args.len() != params.len() {
            return Err(self.err(Rule::V01, format!("call with {} argument(s), expected {}", args.len(), params.len())));
        }
        for (a, (m, pt)) in args.iter().zip(params) {
            if a.mode != *m {
                return Err(self.err(Rule::V01, "argument mode does not match the parameter"));
            }
            if self.m.passes(a.mode, *pt) != a.mode {
                return Err(self.err(Rule::V12, "a `move` argument of a type Core borrows"));
            }
            self.same(a.expr.ty, *pt, "argument")?;
            if a.mode == Mode::Inout && !written_places(&a.expr, &mut |_| {}) {
                return Err(self.err(Rule::V05, "inout argument is not a place"));
            }
        }
        Ok(())
    }

    pub(super) fn expr_here(&self, e: &Expr) -> R<()> {
        let (ty, tys) = (e.ty, self.tys_of(e.ty)?);
        match &e.kind {
            ExprKind::Lit(l) => {
                let ok = match l {
                    Lit::Int(_) => tys.is_int(ty),
                    Lit::F32(_) => ty == Types::float(FloatKind::F32),
                    Lit::F64(_) => ty == Types::float(FloatKind::F64),
                    Lit::Bool(_) => ty == Types::BOOL,
                    Lit::Char(_) => ty == Types::CHAR,
                    Lit::Unit => ty == Types::UNIT,
                };
                if !ok {
                    return Err(self.err(Rule::V01, "literal type mismatch"));
                }
                if let (Lit::Int(v), TyKind::Int(k)) = (l, tys.kind(ty))
                    && !k.in_range(*v)
                {
                    return Err(self.err(Rule::V01, format!("literal {v} out of range for {}", k.name())));
                }
            }
            ExprKind::Local(l) => {
                let t = self.read_local(*l, "read")?;
                self.same(t, ty, "local")?;
            }
            ExprKind::Const(c) | ExprKind::ConstOnPath(c) => {
                let def = self.const_(*c)?;
                if matches!(e.kind, ExprKind::ConstOnPath(_)) && def.outcome().is_some() {
                    return Err(self.err(Rule::V20, "ConstOnPath after evaluation"));
                }
                let ct = def.ty;
                self.same(ct, ty, "const")?;
            }
            // Checked before its children (V-36, `build.rs`).
            ExprKind::Build { .. } => {}
            ExprKind::Unset if self.init => {}
            ExprKind::Unset => return Err(self.err(Rule::V27, "an `Unset` not the initializer of a `Let`")),
            ExprKind::Unary(op, x) => {
                self.same(x.ty, ty, "unary operand")?;
                match op {
                    UnOp::Neg => {
                        let ok = matches!(tys.kind(ty), TyKind::Int(k) if k.signed()) || tys.is_float(ty);
                        if !ok {
                            return Err(self.err(Rule::V01, "`-` on a non-signed type"));
                        }
                    }
                    UnOp::Not => {
                        if !(ty == Types::BOOL || tys.is_int(ty)) {
                            return Err(self.err(Rule::V01, "`!` on a non-Bool, non-integer type"));
                        }
                    }
                }
            }
            ExprKind::Binary { op, overflow, lhs, rhs } => {
                let (lt, rt) = (lhs.ty, rhs.ty);
                self.same(lt, ty, "binary lhs")?;
                if matches!(op, BinOp::Shl | BinOp::Shr) {
                    self.same(rt, Types::U32, "shift amount")?;
                } else {
                    self.same(rt, ty, "binary rhs")?;
                }
                let bitwise = matches!(op, BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr);
                if bitwise && !tys.is_int(ty) {
                    return Err(self.err(Rule::V01, "bitwise operator on a non-integer"));
                }
                if !tys.is_int(ty) && !tys.is_float(ty) {
                    return Err(self.err(Rule::V01, "arithmetic on a non-numeric type"));
                }
                if tys.is_float(ty) && *overflow != Overflow::Checked {
                    return Err(self.err(Rule::V01, "overflow mode on a float operation"));
                }
                if *overflow == Overflow::Known && !self.env.fits(e) {
                    return Err(self.err(Rule::V41, "a sum known not to overflow and not proved so"));
                }
            }
            ExprKind::Cmp { op, lhs, rhs } => {
                let lt = lhs.ty;
                self.same(lt, rhs.ty, "comparison operands")?;
                // `()` is compared by the lowering (`lower::eq::compare`).
                if !self.tys_of(lt)?.is_scalar(lt) {
                    return Err(self.err(Rule::V01, "comparison of non-scalar values (use a generated eq function)"));
                }
                if lt == Types::BOOL && !matches!(op, CmpOp::Eq | CmpOp::Ne) {
                    return Err(self.err(Rule::V01, "ordering on Bool"));
                }
                self.same(ty, Types::BOOL, "comparison result")?;
            }
            ExprKind::Logic { lhs, rhs, .. } => {
                self.same(lhs.ty, Types::BOOL, "logic lhs")?;
                self.same(rhs.ty, Types::BOOL, "logic rhs")?;
                self.same(ty, Types::BOOL, "logic result")?;
            }
            // The widenings of §3.3, as sema judges them.
            ExprKind::Cast(x) => {
                if !widens(scalar(self.kind(x.ty)?), scalar(tys.kind(ty))) {
                    let name = |t| crate::dump::type_name(self.m, t);
                    return Err(self.err(Rule::V03, format!("`{}` as `{}` is no widening", name(x.ty), name(ty))));
                }
            }
            ExprKind::Call { callee: Callee::Fn(g), args } => self.call(*g, args, ty)?,
            // V-01: of the signature of the type of the value; V-06 and V-37 do not look.
            ExprKind::Call { callee: Callee::Value(x), args } => {
                let s = self.called(x)?;
                self.args(args, &s.params.iter().map(|&(m, t)| (self.m.passes(m, t), t)).collect::<Vec<_>>())?;
                self.same(s.ret, ty, "call result")?;
            }
            ExprKind::Prim { prim, args } => {
                for a in args {
                    if a.mode == Mode::Inout && !written_places(&a.expr, &mut |_| {}) {
                        return Err(self.err(Rule::V05, "inout primitive argument is not a place"));
                    }
                }
                if self.f.is_some_and(|f| f.rt) && !prim.rt() {
                    return Err(
                        self.err(Rule::V06, format!("rt function calls the non-rt primitive `{}`", prim.name()))
                    );
                }
                self.prim_sig(prim, args, ty)?;
            }
            ExprKind::Field { base, index } => {
                let ft = self.of(self.parts().field(base.ty, *index))?;
                self.same(ft, ty, "field")?;
            }
            ExprKind::Index { base, index, bounds } => {
                if *bounds == Bounds::Known {
                    self.known(index, base.ty, Base::Expr(base))?;
                }
                self.same(index.ty, Types::U32, "index")?;
                let et = self.of(self.parts().elem(base.ty))?;
                self.same(et, ty, "element")?;
            }
            ExprKind::FnRef(g) => self.fn_ref(*g, ty)?,
            ExprKind::Closure { fn_, caps } => self.closure(*fn_, caps, ty)?,
            ExprKind::AsClosure(x) => self.as_closure(x, ty)?,
            ExprKind::SpanOf(x) => {
                if x.as_place().is_none() && !x.const_chain() {
                    return Err(self.err(Rule::V01, "span of a non-place"));
                }
                let et = match self.kind(x.ty)? {
                    TyKind::Array(e, _) | TyKind::Buf(e) => *e,
                    _ => return Err(self.err(Rule::V01, "span of a non-array / non-Buf")),
                };
                self.is(&TyKind::Span(et), ty, "span")?;
            }
            ExprKind::Struct { ty: id, fields } => {
                let defs = match &self.ty(*id)?.kind {
                    TypeDefKind::Struct { fields } => fields,
                    TypeDefKind::Opaque | TypeDefKind::Event { .. } => {
                        return Err(self.err(Rule::V20, "struct literal of an opaque type"));
                    }
                    TypeDefKind::Enum { .. } => return Err(self.err(Rule::V01, "struct literal of a non-struct")),
                };
                if defs.len() != fields.len() {
                    return Err(self.err(Rule::V01, "struct literal field count"));
                }
                // Each field once, in any order (the order of evaluation).
                let mut seen = vec![false; defs.len()];
                for (k, f) in fields {
                    let Some((_, dt)) = defs.get(*k as usize) else {
                        return Err(self.err(Rule::V20, format!("struct literal field {k} out of range")));
                    };
                    if std::mem::replace(&mut seen[*k as usize], true) {
                        return Err(self.err(Rule::V01, format!("struct literal field {k} given twice")));
                    }
                    self.same(f.ty, *dt, "struct field")?;
                }
                self.is(&TyKind::Struct(*id), ty, "struct literal")?;
                for (k, f) in fields {
                    self.below(ty, *k, f)?;
                }
            }
            ExprKind::Event { input, fields } => {
                let TyKind::Struct(id) = tys.kind(ty) else {
                    return Err(self.err(Rule::V01, "event of a non-struct type"));
                };
                let TypeDefKind::Event { inputs } = &self.ty(*id)?.kind else {
                    return Err(self.err(Rule::V01, "event of a non-event type"));
                };
                let (_, value) =
                    inputs.get(*input as usize).ok_or_else(|| self.err(Rule::V20, "event input out of range"))?;
                self.same(fields[0].ty, Types::U32, "event position")?;
                self.same(fields[1].ty, *value, "event value")?;
            }
            ExprKind::Variant { ty: id, tag, fields } => {
                let TypeDefKind::Enum { variants } = &self.ty(*id)?.kind else {
                    return Err(self.err(Rule::V01, "variant of a non-enum"));
                };
                let (_, defs) =
                    variants.get(*tag as usize).ok_or_else(|| self.err(Rule::V20, "variant tag out of range"))?;
                if defs.len() != fields.len() {
                    return Err(self.err(Rule::V01, "variant field count"));
                }
                for (f, dt) in fields.iter().zip(defs) {
                    self.same(f.ty, *dt, "variant field")?;
                }
                self.is(&TyKind::Enum(*id), ty, "variant")?;
            }
            ExprKind::Array(es) => {
                let TyKind::Array(et, n) = tys.kind(ty) else {
                    return Err(self.err(Rule::V01, "array literal of a non-array type"));
                };
                if *n as usize != es.len() {
                    return Err(self.err(Rule::V01, "array literal length"));
                }
                for x in es {
                    self.same(x.ty, *et, "array element")?;
                }
            }
            ExprKind::Repeat { elem, n } => {
                let TyKind::Array(et, m) = tys.kind(ty) else {
                    return Err(self.err(Rule::V01, "repeat of a non-array type"));
                };
                if m != n {
                    return Err(self.err(Rule::V01, "repeat length"));
                }
                self.same(elem.ty, *et, "repeat element")?;
            }
            ExprKind::Tuple(es) => {
                let TyKind::Tuple(ts) = tys.kind(ty) else {
                    if es.is_empty() && ty == Types::UNIT {
                        return Ok(());
                    }
                    return Err(self.err(Rule::V01, "tuple literal of a non-tuple type"));
                };
                if ts.len() != es.len() {
                    return Err(self.err(Rule::V01, "tuple literal length"));
                }
                for (x, t) in es.iter().zip(ts) {
                    self.same(x.ty, *t, "tuple element")?;
                }
            }
            ExprKind::EventRead(x, part) => {
                let bad = || self.err(Rule::V01, "invalid event read");
                let TyKind::Struct(id) = *self.kind(x.ty)? else { return Err(bad()) };
                let TypeDefKind::Event { inputs } = &self.ty(id)?.kind else { return Err(bad()) };
                let t = match part {
                    EventPart::Input | EventPart::Pos => Types::U32,
                    EventPart::Value(i) => inputs.get(*i as usize).ok_or_else(bad)?.1,
                };
                self.same(t, ty, "event read")?;
            }
            ExprKind::Tag(x) => {
                let TyKind::Enum(id) = *self.kind(x.ty)? else { return Err(self.err(Rule::V01, "tag of a non-enum")) };
                let n = self.variants(id)?.len();
                self.same(Types::int(crate::layout::tag_kind(n)), ty, "tag")?;
            }
            ExprKind::Payload { base, tag, index } => {
                let TyKind::Enum(id) = *self.kind(base.ty)? else {
                    return Err(self.err(Rule::V01, "payload of a non-enum"));
                };
                let variants = self.variants(id)?;
                let (_, defs) =
                    variants.get(*tag as usize).ok_or_else(|| self.err(Rule::V20, "payload tag out of range"))?;
                let ft = defs.get(*index as usize).ok_or_else(|| self.err(Rule::V20, "payload index out of range"))?;
                self.same(*ft, ty, "payload")?;
            }
            ExprKind::IfExpr { cond, then, else_ } => {
                self.same(cond.ty, Types::BOOL, "if condition")?;
                self.value_block(then, ty, "if branch")?;
                self.value_block(else_, ty, "else branch")?;
            }
            ExprKind::Switch { scrutinee, arms, default } => {
                let TyKind::Enum(id) = *self.kind(scrutinee.ty)? else {
                    return Err(self.err(Rule::V01, "switch on a non-enum"));
                };
                let n = self.variants(id)?.len();
                let mut seen = vec![false; n];
                for (tag, b) in arms {
                    if *tag as usize >= n || seen[*tag as usize] {
                        return Err(self.err(Rule::V08, "switch arm tag out of range or duplicated"));
                    }
                    seen[*tag as usize] = true;
                    self.value_block(b, ty, "switch arm")?;
                }
                match default {
                    Some(b) => self.value_block(b, ty, "switch default")?,
                    None => {
                        if seen.iter().any(|s| !s) {
                            return Err(self.err(Rule::V08, "switch does not cover every variant"));
                        }
                    }
                }
            }
            ExprKind::Block(b) => self.value_block(b, ty, "block")?,
            // V-34: one arm or more; each `Leave` of it of a value of its
            // type, of none of `()` (no path falls through: `scope.rs`).
            ExprKind::Exits { arms } => {
                if arms.is_empty() {
                    return Err(self.err(Rule::V34, "an `Exits` of no arm"));
                }
                let mut bad = None;
                crate::walk::leaving(arms, &mut |b| {
                    bad = bad.or(match (crate::walk::left(b), ty == Types::UNIT) {
                        (None, true) => None,
                        (Some(v), false) if v.ty == ty => None,
                        (Some(_), true) => Some("a `Leave` of a value, of an `Exits` of `()`"),
                        (None, false) => Some("a `Leave` of no value, of an `Exits` of a value"),
                        (Some(_), false) => Some("a `Leave` of a value of another type than its `Exits`"),
                    })
                });
                if let Some(m) = bad {
                    return Err(self.err(Rule::V34, m));
                }
            }
            ExprKind::RefOf(p) => {
                let TyKind::Ref(id) = self.kind(ty)? else {
                    return Err(self.err(Rule::V01, "a `ref` of non-pointer type"));
                };
                self.is(&TyKind::Struct(*id), self.place_ty(p)?, "ref")?;
            }
            // V-12: what a `Move` takes is not Copy, what a `Dup` copies is
            // of a `RefCount` type.
            ExprKind::Move(p) | ExprKind::Dup(p) => {
                let (pt, take) = (self.place_ty(p)?, matches!(e.kind, ExprKind::Move(_)));
                self.same(pt, ty, if take { "move" } else { "dup" })?;
                let facts = self.m.facts(pt);
                let bad = match take {
                    true => facts.copy.then_some(("a `move`", "which is Copy")),
                    false => (facts.drop != DropKind::RefCount).then_some(("a `dup`", "of no `RefCount` type")),
                };
                if let Some((what, why)) = bad {
                    let name = crate::dump::type_name(self.m, pt);
                    return Err(self.err(Rule::V12, format!("{what} of `{name}`, {why}")));
                }
            }
            ExprKind::Panic { msg: id, origin, shown } => {
                if id.0 as usize >= self.m.messages.len() {
                    return Err(self.err(Rule::V20, "panic message out of range"));
                }
                // The values a failed `assert` shows, read again after the
                // comparison (S-1261).
                if !matches!((shown.len(), origin), (0, _) | (2, PanicOrigin::Assert)) {
                    return Err(self
                        .err(Rule::V23, format!("a panic of `{}` that shows {} values", origin.kind(), shown.len())));
                }
                if shown.iter().any(|x| !crate::effects::repeatable(x, tys)) {
                    return Err(self.err(Rule::V23, "a value shown that may not be evaluated again"));
                }
            }
        }
        Ok(())
    }
}
