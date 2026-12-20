//! The primitives, and the spans they take.

use super::*;

impl<'a, 'm> FnEmitter<'a, 'm> {
    /// The `(Bool, T)` of `narrow_parts` or `add_parts` (and the others), of
    /// the type `ty`: `call` of the out-parameter is the runtime's function,
    /// which says whether the result is defined and writes it only then, so
    /// nothing undefined is computed (R-10) and the result is 0 when not.
    fn parts(&mut self, ty: CTy, k: IntKind, call: impl FnOnce(&str) -> String) -> String {
        let tn = self.cx.names.name(ty);
        let (r, rc) = self.temp(Types::int(k));
        let (ok, okc) = self.temp(Types::BOOL);
        self.line(&format!("{rc} {r} = 0;"));
        self.line(&format!("{okc} {ok} = {};", call(&r)));
        format!("(({tn}){{ .f0 = {ok}, .f1 = {r} }})")
    }

    pub(super) fn prim(&mut self, prim: &Prim, args: &[onsa_core::Arg], e: &Expr) -> R<String> {
        let loc = self.loc(e.span);
        let refs: Vec<&Expr> = args.iter().map(|a| &a.expr).collect();
        match prim {
            Prim::Math(f, k) => {
                let vs = self.operands(&refs)?;
                let name = if self.cx.opts.test_soft && !f.is_exact() {
                    let (name, signature) = crate::test_unit::soft_signature(*f, *k);
                    self.line(&format!("extern {signature};"));
                    name
                } else {
                    math_name(*f, *k)
                };
                Ok(format!("{name}({})", vs.join(", ")))
            }
            Prim::IntAbs(k) => {
                let vs = self.operands(&refs)?;
                Ok(format!("onsa__abs_{}({}, {loc})", int_tag(*k), vs[0]))
            }
            Prim::IntMin(k) => {
                let vs = self.operands(&refs)?;
                Ok(format!("onsa__min_{}({}, {})", int_tag(*k), vs[0], vs[1]))
            }
            Prim::IntMax(k) => {
                let vs = self.operands(&refs)?;
                Ok(format!("onsa__max_{}({}, {})", int_tag(*k), vs[0], vs[1]))
            }
            Prim::NarrowParts { from, to } => {
                // The range check is the runtime's (ONSA__DEFINE_NARROW): no comparison
                // that the types decide, none of a signed and an unsigned value (R-11, R-145).
                let vs = self.operands(&refs)?;
                let (f, t) = (int_tag(*from), int_tag(*to));
                Ok(self.parts(e.ty, *to, |r| format!("onsa__narrow_{f}_{t}({}, &{r})", vs[0])))
            }
            Prim::IntToFloat { .. } | Prim::FloatToFloat { .. } => {
                let vs = self.operands(&refs)?;
                Ok(self.cast(refs[0].ty, e.ty, &vs[0]))
            }
            Prim::TruncToInt { from, to, sat } => {
                let vs = self.operands(&refs)?;
                let (f, t) = (float_tag(*from), int_tag(*to));
                Ok(if *sat {
                    format!("onsa__trunc_sat_{t}_{f}({})", vs[0])
                } else {
                    format!("onsa__trunc_{t}_{f}({}, {loc})", vs[0])
                })
            }
            Prim::ToBits(k) => {
                let vs = self.operands(&refs)?;
                Ok(format!("onsa__bits_{}({})", float_tag(*k), vs[0]))
            }
            Prim::FromBits(k) => {
                let vs = self.operands(&refs)?;
                Ok(format!("onsa__from_bits_{}({})", float_tag(*k), vs[0]))
            }
            Prim::Parts(op, k) => {
                let vs = self.operands(&refs)?;
                let t = int_tag(*k);
                Ok(self.parts(e.ty, *k, |r| format!("onsa__c{}_{t}({}, {}, &{r})", op.name(), vs[0], vs[1])))
            }
            Prim::DivEuclid(k) => {
                let vs = self.operands(&refs)?;
                Ok(format!("onsa__div_euclid_{}({}, {}, {loc})", int_tag(*k), vs[0], vs[1]))
            }
            Prim::RemEuclid(k) => {
                let vs = self.operands(&refs)?;
                Ok(format!("onsa__rem_euclid_{}({}, {}, {loc})", int_tag(*k), vs[0], vs[1]))
            }
            Prim::IsNan(_) | Prim::IsFinite(_) => Err(internal("a primitive of `bare` past it")),
            Prim::Len => match self.kind(args[0].expr.ty) {
                TyKind::Span(_) => Ok(format!("{}.len", self.expr(&args[0].expr)?)),
                // Of an array, its length: the argument is not evaluated, so it may do nothing.
                TyKind::Array(_, n) if onsa_core::effects::pure(&args[0].expr, &self.cx.m.tys) => {
                    Ok(format!("UINT32_C({n})"))
                }
                TyKind::Array(..) => onsa_diag::internal::bug(
                    Some(args[0].expr.span),
                    "internal C backend error: the length of an array of an expression that does something",
                ),
                _ => Err(internal("unexpected sequence type after the C unit check")),
            },
            Prim::Slice => {
                let s = self.span_arg(&args[0].expr)?;
                let vs = self.operands(&refs[1..])?;
                let tag = self.span_tag(args[0].expr.ty)?;
                Ok(format!("onsa__slice_{tag}({s}, {}, {}, {loc})", vs[0], vs[1]))
            }
            Prim::Fill => {
                let s = self.span_arg(&args[0].expr)?;
                let vs = self.operands(&refs[1..])?;
                let tag = self.span_tag(args[0].expr.ty)?;
                self.line(&format!("onsa__fill_{tag}({s}, {});", vs[0]));
                Ok("((onsa__unit){0})".into())
            }
            Prim::AddFrom | Prim::CopyFrom => {
                let d = self.span_arg(&args[0].expr)?;
                let s = self.span_arg(&args[1].expr)?;
                let tag = self.span_tag(args[0].expr.ty)?;
                let f = if matches!(prim, Prim::AddFrom) { "add_from" } else { "copy_from" };
                self.line(&format!("onsa__{f}_{tag}({d}, {s}, {loc});"));
                Ok("((onsa__unit){0})".into())
            }
            // `crate::prims::check` stops the unit before it is generated.
            Prim::BufFilled
            | Prim::BufZeroed
            | Prim::StrLen
            | Prim::AssertNear
            | Prim::Check
            | Prim::Gen(_)
            | Prim::BytesDefault => Err(internal(&format!("the primitive `{}` C does not provide", prim.name()))),
        }
    }

    /// A span-typed argument as a C value (lowering made an array argument
    /// the `SpanOf` of its place), read as a value.
    fn span_arg(&mut self, e: &Expr) -> R<String> {
        match self.kind(e.ty) {
            TyKind::Span(_) => self.expr(e),
            _ => Err(internal("unexpected sequence type after the C unit check")),
        }
    }

    /// The `Span` `span` of the whole of the C array `arr` of `n` elements
    /// `el`. The pointer is cast to the element's type: the array of a
    /// borrowed parameter or of a `const` is `const`, and a `Span` the types
    /// stage lets write is of none of them (R-431).
    pub(super) fn array_span(&mut self, arr: &str, span: CTy, el: CTy, n: u32) -> String {
        let (tag, et) = (self.cx.names.tag(el), self.cx.names.name(el));
        let _ = self.cx.names.name(span);
        format!("onsa__span_{tag}_of(({et}*){arr}.a, UINT32_C({n}))")
    }

    fn span_tag(&mut self, ty: CTy) -> R<String> {
        match self.kind(ty) {
            TyKind::Span(el) => Ok(self.cx.names.tag(*el)),
            _ => Err(internal("unexpected sequence type after the C unit check")),
        }
    }
}
