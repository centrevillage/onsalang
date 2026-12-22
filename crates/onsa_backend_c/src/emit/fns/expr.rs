//! The expressions, as C expression strings.

use super::text::{ENV, if_, whole};
use super::*;
use onsa_core::effects::steady;

/// Leave room below C11's 63 levels for the enclosing statement, a
/// call (including the closure dispatch), and the last operation (S-183).
const MAX_DEPTH: usize = 32;

impl<'a, 'm> FnEmitter<'a, 'm> {
    // -------------------------------------------------------- expressions

    pub(super) fn expr(&mut self, e: &Expr) -> R<String> {
        Ok(whole(self.condition(e)?))
    }

    /// Under `strict-ftz`, F64 to F32 goes through `ONSA__D2F`; on a software
    /// double it tests for tininess before rounding (§15.5).
    pub(super) fn cast(&mut self, from: CTy, to: CTy, v: &str) -> String {
        if self.cx.opts.fp_ftz && from == Types::float(FloatKind::F64) && to == Types::float(FloatKind::F32) {
            return format!("ONSA__D2F({v})");
        }
        format!("(({}){v})", self.cx.names.name(to))
    }

    /// The text (as for a condition) and its depth as a whole operand.
    fn measured(&mut self, e: &Expr) -> R<((String, bool), usize)> {
        let mut wrapped = false;
        let text = (self.render(e, &mut wrapped)?, wrapped);
        // Count the assembled operand, ignoring quoted file names. Splitting
        // here bounds the number of enclosing operations that see each name.
        let mut level = usize::from(wrapped);
        let mut depth = level;
        let (mut quoted, mut escaped) = (false, false);
        for b in text.0.bytes() {
            match b {
                _ if escaped => escaped = false,
                b'\\' if quoted => escaped = true,
                b'"' => quoted = !quoted,
                b'(' if !quoted => level += 1,
                b')' if !quoted => level -= 1,
                _ => continue,
            }
            depth = depth.max(level);
        }
        Ok((text, depth))
    }

    fn render(&mut self, e: &Expr, wrapped: &mut bool) -> R<String> {
        if let Some((s, wrap)) = self.bare(e)? {
            *wrapped = wrap;
            return Ok(s);
        }
        match &e.kind {
            ExprKind::Lit(l) => Ok(lit(l, self.kind(e.ty), self.cx.opts.fp_ftz)),
            ExprKind::Const(c) => {
                if matches!(self.cx.m.const_(*c).outcome(), Some(onsa_core::Outcome::Skipped)) {
                    // Only in an untaken branch. Keep projections valid C lvalues.
                    let zero = super::super::consts::zero(self.cx, e.ty);
                    return Ok(if zero.starts_with('{') {
                        format!("(({}){zero})", self.cx.names.name(e.ty))
                    } else {
                        zero
                    });
                }
                if let Some(lit) = super::super::consts::inline_literal(self.cx, *c) {
                    return Ok(lit);
                }
                self.cx.consts_named.insert(*c);
                // Resolved after all bodies have named their constants (R-596).
                Ok(format!("\0{}\0", c.0))
            }
            // V-27: of a `Let`, which declares its local alone (`Self::declare`).
            ExprKind::Unset => Err(internal("an `Unset` not the initializer of a `Let`")),
            ExprKind::Unary(op, x) => {
                let v = self.expr(x)?;
                Ok(match (op, self.kind(e.ty)) {
                    (UnOp::Neg, TyKind::Int(k)) => format!("onsa__neg_{}({v}, {})", int_tag(*k), self.loc(e.span)),
                    (UnOp::Neg, TyKind::Float(FloatKind::F32)) => format!("(float)(-{v})"),
                    (UnOp::Neg, _) => format!("(-{v})"),
                    (UnOp::Not, TyKind::Int(k)) => format!("(({})~{v})", crate::names::int_c(*k)),
                    (UnOp::Not, _) => format!("(!{v})"),
                })
            }
            ExprKind::Binary { op, overflow, lhs, rhs } => {
                let ops = self.operands(&[lhs, rhs])?;
                let (a, b) = (&ops[0], &ops[1]);
                let loc = self.loc(e.span);
                Ok(match self.kind(e.ty) {
                    TyKind::Float(k) => {
                        let (sign, name) = match op {
                            BinOp::Add => ("+", "ADD"),
                            BinOp::Sub => ("-", "SUB"),
                            BinOp::Mul => ("*", "MUL"),
                            BinOp::Div => ("/", "DIV"),
                            BinOp::Rem => return Ok(format!("{}({a}, {b})", math_name(MathFn::Fmod, *k))),
                            _ => return Err(internal("bitwise operator on a float")),
                        };
                        match k {
                            FloatKind::F32 => format!("(float)({a} {sign} {b})"),
                            FloatKind::F64 if self.cx.opts.fp_ftz => format!("ONSA__F64_{name}({a}, {b})"),
                            FloatKind::F64 => format!("({a} {sign} {b})"),
                        }
                    }
                    TyKind::Int(k) => {
                        let t = int_tag(*k);
                        let c = crate::names::int_c(*k);
                        let bitwise = |sign: &str| format!("(({c})({a} {sign} {b}))");
                        match (op, overflow) {
                            (BinOp::Add, Overflow::Checked) => format!("onsa__add_{t}({a}, {b}, {loc})"),
                            (BinOp::Sub, Overflow::Checked) => format!("onsa__sub_{t}({a}, {b}, {loc})"),
                            (BinOp::Mul, Overflow::Checked) => format!("onsa__mul_{t}({a}, {b}, {loc})"),
                            // What does not overflow wraps to its value.
                            (BinOp::Add, Overflow::Wrap | Overflow::Known) => format!("onsa__wadd_{t}({a}, {b})"),
                            (BinOp::Sub, Overflow::Wrap | Overflow::Known) => format!("onsa__wsub_{t}({a}, {b})"),
                            (BinOp::Mul, Overflow::Wrap | Overflow::Known) => format!("onsa__wmul_{t}({a}, {b})"),
                            (BinOp::Add, Overflow::Sat) => format!("onsa__sadd_{t}({a}, {b})"),
                            (BinOp::Sub, Overflow::Sat) => format!("onsa__ssub_{t}({a}, {b})"),
                            (BinOp::Mul, Overflow::Sat) => format!("onsa__smul_{t}({a}, {b})"),
                            (BinOp::Div, _) => format!("onsa__div_{t}({a}, {b}, {loc})"),
                            (BinOp::Rem, _) => format!("onsa__rem_{t}({a}, {b}, {loc})"),
                            (BinOp::BitAnd, _) => bitwise("&"),
                            (BinOp::BitOr, _) => bitwise("|"),
                            (BinOp::BitXor, _) => bitwise("^"),
                            (BinOp::Shl, _) => format!("onsa__shl_{t}({a}, {b}, {loc})"),
                            (BinOp::Shr, _) => format!("onsa__shr_{t}({a}, {b}, {loc})"),
                        }
                    }
                    _ => return Err(internal("binary operator on a non-scalar")),
                })
            }
            ExprKind::Local(_) | ExprKind::Cmp { .. } | ExprKind::Logic { .. } => {
                Err(internal("a form of `bare` past it"))
            }
            ExprKind::Cast(x) => {
                let v = self.expr(x)?;
                Ok(self.cast(x.ty, e.ty, &v))
            }
            // A function of the unit, its address.
            ExprKind::FnRef(g) => Ok(self.cx.fn_name(*g).to_string()),
            ExprKind::Closure { fn_, caps } => self.closure(*fn_, caps, e.ty),
            ExprKind::AsClosure(x) => {
                let f = self.expr(x)?;
                Ok(self.pair(e.ty, &f, "NULL"))
            }
            ExprKind::Call { callee, args } => {
                let ret = e.ty;
                if self.sret(callee) {
                    let (t, tn) = self.temp(ret);
                    self.line(&format!("{tn} {t};"));
                    self.assign_into(&t, ret, e)?;
                    return Ok(t);
                }
                // In a tree, a call is a statement before it (A1).
                let call = self.call_value(callee, args, e.span)?;
                if ret == Types::UNIT {
                    self.line(&format!("{call};"));
                    return Ok("((onsa__unit){0})".into());
                }
                let (t, tn) = self.temp(ret);
                self.line(&format!("{tn} {t} = {call};"));
                Ok(t)
            }
            ExprKind::Prim { prim, args } => self.prim(prim, args, e),
            ExprKind::Field { .. } | ExprKind::Payload { .. } | ExprKind::Index { .. } => self.lvalue(e),
            ExprKind::SpanOf(x) => {
                let xs = self.lvalue(x)?;
                match self.kind(x.ty) {
                    TyKind::Array(el, n) => Ok(self.array_span(&xs, e.ty, *el, *n)),
                    TyKind::Span(_) => Ok(xs),
                    _ => Err(internal("span of a non-sequence")),
                }
            }
            ExprKind::Struct { ty, fields } => {
                let tn = self.cx.names.name(e.ty);
                if fields.is_empty() {
                    return Ok(format!("(({tn}){{ .onsa__empty = 0 }})"));
                }
                let refs: Vec<&Expr> = fields.iter().map(|(_, x)| x).collect();
                let vs = self.operands(&refs)?;
                let parts: Vec<String> = fields
                    .iter()
                    .zip(vs)
                    .map(|((k, _), v)| Ok(format!(".{} = {v}", self.cx.field_name(*ty, *k)?)))
                    .collect::<R<_>>()?;
                Ok(format!("(({tn}){{ {} }})", parts.join(", ")))
            }
            ExprKind::Event { input, fields } => {
                let TyKind::Struct(id) = *self.kind(e.ty) else { return Err(internal("event type")) };
                let tn = self.cx.names.name(e.ty);
                let pos = self.expr(&fields[0])?;
                let mut init = format!(".pos = {pos}, .input = {input}");
                let v = self.expr(&fields[1])?;
                if fields[1].ty == Types::UNIT {
                    self.line(&format!("(void){v};"));
                } else {
                    let member = self.cx.names.member(id, *input as usize);
                    init.push_str(&format!(", .v.{member} = {v}"));
                }
                Ok(format!("(({tn}){{ {init} }})"))
            }
            ExprKind::Variant { ty, tag, fields } => {
                let tn = self.cx.names.name(e.ty);
                if fields.is_empty() {
                    return Ok(format!("(({tn}){{ .tag = {tag} }})"));
                }
                let refs: Vec<&Expr> = fields.iter().collect();
                let vs = self.operands(&refs)?;
                let parts: Vec<String> = vs.iter().enumerate().map(|(i, v)| format!(".f{i} = {v}")).collect();
                let vname = self.cx.names.member(*ty, *tag as usize);
                Ok(format!("(({tn}){{ .tag = {tag}, .u = {{ .{vname} = {{ {} }} }} }})", parts.join(", ")))
            }
            ExprKind::Array(xs) => {
                let tn = self.cx.names.name(e.ty);
                let refs: Vec<&Expr> = xs.iter().collect();
                let vs = self.operands(&refs)?;
                Ok(format!("(({tn}){})", consts::array_init(self.cx, e.ty, &vs)))
            }
            // Of more than `REPEAT_INIT_MAX` (8), a loop in a temporary (`build`).
            ExprKind::Repeat { n, .. } if *n > super::build::REPEAT_INIT_MAX => self.named(e),
            ExprKind::Repeat { elem, n } => {
                let tn = self.cx.names.name(e.ty);
                let v = self.once(elem)?;
                // The element of none is evaluated, as in the interpreter,
                // and not read (no unused temporary, R-432).
                if *n == 0 {
                    self.line(&format!("(void){v};"));
                }
                Ok(format!("(({tn}){})", consts::array_init(self.cx, e.ty, &vec![v; *n as usize])))
            }
            ExprKind::Tuple(xs) => {
                let tn = self.cx.names.name(e.ty);
                if xs.is_empty() {
                    return Ok("((onsa__unit){0})".into());
                }
                let refs: Vec<&Expr> = xs.iter().collect();
                let vs = self.operands(&refs)?;
                let parts: Vec<String> = vs.iter().enumerate().map(|(i, v)| format!(".f{i} = {v}")).collect();
                Ok(format!("(({tn}){{ {} }})", parts.join(", ")))
            }
            ExprKind::EventRead(x, part) => {
                use onsa_core::EventPart;
                let TyKind::Struct(id) = *self.kind(x.ty) else { return Err(internal("event type")) };
                let base = self.lvalue(x)?;
                Ok(match *part {
                    EventPart::Pos => format!("{base}.pos"),
                    EventPart::Input => format!("{base}.input"),
                    EventPart::Value(_) if e.ty == Types::UNIT => super::super::lit(&Lit::Unit, self.kind(e.ty), false),
                    EventPart::Value(i) => format!("{base}.v.{}", self.cx.names.member(id, i as usize)),
                })
            }
            ExprKind::Tag(x) => {
                let xs = self.lvalue(x)?;
                Ok(format!("{xs}.tag"))
            }
            // A form only stands at a root (V-09): `root_value`, `assign_to`,
            // `expr_stmt`; a block of a value is in no normal form, at a root neither.
            ExprKind::IfExpr { .. }
            | ExprKind::Switch { .. }
            | ExprKind::Exits { .. }
            | ExprKind::Block(_)
            | ExprKind::ConstOnPath(_)
            | ExprKind::Build { .. } => {
                onsa_diag::internal::bug(Some(e.span), "internal C backend error: a form in a tree (V-09)")
            }
            ExprKind::Panic { msg: m, .. } => {
                self.panic_stmt(*m, e.span);
                Ok(self.never_read(e.ty))
            }
            // Its bytes, as a read of the place: a value not Copy reaches C
            // with nothing to drop alone (the state of a flow).
            ExprKind::RefOf(p) => Ok(format!("&{}", self.place(p)?.1)),
            ExprKind::Move(p) => Ok(self.place(p)?.1),
            // Of a `RefCount` type (V-12), which phase 1 does not give C.
            ExprKind::Dup(_) => Err(internal("a `Dup`, of a type phase 1 does not give C")),
        }
    }

    /// The C text of a form [`Self::expr`] writes in parentheses as a whole
    /// (a comparison `(a == b)`, a local through its pointer `(*p)`), with
    /// none, and whether `expr` puts them ([`whole`]); `None` of another form.
    fn bare(&mut self, e: &Expr) -> R<Option<(String, bool)>> {
        let bool_ = matches!(self.kind(e.ty), TyKind::Bool);
        Ok(Some(match &e.kind {
            ExprKind::Local(l) => {
                let c = self.local(*l)?;
                (if c.ptr { format!("*{}", c.name) } else { c.name.clone() }, c.ptr)
            }
            ExprKind::Cmp { op, lhs, rhs } => {
                // One the types decide, left as an operand does something
                // (R-541): its operands evaluated, not compared, so that no
                // C compiler warns (`-Wtype-limits`). A steady one is not
                // written, so a `const` there is not named (R-596).
                if let Some(v) = onsa_core::lower::fold::decided(self.cx.m, *op, lhs, rhs) {
                    let kept = [lhs, rhs].into_iter().filter(|x| !steady(x));
                    let voids = kept.map(|x| Ok(format!("(void)({}), ", self.expr(x)?))).collect::<R<String>>()?;
                    return Ok(Some((format!("({voids}{v})"), false)));
                }
                let ops = self.operands(&[lhs, rhs])?;
                let c = match op {
                    CmpOp::Eq => "==",
                    CmpOp::Ne => "!=",
                    CmpOp::Lt => "<",
                    CmpOp::Le => "<=",
                    CmpOp::Gt => ">",
                    CmpOp::Ge => ">=",
                };
                (format!("{} {c} {}", ops[0], ops[1]), true)
            }
            ExprKind::Logic { op, lhs, rhs } => {
                let a = self.expr(lhs)?;
                let mark = self.out.len();
                let saved = self.indent;
                self.indent += 1;
                let b = self.expr(rhs)?;
                let rhs_stmts = self.out.split_off(mark);
                self.indent = saved;
                let c = match op {
                    LogicOp::And => "&&",
                    LogicOp::Or => "||",
                };
                if rhs_stmts.is_empty() {
                    return Ok(Some((format!("{a} {c} {b}"), true)));
                }
                // Short-circuit with statements on the right-hand side.
                let (t, _) = self.temp(Types::BOOL);
                self.line(&format!("bool {t} = {a};"));
                let test = if matches!(op, LogicOp::And) { t.clone() } else { format!("!{t}") };
                self.open(&format!("{} {{", if_(&test)));
                self.out.push_str(&rhs_stmts);
                self.line(&format!("{t} = {b};"));
                self.close("}");
                (t, false)
            }
            ExprKind::Unary(UnOp::Not, x) if bool_ => (format!("!{}", self.expr(x)?), true),
            ExprKind::Binary { op, lhs, rhs, .. } if bool_ => {
                let ops = self.operands(&[lhs, rhs])?;
                let c = match op {
                    BinOp::BitAnd => "&",
                    BinOp::BitOr => "|",
                    BinOp::BitXor => "^",
                    _ => return Err(internal("arithmetic on Bool")),
                };
                (format!("(bool)({} {c} {})", ops[0], ops[1]), true)
            }
            ExprKind::Prim { prim: p @ (Prim::IsNan(_) | Prim::IsFinite(_)), args } => {
                let f = if matches!(p, Prim::IsNan(_)) { "isnan" } else { "isfinite" };
                let v = self.expr(&args[0].expr)?;
                (format!("(bool){f}({v})"), true)
            }
            _ => return Ok(None),
        }))
    }

    /// A closure of `g`, of the type `ty`: each capture in a field of an
    /// environment of its own in the frame (as a call passes it, by its
    /// address or its value), which lives as long as the value does (made
    /// and read in one statement, or in the temporary of V-32 (3)).
    fn closure(&mut self, g: FnId, caps: &[Expr], ty: CTy) -> R<String> {
        let params = env_split(self.cx.m.fn_(g)).1;
        let region = self.region(g);
        for (i, (c, p)) in caps.iter().zip(params).enumerate() {
            let v = self.passed(p.mode, p.ty, c, Mode::Borrow)?;
            self.line(&format!("{region}.c{i} = {v};"));
        }
        let f = self.cx.fn_name(g).to_string();
        Ok(self.pair(ty, &f, &format!("&{region}")))
    }

    /// A new environment of `g` ([`env_def`]), declared at the head of the
    /// function, and its name, of its number as a temporary's is ([`ENV`]).
    fn region(&mut self, g: FnId) -> String {
        self.regions.1 += 1;
        let name = format!("{ENV}{}", self.regions.1);
        let _ = writeln!(self.regions.0, "  struct {} {name};", env_tag(g));
        name
    }

    /// The pair of the type `ty` of the function `f` and the environment
    /// `env` (`NULL` of none), as [`type_def`] defines it.
    fn pair(&mut self, ty: CTy, f: &str, env: &str) -> String {
        let tn = self.cx.names.name(ty);
        format!("(({tn}){{ .f = (void (*)(void)){f}, .env = {env} }})")
    }

    /// The C text of the condition `e` of an `if` or a `while`, with no
    /// parentheses around the whole of it (`if ((a == b))` is clang's
    /// `-Wparentheses-equality`, R-142), and whether `expr` puts them.
    pub(super) fn condition(&mut self, e: &Expr) -> R<(String, bool)> {
        let (text, depth) = self.measured(e)?;
        if depth <= MAX_DEPTH {
            return Ok(text);
        }
        let (t, tn) = self.temp(e.ty);
        self.line(&format!("const {tn} {t} = {};", whole(text)));
        Ok((t, false))
    }
}
