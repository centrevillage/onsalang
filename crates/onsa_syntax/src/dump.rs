//! Compact S-expression printer of the AST, for tests and `onsa dump --ast`
//! ([`dump`]), and for the comparison of `diff --ast` (the other functions,
//! `spec/tools.md` §3.5), which writes a float literal by its value.
//! The AST has no comments, the doc comments neither (D-02).

use std::fmt::Write;

use crate::ast::*;

pub fn dump(ast: &Ast) -> String {
    let mut d = Dumper { ast, out: String::new(), indent: 0, floats: Floats::Text };
    for &item in &ast.root {
        d.item(item);
        d.out.push('\n');
    }
    if ast.unread_impl {
        d.out.push_str("(failed:heading impl)\n");
    }
    d.out
}

/// One item, without a trailing newline: the comparison of `diff --ast` and
/// of the check of `onsa fmt` (`spec/tools.md` §3.5).
pub fn dump_item(ast: &Ast, id: ItemId) -> String {
    let mut d = Dumper::compare(ast);
    d.item(id);
    d.out
}

/// One statement (used by `diff --ast` to locate the first change in a body).
pub fn dump_stmt(ast: &Ast, id: StmtId) -> String {
    let mut d = Dumper::compare(ast);
    d.stmt(id);
    d.out
}

/// One expression.
pub fn dump_expr(ast: &Ast, id: ExprId) -> String {
    let mut d = Dumper::compare(ast);
    d.expr(id);
    d.out
}

/// One type.
pub fn dump_type(ast: &Ast, id: TypeId) -> String {
    let mut d = Dumper::compare(ast);
    d.ty(id);
    d.out
}

/// The type arguments of a heading in their brackets, nothing when there are none.
pub fn dump_type_args(ast: &Ast, args: &[TypeId]) -> String {
    let mut d = Dumper::compare(ast);
    d.type_args(args);
    d.out
}

/// How a dump writes a float literal: its text (`1.0e3`, the dump of the
/// tests and of `onsa dump --ast`), or its exact value, one for every
/// spelling of it (`spec/tools.md` §3.5, [`crate::literal::float_key`]).
/// An integer is written by its value in both.
#[derive(Clone, Copy)]
enum Floats {
    Text,
    Value,
}

struct Dumper<'a> {
    ast: &'a Ast,
    out: String,
    indent: usize,
    floats: Floats,
}

impl<'a> Dumper<'a> {
    /// The dump of the comparison of `diff --ast`.
    fn compare(ast: &'a Ast) -> Self {
        Dumper { ast, out: String::new(), indent: 0, floats: Floats::Value }
    }

    fn line(&mut self) {
        self.out.push('\n');
        for _ in 0..self.indent {
            self.out.push_str("  ");
        }
    }

    fn nested(&mut self, f: impl FnOnce(&mut Self)) {
        self.indent += 1;
        self.line();
        f(self);
        self.indent -= 1;
    }

    fn path(&mut self, p: &Path) {
        let names: Vec<&str> = p.segments.iter().map(|s| s.name.as_str()).collect();
        self.out.push_str(&names.join("."));
    }

    fn vis(&mut self, v: Vis) {
        match v {
            Vis::Default => {}
            Vis::Priv => self.out.push_str("priv "),
            Vis::Pub => self.out.push_str("pub "),
        }
    }

    fn item(&mut self, id: ItemId) {
        let item = self.ast.item(id);
        self.out.push('(');
        match item.failed {
            Some(Failed::Unit) => self.out.push_str("failed:unit "),
            Some(Failed::Body) => self.out.push_str("failed:body "),
            Some(Failed::Heading) => self.out.push_str("failed:heading "),
            None => {}
        }
        for a in &item.attrs {
            self.attr(a);
            self.out.push(' ');
        }
        self.vis(item.vis);
        self.item_kind(&item.kind);
        self.out.push(')');
    }

    /// `: A + B` (§6.4); `: ?` when the list is not known (S-460).
    fn derives(&mut self, d: &Derives) {
        match d {
            Derives::Unknown => self.out.push_str(": ?"),
            Derives::Listed(ps) => {
                for (i, p) in ps.iter().enumerate() {
                    self.out.push_str(if i == 0 { ": " } else { " + " });
                    self.path(p);
                }
            }
        }
    }

    fn attrs(&mut self, attrs: &[Attr]) {
        for a in attrs {
            self.attr(a);
            self.out.push(' ');
        }
    }

    fn attr(&mut self, a: &Attr) {
        let _ = write!(self.out, "@{}", a.name.name);
        if !a.args.is_empty() {
            self.out.push('(');
            for (i, arg) in a.args.iter().enumerate() {
                if i > 0 {
                    self.out.push_str(", ");
                }
                match arg {
                    AttrArg::Named { key, value } => {
                        let _ = write!(self.out, "{}: ", key.name);
                        self.expr(*value);
                    }
                    AttrArg::Path(p) => self.path(p),
                    AttrArg::Str(s) => self.str_lit(s),
                }
            }
            self.out.push(')');
        }
    }

    fn item_kind(&mut self, kind: &ItemKind) {
        match kind {
            ItemKind::Fn(f) => self.fn_decl(f),
            ItemKind::Flow(f) => {
                let _ = write!(self.out, "flow {}", f.name.name);
                self.params(&f.params);
                self.result(f.ret);
                self.port(&f.ret_clock, &f.ret_default);
                self.nested(|d| d.expr(f.body));
            }
            ItemKind::Struct(s) => {
                let _ = write!(self.out, "struct {}", s.name.name);
                self.generics(&s.generics);
                self.derives(&s.derives);
                match s.repr {
                    Repr::Onsa => {}
                    Repr::C => self.out.push_str(" repr(c)"),
                    Repr::Unknown => self.out.push_str(" repr(?)"),
                }
                for f in &s.fields {
                    self.nested(|d| {
                        d.attrs(&f.attrs);
                        d.vis(f.vis);
                        let _ = write!(d.out, "{}: ", f.name.name);
                        d.ty(f.ty);
                        if let Some(default) = f.default {
                            d.out.push(' ');
                            d.item_kind(&d.ast.item(default).kind);
                        }
                    });
                }
            }
            ItemKind::Enum(e) => {
                let _ = write!(self.out, "enum {}", e.name.name);
                self.generics(&e.generics);
                self.derives(&e.derives);
                for v in &e.variants {
                    self.nested(|d| {
                        d.attrs(&v.attrs);
                        d.out.push_str(&v.name.name);
                        if !v.fields.is_empty() {
                            d.out.push('(');
                            d.comma(&v.fields, |d, t| d.ty(*t));
                            d.out.push(')');
                        }
                    });
                }
            }
            ItemKind::TypeAlias { name, ty } => {
                let _ = write!(self.out, "type {} = ", name.name);
                self.ty(*ty);
            }
            ItemKind::OpaqueType { name } => {
                let _ = write!(self.out, "type {}", name.name);
            }
            ItemKind::Trait(t) => {
                let _ = write!(self.out, "trait {}", t.name.name);
                self.generics(&t.generics);
                for (i, p) in t.supers.iter().enumerate() {
                    self.out.push_str(if i == 0 { ": " } else { " + " });
                    self.path(p);
                }
                for &i in &t.items {
                    self.nested(|d| d.item(i));
                }
            }
            ItemKind::Impl(ImplDecl { generics, trait_, trait_args, self_ty, items }) => {
                self.out.push_str("impl");
                self.generics(generics);
                self.out.push(' ');
                if let Some(t) = trait_ {
                    self.path(t);
                    self.type_args(trait_args);
                    self.out.push_str(" for ");
                }
                self.ty(*self_ty);
                for &it in items {
                    self.nested(|d| d.item(it));
                }
            }
            ItemKind::Effect(e) => {
                if e.blocking {
                    self.out.push_str("blocking ");
                }
                let _ = write!(self.out, "effect {}", e.name.name);
                for &i in &e.ops {
                    self.nested(|d| d.item(i));
                }
            }
            ItemKind::Handler(h) => {
                let _ = write!(self.out, "handler {}", h.name.name);
                if !h.params.is_empty() {
                    self.params(&h.params);
                }
                self.out.push_str(": ");
                self.path(&h.effect);
                for &i in &h.items {
                    self.nested(|d| d.item(i));
                }
            }
            ItemKind::FieldDefault { value } => {
                self.out.push_str("= ");
                self.expr(*value);
            }
            ItemKind::Const(c) => {
                let _ = write!(self.out, "const {}: ", c.name.name);
                self.ty(c.ty);
                if let Some(v) = c.value {
                    self.out.push_str(" = ");
                    self.expr(v);
                }
            }
            ItemKind::Use(u) => {
                self.out.push_str("use ");
                self.path(&u.path);
                if let Some(names) = &u.names {
                    let names: Vec<&str> = names.iter().map(|n| n.name.as_str()).collect();
                    let _ = write!(self.out, ".{{{}}}", names.join(", "));
                }
            }
            ItemKind::Extern(e) => {
                self.out.push_str("extern ");
                self.unread_str(&e.abi);
                self.out.push_str(" lib ");
                self.unread_str(&e.lib);
                for &i in &e.items {
                    self.nested(|d| d.item(i));
                }
            }
            ItemKind::Target(inner) => {
                self.out.push_str("target ");
                self.item_kind(inner);
            }
            ItemKind::Test { name, body } => {
                self.out.push_str("test ");
                self.str_lit(name);
                self.nested(|d| d.expr(*body));
            }
        }
    }

    fn fn_decl(&mut self, f: &FnDecl) {
        if f.rt {
            self.out.push_str("rt ");
        }
        let _ = write!(self.out, "fn {}", f.name.name);
        self.generics(&f.generics);
        self.params(&f.params);
        if let Some(r) = f.ret {
            self.result(r);
        }
        self.clock(&f.ret_clock);
        if let Some(e) = &f.effects {
            self.effects(e);
        }
        if let Some(b) = f.body {
            self.nested(|d| d.expr(b));
        }
    }

    fn effects(&mut self, e: &EffectRow) {
        self.out.push_str(" uses {");
        let mut first = true;
        for p in &e.effects {
            if !first {
                self.out.push_str(", ");
            }
            first = false;
            self.path(p);
        }
        self.out.push('}');
    }

    fn generics(&mut self, g: &[GenericParam]) {
        if g.is_empty() {
            return;
        }
        self.out.push('[');
        for (i, p) in g.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            match p {
                GenericParam::Type { name, bounds } => {
                    self.out.push_str(&name.name);
                    if !bounds.is_empty() {
                        self.out.push_str(": ");
                        for (j, b) in bounds.iter().enumerate() {
                            if j > 0 {
                                self.out.push_str(" + ");
                            }
                            if b.relaxed {
                                self.out.push('?');
                            }
                            self.path(&b.path);
                        }
                    }
                }
                GenericParam::Const { name, ty } => {
                    let _ = write!(self.out, "const {}: ", name.name);
                    self.ty(*ty);
                }
                GenericParam::Effect { name } => {
                    let _ = write!(self.out, "effect {}", name.name);
                }
            }
        }
        self.out.push(']');
    }

    fn params(&mut self, ps: &[Param]) {
        self.out.push('(');
        for (i, p) in ps.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            self.attrs(&p.attrs);
            self.mode(p.mode);
            match &p.name {
                ParamName::Ident(id) => self.out.push_str(&id.name),
                ParamName::Wild(_) => self.out.push('_'),
                ParamName::SelfParam(_) => self.out.push_str("self"),
            }
            if let Some(t) = p.ty {
                self.out.push_str(": ");
                self.ty(t);
            }
            self.port(&p.clock, &p.default);
        }
        self.out.push(')');
    }

    fn port(&mut self, clock: &Option<Clock>, default: &Option<EventDefault>) {
        if default.as_ref().is_some_and(|d| !d.after_clock(clock.as_ref())) {
            self.event_default(default);
            self.clock(clock);
        } else {
            self.clock(clock);
            self.event_default(default);
        }
    }

    fn event_default(&mut self, default: &Option<EventDefault>) {
        if let Some(d) = default {
            self.out.push_str(" default ");
            self.expr(d.value);
        }
    }

    /// ` at name`, the clock of an input or output (§11.3).
    fn clock(&mut self, c: &Option<Clock>) {
        if let Some(c) = c {
            self.out.push_str(" at ");
            self.clock_of(c);
        }
    }

    /// The name of a clock, or `(name / N)`, `(name * N)` (S-1078).
    fn clock_of(&mut self, c: &Clock) {
        match &c.ratio {
            None => self.out.push_str(&c.name.name),
            Some(r) => {
                let _ = write!(self.out, "({} {} ", c.name.name, r.op.symbol());
                self.expr(r.n);
                self.out.push(')');
            }
        }
    }

    fn mode(&mut self, m: Mode) {
        match m {
            Mode::Borrow => {}
            Mode::Inout => self.out.push_str("inout "),
            Mode::Move => self.out.push_str("move "),
        }
    }

    fn comma<T>(&mut self, xs: &[T], f: impl Fn(&mut Self, &T)) {
        for (i, x) in xs.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            f(self, x);
        }
    }

    /// ` -> T`, the result of a function, with a function type there between
    /// `<` and `>`: the `uses` and the clock after it are then seen to be of
    /// the function whose result it is, not of the function type (§8.1,
    /// §11.4; `fn() -> I32 uses {} uses {Alloc}` is `<fn() -> I32 uses {}>
    /// uses {Alloc}`), as the comparison of §3.5 must see them.
    fn result(&mut self, r: TypeId) {
        let f = matches!(self.ast.ty(r).kind, TypeKind::Fn { .. });
        self.out.push_str(if f { " -> <" } else { " -> " });
        self.ty(r);
        if f {
            self.out.push('>');
        }
    }

    /// What `f` writes inside the `parens` parentheses written around a type,
    /// a pattern (§2.4, R-43) or an expression (§3.1).
    fn wrapped(&mut self, parens: u32, f: impl FnOnce(&mut Self)) {
        let n = parens as usize;
        self.out.push_str(&"(".repeat(n));
        f(self);
        self.out.push_str(&")".repeat(n));
    }

    fn type_args(&mut self, args: &[TypeId]) {
        if !args.is_empty() {
            self.out.push('[');
            self.comma(args, |d, t| d.ty(*t));
            self.out.push(']');
        }
    }

    /// A type with the parentheses written around it.
    fn ty(&mut self, id: TypeId) {
        self.wrapped(self.ast.ty(id).parens, |d| d.ty_kind(id));
    }

    fn ty_kind(&mut self, id: TypeId) {
        match &self.ast.ty(id).kind {
            TypeKind::Error => self.out.push_str("<error>"),
            TypeKind::Path { path, args } => {
                self.path(path);
                self.type_args(args);
            }
            TypeKind::Array { elem, len } => {
                self.out.push('[');
                self.ty(*elem);
                self.out.push_str("; ");
                self.expr(*len);
                self.out.push(']');
            }
            TypeKind::ConstArg(e) => self.expr(*e),
            TypeKind::Unit => self.out.push_str("()"),
            TypeKind::Tuple(elems) => {
                self.out.push('(');
                self.comma(elems, |d, t| d.ty(*t));
                self.out.push(')');
            }
            TypeKind::Fn { rt, bang, params, ret, effects } => {
                if *rt {
                    self.out.push_str("rt ");
                }
                self.out.push_str(if *bang { "fn!(" } else { "fn(" });
                self.comma(params, |d, (m, t)| {
                    d.mode(*m);
                    d.ty(*t);
                });
                self.out.push(')');
                if let Some(r) = ret {
                    self.result(*r);
                }
                if let Some(e) = effects {
                    self.effects(e);
                }
            }
        }
    }

    /// A string of a head, `?` when it was not read (S-477).
    fn unread_str(&mut self, s: &Option<StrLit>) {
        match s {
            Some(s) => self.str_lit(s),
            None => self.out.push('?'),
        }
    }

    fn str_lit(&mut self, s: &StrLit) {
        self.out.push('"');
        for seg in &s.segments {
            match seg {
                StrSeg::Text(t) => {
                    for c in t.chars() {
                        match c {
                            '\n' => self.out.push_str("\\n"),
                            '"' => self.out.push_str("\\\""),
                            '{' => self.out.push_str("{{"),
                            '}' => self.out.push_str("}}"),
                            c => self.out.push(c),
                        }
                    }
                }
                StrSeg::Interp(p) => {
                    self.out.push('{');
                    let names: Vec<&str> = p.segments.iter().map(|(s, _)| s.name.as_str()).collect();
                    self.out.push_str(&names.join("."));
                    self.out.push('}');
                }
            }
        }
        self.out.push('"');
    }

    fn lit(&mut self, l: &Lit) {
        match l {
            Lit::Int { value, .. } => {
                let _ = write!(self.out, "{value}");
            }
            Lit::Float { text } => match self.floats {
                Floats::Text => self.out.push_str(text),
                Floats::Value => self.out.push_str(&crate::literal::float_key(text)),
            },
            Lit::Char(c) => {
                let _ = write!(self.out, "'{}'", c.escape_default());
            }
            Lit::Str(s) => self.str_lit(s),
            Lit::Bool(b) => {
                let _ = write!(self.out, "{b}");
            }
        }
    }

    fn block(&mut self, b: &Block) {
        self.out.push_str("(block");
        for &s in &b.stmts {
            self.nested(|d| d.stmt(s));
        }
        if let Some(t) = b.tail {
            self.nested(|d| {
                d.out.push_str("tail ");
                d.expr(t);
            });
        }
        self.out.push(')');
    }

    fn stmt(&mut self, id: StmtId) {
        match &self.ast.stmt(id).kind {
            StmtKind::Let { attrs, pat, ty, default, init } => {
                self.out.push_str("(let ");
                for a in attrs {
                    self.attr(a);
                    self.out.push(' ');
                }
                self.pat(*pat);
                if let Some(t) = ty {
                    self.out.push_str(": ");
                    self.ty(*t);
                }
                self.event_default(default);
                self.out.push_str(" = ");
                self.expr(*init);
                self.out.push(')');
            }
            StmtKind::Var { name, ty, default, init } => {
                let _ = write!(self.out, "(var {}", name.name);
                if let Some(t) = ty {
                    self.out.push_str(": ");
                    self.ty(*t);
                }
                self.event_default(default);
                self.out.push_str(" = ");
                self.expr(*init);
                self.out.push(')');
            }
            StmtKind::Assign { target, value } => {
                self.out.push_str("(assign ");
                self.expr(*target);
                self.out.push(' ');
                self.expr(*value);
                self.out.push(')');
            }
            StmtKind::For { pat, moved, iter, body } => {
                self.out.push_str("(for ");
                self.pat(*pat);
                self.out.push_str(if moved.is_some() { " in move " } else { " in " });
                self.expr(*iter);
                self.out.push(' ');
                self.expr(*body);
                self.out.push(')');
            }
            StmtKind::While { cond, body } => {
                self.out.push_str("(while ");
                self.expr(*cond);
                self.out.push(' ');
                self.expr(*body);
                self.out.push(')');
            }
            StmtKind::Break => self.out.push_str("(break)"),
            StmtKind::Continue => self.out.push_str("(continue)"),
            StmtKind::Return(e) => {
                self.out.push_str("(return");
                if let Some(e) = e {
                    self.out.push(' ');
                    self.expr(*e);
                }
                self.out.push(')');
            }
            StmtKind::Assert(e) => {
                self.out.push_str("(assert ");
                self.expr(*e);
                self.out.push(')');
            }
            StmtKind::Expr(e) => self.expr(*e),
        }
    }

    fn args(&mut self, args: &[Arg]) {
        self.out.push('(');
        self.comma(args, |d, a| {
            d.mode(a.mode);
            d.expr(a.expr);
        });
        self.out.push(')');
    }

    /// An expression with the parentheses written around it.
    fn expr(&mut self, id: ExprId) {
        self.wrapped(self.ast.parens.get(&id).map_or(0, |p| p.count), |d| d.expr_kind(id));
    }

    fn expr_kind(&mut self, id: ExprId) {
        match &self.ast.expr(id).kind {
            ExprKind::Lit(l) => self.lit(l),
            ExprKind::Path(p) => self.path(p),
            ExprKind::Hole => self.out.push('_'),
            ExprKind::Error => self.out.push_str("<error>"),
            ExprKind::Move(e) => {
                self.out.push_str("(move ");
                self.expr(*e);
                self.out.push(')');
            }
            ExprKind::Tuple(elems) => {
                self.out.push_str("(tuple");
                for &e in elems {
                    self.out.push(' ');
                    self.expr(e);
                }
                self.out.push(')');
            }
            ExprKind::Array(elems) => {
                self.out.push('[');
                self.comma(elems, |d, e| d.expr(*e));
                self.out.push(']');
            }
            ExprKind::Repeat { elem, len } => {
                self.out.push('[');
                self.expr(*elem);
                self.out.push_str("; ");
                self.expr(*len);
                self.out.push(']');
            }
            ExprKind::Struct { path, type_args, fields, rest } => {
                self.out.push_str("(struct ");
                self.path(path);
                for (at, l) in type_args {
                    let _ = write!(self.out, " (args@{at} ");
                    self.comma(&l.args, |d, t| d.ty(*t));
                    self.out.push(')');
                }
                for (name, value) in fields {
                    let _ = write!(self.out, " {}: ", name.name);
                    self.expr(*value);
                }
                if let Some(rest) = rest {
                    let _ = write!(self.out, " {}", rest.mark.text());
                }
                self.out.push(')');
            }
            ExprKind::Block(b) => self.block(b),
            ExprKind::If { cond, then, else_, .. } => {
                self.out.push_str("(if ");
                self.expr(*cond);
                self.out.push(' ');
                self.expr(*then);
                if let Some(e) = else_ {
                    self.out.push_str(" else ");
                    self.expr(*e);
                }
                self.out.push(')');
            }
            ExprKind::Match { scrutinee, arms, .. } => {
                self.out.push_str("(match ");
                self.expr(*scrutinee);
                for arm in arms {
                    self.nested(|d| {
                        d.pat(arm.pat);
                        if let Some(g) = arm.guard {
                            d.out.push_str(" if ");
                            d.expr(g);
                        }
                        d.out.push_str(" => ");
                        d.expr(arm.body);
                    });
                }
                self.out.push(')');
            }
            ExprKind::Closure { params, ret, ret_clock, effects, body } => {
                self.out.push_str("(fn");
                self.params(params);
                if let Some(r) = ret {
                    self.result(*r);
                }
                self.clock(ret_clock);
                if let Some(e) = effects {
                    self.effects(e);
                }
                self.out.push(' ');
                self.expr(*body);
                self.out.push(')');
            }
            ExprKind::Handle { body, with } => {
                self.out.push_str("(handle ");
                self.expr(*body);
                self.out.push_str(" with ");
                match with {
                    HandlerRef::Named { path, args } => {
                        self.path(path);
                        if !args.is_empty() {
                            self.args(args);
                        }
                    }
                    HandlerRef::Inline { effect, items } => {
                        self.path(effect);
                        for &i in items {
                            self.nested(|d| d.item(i));
                        }
                    }
                }
                self.out.push(')');
            }
            ExprKind::Unsafe(e) => {
                self.out.push_str("(unsafe ");
                self.expr(*e);
                self.out.push(')');
            }
            ExprKind::Par { var, range, body } => {
                let _ = write!(self.out, "(par {} in ", var.name);
                self.expr(range.lo);
                self.out.push_str(range.end.symbol());
                self.expr(range.hi);
                self.out.push(' ');
                self.expr(*body);
                self.out.push(')');
            }
            ExprKind::Binary { op, lhs, rhs, .. } => {
                let _ = write!(self.out, "({} ", op.symbol());
                self.expr(*lhs);
                self.out.push(' ');
                self.expr(*rhs);
                self.out.push(')');
            }
            ExprKind::Cast { expr, ty } => {
                self.out.push_str("(as ");
                self.expr(*expr);
                self.out.push(' ');
                self.ty(*ty);
                self.out.push(')');
            }
            ExprKind::At { expr, clock } => {
                self.out.push_str("(at ");
                self.expr(*expr);
                self.out.push(' ');
                self.clock_of(clock);
                self.out.push(')');
            }
            ExprKind::Feedback(name) => {
                let _ = write!(self.out, "^{}", name.name);
            }
            ExprKind::Unary { op, expr } => {
                self.out.push('(');
                self.out.push_str(match op {
                    UnOp::Neg => "neg ",
                    UnOp::Not => "not ",
                });
                self.expr(*expr);
                self.out.push(')');
            }
            ExprKind::Call { callee, kind, args } => {
                self.out.push_str(match kind {
                    CallKind::Plain => "(call ",
                    CallKind::Flow => "(call~ ",
                    CallKind::Bang => "(call! ",
                    CallKind::Value { .. } => "(call. ",
                });
                self.expr(*callee);
                self.out.push(' ');
                self.args(args);
                self.out.push(')');
            }
            ExprKind::Field { base, name } => {
                self.out.push_str("(. ");
                self.expr(*base);
                let _ = write!(self.out, " {})", name.name);
            }
            ExprKind::TypeArgs { base, args } => {
                self.out.push_str("(args ");
                self.expr(*base);
                self.out.push(' ');
                self.comma(&args.args, |d, t| d.ty(*t));
                self.out.push(')');
            }
            ExprKind::TupleIndex { base, index, .. } => {
                self.out.push_str("(. ");
                self.expr(*base);
                let _ = write!(self.out, " {index})");
            }
            ExprKind::Index { base, index } => {
                self.out.push_str("(index ");
                self.expr(*base);
                self.out.push(' ');
                self.expr(*index);
                self.out.push(')');
            }
            ExprKind::Try(e) => {
                self.out.push_str("(try ");
                self.expr(*e);
                self.out.push(')');
            }
            ExprKind::Range(r) => {
                self.out.push_str("(range ");
                self.expr(r.lo);
                let _ = write!(self.out, " {} ", r.end.symbol());
                self.expr(r.hi);
                self.out.push(')');
            }
        }
    }

    /// A pattern with the parentheses written around it.
    fn pat(&mut self, id: PatId) {
        self.wrapped(self.ast.pat(id).parens, |d| d.pat_kind(id));
    }

    fn pat_kind(&mut self, id: PatId) {
        match &self.ast.pat(id).kind {
            PatKind::Wild => self.out.push('_'),
            PatKind::Bind(i) => self.out.push_str(&i.name),
            PatKind::Lit(l) => self.lit(l),
            PatKind::Neg(l) => {
                self.out.push('-');
                self.lit(l);
            }
            PatKind::Path(p) => self.path(p),
            PatKind::TupleStruct { path, elems } => {
                self.path(path);
                self.out.push('(');
                self.comma(elems, |d, p| d.pat(*p));
                self.out.push(')');
            }
            PatKind::Tuple(elems) => {
                self.out.push_str("(tuple");
                for &p in elems {
                    self.out.push(' ');
                    self.pat(p);
                }
                self.out.push(')');
            }
            PatKind::Struct { path, fields, rest } => {
                self.path(path);
                self.out.push_str(" {");
                for (i, (name, p)) in fields.iter().enumerate() {
                    if i > 0 {
                        self.out.push(',');
                    }
                    let _ = write!(self.out, " {}: ", name.name);
                    self.pat(*p);
                }
                if let Some(rest) = rest {
                    self.out.push_str(if fields.is_empty() { " " } else { ", " });
                    self.out.push_str(rest.mark.text());
                }
                self.out.push_str(" }");
            }
            PatKind::Or(alts) => {
                self.out.push('(');
                for (i, &p) in alts.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(" | ");
                    }
                    self.pat(p);
                }
                self.out.push(')');
            }
        }
    }
}
