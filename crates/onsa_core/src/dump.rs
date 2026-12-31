//! Deterministic text form of a Core module (`onsa dump --core`), for golden
//! tests and for reading what the backends get.

use std::collections::HashSet;
use std::fmt::Write;

use crate::ir::*;
use crate::values::{ValueId, ValueNode};
use onsa_sema::lang::LangFixedStr;

pub fn dump(m: &Module) -> String {
    let mut d = Dumper::new(m);
    for t in &m.types {
        d.type_def(t);
    }
    for c in &m.consts {
        d.const_def(c);
    }
    for f in &m.fns {
        d.fn_def(f);
    }
    d.out
}

/// The types, `const`s and functions named `name`, as in the dump (the
/// part of a module a verifier error names, R-82).
pub fn dump_item(m: &Module, name: &str) -> String {
    let mut d = Dumper::new(m);
    for t in m.types.iter().filter(|t| t.name == name) {
        d.type_def(t);
    }
    for c in m.consts.iter().filter(|c| c.name == name) {
        d.const_def(c);
    }
    for f in m.fns.iter().filter(|f| f.name == name) {
        d.fn_def(f);
    }
    d.out
}

/// One type, as in the dump.
pub fn type_name(m: &Module, ty: CTy) -> String {
    let mut d = Dumper::new(m);
    d.ty(ty);
    d.out
}

/// Use the declaration and its arguments for names inside a diagnostic.
pub(crate) fn source_type_name(m: &Module, defs: &onsa_sema::Defs, ty: CTy) -> String {
    let mut d = Dumper::new(m);
    d.defs = Some(defs);
    d.ty(ty);
    onsa_diag::cut(&d.out)
}

/// A type of the kind `k`, as in the dump, whether `m` has it or not.
pub fn kind_name(m: &Module, k: &TyKind) -> String {
    let mut d = Dumper::new(m);
    d.kind(k);
    d.out
}

/// The array limit for constants and field defaults in `onsa interface` (S-1356).
const INTERFACE_ELEMS: u32 = 16;

struct Interface<'a> {
    param: bool,
    name: &'a dyn Fn(DefId) -> Option<String>,
    text: &'a dyn Fn(DefId) -> Option<LangFixedStr>,
    scalar: fn(Lit) -> String,
}

/// §18.2. The name is absent for the unqualified variants of Option and Result; `text` is the row of `FixedStr`, which is written as a literal.
/// The array limit does not apply to written `@param` keys.
pub fn interface_value(
    m: &Module,
    id: ConstId,
    name: &dyn Fn(DefId) -> Option<String>,
    text: &dyn Fn(DefId) -> Option<LangFixedStr>,
    scalar: fn(Lit) -> String,
) -> Option<String> {
    let mut d = Dumper::new(m);
    let param = m.const_(id).kind == ConstKind::Param;
    d.value(m.const_value(id)?, Some(Interface { param, name, text, scalar }))?;
    Some(d.out)
}

/// The string literal of a `FixedStr` (§4.2): its first `len` bytes, all ASCII.
fn fixed_text(m: &Module, bytes: ValueId, len: ValueId) -> String {
    let scalar = |v| if let ValueNode::Scalar(b) = *m.values.node(v) { b } else { unreachable!("a scalar") };
    let byte = |j| match *m.values.node(bytes) {
        ValueNode::Repeat(x, _) => scalar(x),
        _ => m.values.scalar(bytes, j),
    };
    onsa_syntax::quote_str(&(0..scalar(len) as usize).map(|j| byte(j) as u8 as char).collect::<String>())
}

struct Dumper<'a> {
    m: &'a Module,
    out: String,
    indent: usize,
    defs: Option<&'a onsa_sema::Defs>,
    locals: &'a [Local],
    def: Option<&'a FnDef>,
    /// The names of more than one of `locals`, made once for the function (R-498).
    dups: HashSet<&'a str>,
    /// The id of the type whose part is being written: a part is before it.
    below: usize,
}

impl<'a> Dumper<'a> {
    fn new(m: &'a Module) -> Self {
        Dumper {
            m,
            out: String::new(),
            indent: 0,
            defs: None,
            locals: &[],
            def: None,
            dups: HashSet::new(),
            below: usize::MAX,
        }
    }

    fn nl(&mut self) {
        self.out.push('\n');
        for _ in 0..self.indent {
            self.out.push_str("  ");
        }
    }

    /// A type out of range, or a part not before its type (a broken table,
    /// V-20), is marked, so the dump ends on any table.
    fn ty(&mut self, t: CTy) {
        let m = self.m;
        let Some(k) = m.tys.kinds().get(t.index()).filter(|_| t.index() < self.below) else {
            let _ = write!(self.out, "<bad ty {}>", t.index());
            return;
        };
        let outer = std::mem::replace(&mut self.below, t.index());
        self.kind(k);
        self.below = outer;
    }

    fn kind(&mut self, k: &TyKind) {
        match k {
            TyKind::Int(k) => self.out.push_str(k.name()),
            TyKind::Float(k) => self.out.push_str(k.name()),
            TyKind::Bool => self.out.push_str("Bool"),
            TyKind::Char => self.out.push_str("Char"),
            TyKind::Unit => self.out.push_str("()"),
            TyKind::Array(e, n) => {
                self.out.push('[');
                self.ty(*e);
                let _ = write!(self.out, "; {n}]");
            }
            TyKind::Tuple(ts) => {
                self.out.push('(');
                for (i, t) in ts.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    self.ty(*t);
                }
                self.out.push(')');
            }
            TyKind::Struct(id) | TyKind::Enum(id) => {
                let Some(defs) = self.defs else {
                    self.out.push_str(&self.type_ref_name(*id));
                    return;
                };
                let def = &defs[self.m.type_decls[id].0 as usize];
                if let Some(owner) = def.owner {
                    let _ = write!(self.out, "{}.", defs[owner.0 as usize].name);
                }
                self.out.push_str(&def.name);
                if let Some(args) = self.m.type_args.get(id) {
                    self.out.push('[');
                    for (i, arg) in args.iter().enumerate() {
                        if i > 0 {
                            self.out.push_str(", ");
                        }
                        match arg {
                            crate::GenericArg::Ty(t) => self.ty(*t),
                            crate::GenericArg::Const(n) => self.out.push_str(&n.to_string()),
                        }
                    }
                    self.out.push(']');
                }
            }
            TyKind::Span(e) => {
                self.out.push_str("Span[");
                self.ty(*e);
                self.out.push(']');
            }
            TyKind::Ref(id) => {
                let _ = write!(self.out, "ref {}", self.type_ref_name(*id));
            }
            TyKind::Buf(e) => {
                self.out.push_str("Buf[");
                self.ty(*e);
                self.out.push(']');
            }
            TyKind::FnPtr(sig) | TyKind::Closure(sig) => {
                self.out.push_str(if matches!(k, TyKind::Closure(_)) { "fn!(" } else { "fn(" });
                for (i, (m, t)) in sig.params.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    self.mode(*m);
                    self.ty(*t);
                }
                self.out.push_str(") -> ");
                self.ty(sig.ret);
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

    fn type_def(&mut self, t: &TypeDef) {
        let _ = write!(self.out, "type {} = ", t.name);
        match &t.kind {
            TypeDefKind::Struct { fields } | TypeDefKind::Event { inputs: fields } => {
                self.out.push_str(if matches!(t.kind, TypeDefKind::Event { .. }) { "event {" } else { "struct {" });
                for (i, (n, ty)) in fields.iter().enumerate() {
                    self.out.push_str(if i > 0 { ", " } else { " " });
                    let _ = write!(self.out, "{n}: ");
                    self.ty(*ty);
                }
                self.out.push_str(if fields.is_empty() { "}" } else { " }" });
            }
            TypeDefKind::Enum { variants } => {
                self.out.push_str("enum {");
                for (i, (n, tys)) in variants.iter().enumerate() {
                    self.out.push_str(if i > 0 { ", " } else { " " });
                    self.out.push_str(n);
                    if !tys.is_empty() {
                        self.out.push('(');
                        for (j, t) in tys.iter().enumerate() {
                            if j > 0 {
                                self.out.push_str(", ");
                            }
                            self.ty(*t);
                        }
                        self.out.push(')');
                    }
                }
                self.out.push_str(" }");
            }
            TypeDefKind::Opaque => self.out.push_str("opaque"),
        }
        self.out.push('\n');
    }

    /// A type of the module, or `None` for an id out of range (a broken
    /// Core the verifier reports must still dump, R-82).
    fn type_def_of(&self, id: TypeId) -> Option<&'a TypeDef> {
        self.m.types.get(id.0 as usize)
    }

    fn type_ref_name(&self, id: TypeId) -> String {
        match self.type_def_of(id) {
            Some(d) => d.name.clone(),
            None => format!("<bad type {}>", id.0),
        }
    }

    /// The name of variant `tag` of an enum (the tag itself when it is not one).
    fn variant_name(def: Option<&TypeDef>, tag: u32) -> String {
        match def.map(|d| &d.kind) {
            Some(TypeDefKind::Enum { variants }) => match variants.get(tag as usize) {
                Some((n, _)) => n.clone(),
                None => format!("<bad variant {tag}>"),
            },
            _ => tag.to_string(),
        }
    }

    fn local(&mut self, l: LocalId) {
        let Some(local) = self.locals.get(l.0 as usize) else {
            let _ = write!(self.out, "<bad local {}>", l.0);
            return;
        };
        let name = &local.name;
        if self.dups.contains(name.as_str()) || name.is_empty() {
            let _ = write!(self.out, "{name}@{}", l.0);
        } else {
            self.out.push_str(name);
        }
    }

    fn const_def(&mut self, c: &ConstDef) {
        self.out.push_str("const ");
        self.out.push_str(&c.name);
        self.out.push_str(": ");
        self.ty(c.ty);
        self.out.push_str(" = ");
        match c.init() {
            Some(ConstInit::Expr(e)) => self.expr(e),
            Some(ConstInit::Fn(g)) => {
                self.fn_name(*g);
                self.out.push_str("()");
            }
            Some(ConstInit::All(k, axes)) => {
                let _ = write!(self.out, "all({}, {axes:?})", self.m.const_(*k).name);
            }
            Some(ConstInit::Fold(nodes)) => {
                self.out.push_str("fold(");
                for (i, n) in nodes.iter().enumerate() {
                    self.out.push_str(if i == 0 { "" } else { ", " });
                    let _ = match *n {
                        FoldNode::Leaf(k) => write!(self.out, "{}", self.m.const_(k).name),
                        FoldNode::Not(a) => write!(self.out, "!{a}"),
                        FoldNode::And(a, b) => write!(self.out, "{a} && {b}"),
                        FoldNode::Or(a, b) => write!(self.out, "{a} || {b}"),
                        FoldNode::Unknown => write!(self.out, "?"),
                    };
                }
                self.out.push(')');
            }
            None => match *c.outcome().unwrap() {
                Outcome::Failed => self.out.push_str("<failed>"),
                Outcome::Skipped => self.out.push_str("<skipped>"),
                Outcome::Deferred(d) => {
                    let _ = write!(self.out, "panic {:?}", self.m.messages[d.msg.0 as usize]);
                }
                Outcome::Value(v) => self.value(v, None).expect("all values have a Core dump"),
            },
        }
        self.out.push('\n');
    }

    /// Resume a parent at its next field. Space follows depth, even for
    /// a large array, and a repeat visits its element just once.
    fn value(&mut self, root: ValueId, interface: Option<Interface>) -> Option<()> {
        use crate::values::{ValueNode::*, literal};
        let m = self.m;
        let type_name = |out: &mut String, id, suffix: &str| {
            if let Some(fmt) = &interface {
                let Some(name) = (fmt.name)(m.type_decls[&id]) else { return };
                out.push_str(&name);
            } else {
                out.push_str(&m.ty(id).name);
            }
            out.push_str(suffix);
        };
        let scalar = |d: &mut Self, ty, bits| {
            let l = literal(ty, bits);
            match &interface {
                Some(fmt) => d.out.push_str(&(fmt.scalar)(l)),
                None => d.literal(ty, &l),
            }
        };
        let mut stack = vec![(root, 0)];
        while let Some((v, i)) = stack.pop() {
            let ty = m.values.ty(v);
            if interface.as_ref().is_some_and(|fmt| !fmt.param)
                && matches!(*m.tys.kind(ty), TyKind::Array(_, n) if n > INTERFACE_ELEMS)
            {
                return None;
            }
            match *m.values.node(v) {
                Scalar(b) => scalar(self, ty, b),
                Fn(_) if interface.is_some() => return None,
                Fn(g) => {
                    self.out.push_str("fn ");
                    self.fn_name(g);
                }
                Repeat(x, n) => {
                    if i == 0 {
                        self.out.push('[');
                        stack.push((v, self.out.len()));
                        stack.push((x, 0));
                    } else if interface.is_some() && n <= INTERFACE_ELEMS {
                        // Every element, reusing the first (S-1356).
                        let element = self.out[i..].to_owned();
                        for _ in 1..n {
                            self.out.push_str(", ");
                            self.out.push_str(&element);
                        }
                        self.out.push(']');
                    } else {
                        let _ = write!(self.out, "; {n}]");
                    }
                }
                Scalars(_) => {
                    let TyKind::Array(e, n) = *m.tys.kind(ty) else { unreachable!() };
                    self.out.push('[');
                    for j in 0..n as usize {
                        if j > 0 {
                            self.out.push_str(", ");
                        }
                        scalar(self, e, m.values.scalar(v, j));
                    }
                    self.out.push(']');
                }
                Event { pos, input, value } => {
                    if i == 0 {
                        let TyKind::Struct(id) = *m.tys.kind(ty) else { unreachable!() };
                        let TypeDefKind::Event { inputs } = &m.ty(id).kind else { unreachable!() };
                        type_name(&mut self.out, id, ".");
                        let _ = write!(self.out, "{}({pos}, ", inputs[input as usize].0);
                        stack.push((v, 1));
                        stack.push((value, 0));
                    } else {
                        self.out.push(')');
                    }
                }
                Parts(ref xs) | Variant(_, ref xs) => {
                    let (open, close) = match *m.tys.kind(ty) {
                        TyKind::Struct(id) => {
                            if i == 0 {
                                if let Some(row) = interface.as_ref().and_then(|fmt| (fmt.text)(m.type_decls[&id])) {
                                    self.out.push_str(&fixed_text(m, xs[row.bytes as usize], xs[row.len as usize]));
                                    continue;
                                }
                                type_name(&mut self.out, id, "");
                            }
                            if xs.is_empty() { (" {", "}") } else { (" { ", " }") }
                        }
                        TyKind::Enum(id) => {
                            if i == 0 {
                                let Variant(tag, _) = *m.values.node(v) else { unreachable!() };
                                type_name(&mut self.out, id, ".");
                                self.out.push_str(&Self::variant_name(Some(m.ty(id)), tag));
                                if xs.is_empty() {
                                    continue;
                                }
                            }
                            ("(", ")")
                        }
                        TyKind::Array(..) => ("[", "]"),
                        _ => ("(", ")"),
                    };
                    if i == 0 {
                        self.out.push_str(open);
                    }
                    let Some(&x) = xs.get(i) else {
                        self.out.push_str(close);
                        continue;
                    };
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    if let TyKind::Struct(id) = *m.tys.kind(ty) {
                        let TypeDefKind::Struct { fields } = &m.ty(id).kind else { unreachable!() };
                        let _ = write!(self.out, "{}: ", fields[i].0);
                    }
                    stack.push((v, i + 1));
                    stack.push((x, 0));
                }
            }
        }
        Some(())
    }

    fn fn_def(&mut self, f: &'a FnDef) {
        self.locals = &f.locals;
        self.def = Some(f);
        let mut seen = HashSet::new();
        self.dups = f.locals.iter().map(|l| l.name.as_str()).filter(|n| !seen.insert(*n)).collect();
        self.out.push_str(if f.rt { "rt fn " } else { "fn " });
        self.out.push_str(&f.name);
        self.out.push('(');
        for (i, p) in f.params.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            self.mode(p.mode);
            self.local(p.local);
            self.out.push_str(": ");
            self.ty(p.ty);
        }
        self.out.push_str(") -> ");
        self.ty(f.ret);
        if f.sret {
            self.out.push_str(" sret");
        }
        // The local built in the result, of the body (§12.7, V-14).
        if let Some(r) = f.ret_local.filter(|r| r.by != ResultBy::Unnamed) {
            self.out.push(' ');
            self.local(r.local);
        }
        if let Some(b) = f.reuse {
            self.out.push_str(" reuse ");
            self.local(b);
        }
        if f.env > 0 {
            let _ = write!(self.out, " env {}", f.env);
        }
        let Some(body) = &f.body else {
            self.out.push_str(" = extern\n");
            return;
        };
        self.out.push_str(" {");
        self.indent += 1;
        for (label, locals) in [("hoisted ", &f.hoisted), ("no_fill ", &f.no_fill)] {
            if locals.is_empty() {
                continue;
            }
            self.nl();
            self.out.push_str(label);
            for (i, l) in locals.iter().enumerate() {
                self.out.push_str(if i > 0 { ", " } else { "" });
                self.local(*l);
            }
        }
        self.block_body(body);
        self.indent -= 1;
        self.nl();
        self.out.push_str("}\n");
        self.locals = &[];
    }

    fn block_body(&mut self, b: &Block) {
        for s in &b.stmts {
            self.nl();
            self.stmt(s);
        }
        if let Some(v) = &b.value {
            self.nl();
            self.expr(v);
        }
    }

    fn block(&mut self, b: &Block) {
        self.out.push('{');
        self.indent += 1;
        self.block_body(b);
        self.indent -= 1;
        self.nl();
        self.out.push('}');
    }

    /// `break`, or `break 1` past one body of a loop (`StmtKind::Break`).
    fn jump(&mut self, word: &str, n: u32) {
        self.out.push_str(word);
        if n > 0 {
            self.out.push_str(&format!(" {n}"));
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        match &s.kind {
            // `let unowned t: T = …` of a value it does not own (`LocalKind::Unowned`).
            StmtKind::Let(l, e) => {
                let unowned = self.locals.get(l.0 as usize).map(|l| l.kind) == Some(LocalKind::Unowned);
                self.out.push_str(if unowned { "let unowned " } else { "let " });
                self.typed(*l);
                self.out.push_str(" = ");
                self.expr(e);
            }
            StmtKind::Assign(p, e) => {
                self.place(p);
                self.out.push_str(" = ");
                self.expr(e);
            }
            // `alias r: T = g[i]`, `alias inout r: T = g[i]` of a write through it.
            StmtKind::Alias(l, p) => {
                let write = self.locals.get(l.0 as usize).map(|l| l.kind) == Some(LocalKind::Alias { write: true });
                self.out.push_str(if write { "alias inout " } else { "alias " });
                self.typed(*l);
                self.out.push_str(" = ");
                self.place(p);
            }
            StmtKind::Expr(e) => self.expr(e),
            StmtKind::If(c, t, e) => {
                self.out.push_str("if ");
                self.expr(c);
                self.out.push(' ');
                self.block(t);
                if !e.stmts.is_empty() || e.value.is_some() {
                    self.out.push_str(" else ");
                    self.block(e);
                }
            }
            StmtKind::While(c, b) => {
                self.out.push_str("while ");
                self.expr(c);
                self.out.push(' ');
                self.block(b);
            }
            StmtKind::ForRange { local, lo, hi, body: b, inclusive } => {
                self.out.push_str("for ");
                self.local(*local);
                self.out.push_str(" in ");
                self.expr(lo);
                self.out.push_str(if *inclusive { "..=" } else { ".." });
                self.expr(hi);
                self.out.push(' ');
                self.block(b);
            }
            // `leave`, `leave v` of an `Exits` of a value.
            StmtKind::Leave(v) => {
                self.out.push_str("leave");
                if let Some(v) = v {
                    self.out.push(' ');
                    self.expr(v);
                }
            }
            // `drop x`, `drop if_live x`, `drop x via __drop.N3_t.P` of a `Parts` type.
            StmtKind::Drop { place, when, via } => {
                self.out.push_str(match when {
                    DropWhen::Sure => "drop ",
                    DropWhen::IfLive => "drop if_live ",
                });
                self.place(place);
                if let Some(f) = via {
                    self.out.push_str(" via ");
                    self.fn_name(*f);
                }
            }
            StmtKind::Break(n) => self.jump("break", *n),
            StmtKind::Continue(n) => self.jump("continue", *n),
            StmtKind::Return(e) => {
                self.out.push_str("return");
                if let Some(e) = e {
                    self.out.push(' ');
                    self.expr(e);
                }
            }
        }
    }

    fn fn_name(&mut self, f: FnId) {
        match self.m.fns.get(f.0 as usize) {
            Some(def) => self.out.push_str(&def.name),
            None => {
                let _ = write!(self.out, "<bad fn {}>", f.0);
            }
        }
    }

    /// `l: T`, the local and its type.
    fn typed(&mut self, l: LocalId) {
        self.local(l);
        for h in self.def.map_or(&[][..], |f| f.homes_of(l)) {
            if let Some(i) = h.part {
                let _ = write!(self.out, ".{i}");
            }
            self.out.push_str(" at ");
            self.place(&h.at);
        }
        self.out.push_str(": ");
        match self.locals.get(l.0 as usize) {
            Some(local) => self.ty(local.ty),
            None => {
                let _ = write!(self.out, "<bad local {}>", l.0);
            }
        }
    }

    /// `[i]`, or `[known i]` for an index known in range (S-196).
    fn index(&mut self, i: &Expr, bounds: Bounds) {
        self.out.push_str(match bounds {
            Bounds::Checked => "[",
            Bounds::Known => "[known ",
        });
        self.expr(i);
        self.out.push(']');
    }

    fn field(&mut self, base: Result<CTy, NoPart>, i: u32) {
        let kind = base.ok().and_then(|t| self.m.tys.kinds().get(t.index()));
        let dot = if matches!(kind, Some(TyKind::Ref(_))) { "->" } else { "." };
        let _ = write!(self.out, "{dot}{i}");
    }

    fn place(&mut self, p: &Place) {
        match p {
            Place::Local(l) => self.local(*l),
            Place::Field(b, i) => {
                self.place(b);
                let parts = Parts { tys: &self.m.tys, types: &self.m.types };
                self.field(parts.place(self.locals, b), *i);
            }
            Place::Index(b, i, _, bounds) => {
                self.place(b);
                self.index(i, *bounds);
            }
            // As the expression: `payload(o, Some, 0)`.
            Place::Payload(b, tag, i) => {
                let parts = crate::ir::Parts { tys: &self.m.tys, types: &self.m.types };
                let vname = match parts.place(self.locals, b).ok().and_then(|t| parts.kind(t).ok()) {
                    Some(TyKind::Enum(id)) => Self::variant_name(self.type_def_of(*id), *tag),
                    _ => tag.to_string(),
                };
                self.out.push_str("payload(");
                self.place(b);
                let _ = write!(self.out, ", {vname}, {i})");
            }
            // `pick(c; p0, p1)`.
            Place::Pick { choice, alts } => {
                self.out.push_str("pick(");
                self.expr(choice);
                for (k, a) in alts.iter().enumerate() {
                    self.out.push_str(if k == 0 { "; " } else { ", " });
                    self.place(a);
                }
                self.out.push(')');
            }
        }
    }

    fn args(&mut self, args: &[Arg]) {
        self.out.push('(');
        for (i, a) in args.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            self.mode(a.mode);
            self.expr(&a.expr);
        }
        self.out.push(')');
    }

    fn exprs(&mut self, es: &[Expr]) {
        for (i, e) in es.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            self.expr(e);
        }
    }

    fn literal(&mut self, ty: CTy, l: &Lit) {
        match l {
            Lit::Int(v) => {
                let _ = write!(self.out, "{v}:");
                self.ty(ty);
            }
            Lit::F32(v) => {
                let _ = write!(self.out, "{v:?}:F32");
            }
            Lit::F64(v) => {
                let _ = write!(self.out, "{v:?}:F64");
            }
            Lit::Bool(b) => {
                let _ = write!(self.out, "{b}");
            }
            Lit::Char(c) => {
                let _ = write!(self.out, "{c:?}");
            }
            Lit::Unit => self.out.push_str("()"),
        }
    }

    fn expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Lit(l) => self.literal(e.ty, l),
            ExprKind::Local(l) => self.local(*l),
            ExprKind::Const(c) | ExprKind::ConstOnPath(c) => match self.m.consts.get(c.0 as usize) {
                Some(def) => {
                    let _ = write!(self.out, "const {}", def.name);
                }
                None => {
                    let _ = write!(self.out, "<bad const {}>", c.0);
                }
            },
            ExprKind::Unset => {
                self.out.push_str("unset:");
                self.ty(e.ty);
            }
            ExprKind::Unary(op, x) => {
                self.out.push('(');
                self.out.push_str(match op {
                    UnOp::Neg => "-",
                    UnOp::Not => "!",
                });
                self.expr(x);
                self.out.push(')');
            }
            ExprKind::Binary { op, overflow, lhs, rhs } => {
                self.out.push('(');
                self.expr(lhs);
                let sym = match op {
                    BinOp::Add => "+",
                    BinOp::Sub => "-",
                    BinOp::Mul => "*",
                    BinOp::Div => "/",
                    BinOp::Rem => "%",
                    BinOp::BitAnd => "&",
                    BinOp::BitOr => "|",
                    BinOp::BitXor => "^",
                    BinOp::Shl => "<<",
                    BinOp::Shr => ">>",
                };
                let suffix = match overflow {
                    Overflow::Checked => "",
                    Overflow::Known => "!",
                    Overflow::Wrap => "%",
                    Overflow::Sat => "|",
                };
                let _ = write!(self.out, " {sym}{suffix} ");
                self.expr(rhs);
                self.out.push(')');
            }
            ExprKind::Cmp { op, lhs, rhs } => {
                self.out.push('(');
                self.expr(lhs);
                let sym = match op {
                    CmpOp::Eq => "==",
                    CmpOp::Ne => "!=",
                    CmpOp::Lt => "<",
                    CmpOp::Le => "<=",
                    CmpOp::Gt => ">",
                    CmpOp::Ge => ">=",
                };
                let _ = write!(self.out, " {sym} ");
                self.expr(rhs);
                self.out.push(')');
            }
            ExprKind::Logic { op, lhs, rhs } => {
                self.out.push('(');
                self.expr(lhs);
                self.out.push_str(match op {
                    LogicOp::And => " && ",
                    LogicOp::Or => " || ",
                });
                self.expr(rhs);
                self.out.push(')');
            }
            ExprKind::Cast(x) => {
                self.out.push('(');
                self.expr(x);
                self.out.push_str(" as ");
                self.ty(e.ty);
                self.out.push(')');
            }
            ExprKind::Call { callee: Callee::Fn(g), args } => {
                self.fn_name(*g);
                self.args(args);
            }
            ExprKind::Call { callee: Callee::Value(x), args } => {
                self.out.push('(');
                self.expr(x);
                self.out.push_str(").");
                self.args(args);
            }
            ExprKind::Prim { prim, args } => {
                self.out.push_str(&prim.name());
                self.args(args);
            }
            ExprKind::Field { base, index } => {
                self.expr(base);
                self.field(Ok(base.ty), *index);
            }
            ExprKind::Index { base, index, bounds } => {
                self.expr(base);
                self.index(index, *bounds);
            }
            ExprKind::SpanOf(x) => {
                self.out.push_str("span(");
                self.expr(x);
                self.out.push(')');
            }
            ExprKind::FnRef(g) => {
                self.out.push_str("fn ");
                self.fn_name(*g);
            }
            ExprKind::Closure { fn_, caps } => {
                self.out.push_str("closure ");
                self.fn_name(*fn_);
                self.out.push_str(" [");
                self.exprs(caps);
                self.out.push(']');
            }
            ExprKind::AsClosure(x) => {
                self.out.push_str("as_closure(");
                self.expr(x);
                self.out.push(')');
            }
            ExprKind::Struct { ty, fields } => {
                let names: Vec<String> = match self.type_def_of(*ty).map(|d| &d.kind) {
                    Some(TypeDefKind::Struct { fields }) => fields.iter().map(|(n, _)| n.clone()).collect(),
                    _ => Vec::new(),
                };
                let _ = write!(self.out, "{} {{", self.type_ref_name(*ty));
                for (i, (k, f)) in fields.iter().enumerate() {
                    self.out.push_str(if i > 0 { ", " } else { " " });
                    match names.get(*k as usize) {
                        Some(n) => _ = write!(self.out, "{n}: "),
                        None => _ = write!(self.out, "{k}: "),
                    }
                    self.expr(f);
                }
                self.out.push_str(if fields.is_empty() { "}" } else { " }" });
            }
            ExprKind::Event { input, fields } => {
                let _ = write!(self.out, "event[{input}](");
                self.exprs(fields.as_ref());
                self.out.push(')');
            }
            ExprKind::Variant { ty, tag, fields } => {
                let vname = Self::variant_name(self.type_def_of(*ty), *tag);
                let _ = write!(self.out, "{}.{vname}", self.type_ref_name(*ty));
                if !fields.is_empty() {
                    self.out.push('(');
                    self.exprs(fields);
                    self.out.push(')');
                }
            }
            ExprKind::Array(es) => {
                self.out.push('[');
                self.exprs(es);
                self.out.push(']');
            }
            ExprKind::Repeat { elem, n } => {
                self.out.push('[');
                self.expr(elem);
                let _ = write!(self.out, "; {n}]");
            }
            ExprKind::Tuple(es) => {
                self.out.push('(');
                self.exprs(es);
                self.out.push(')');
            }
            ExprKind::EventRead(x, part) => {
                self.expr(x);
                let _ = write!(self.out, ".{part:?}");
            }
            ExprKind::Tag(x) => {
                self.out.push_str("tag(");
                self.expr(x);
                self.out.push(')');
            }
            ExprKind::Payload { base, tag, index } => {
                let vname = match self.m.tys.kinds().get(base.ty.index()) {
                    Some(TyKind::Enum(id)) => Self::variant_name(self.type_def_of(*id), *tag),
                    _ => tag.to_string(),
                };
                self.out.push_str("payload(");
                self.expr(base);
                let _ = write!(self.out, ", {vname}, {index})");
            }
            ExprKind::IfExpr { cond, then, else_ } => {
                self.out.push_str("if ");
                self.expr(cond);
                self.out.push(' ');
                self.block(then);
                self.out.push_str(" else ");
                self.block(else_);
            }
            // `exits { … } or { … }`: the arms in order, until one leaves.
            ExprKind::Exits { arms } => {
                self.out.push_str("exits");
                for (i, b) in arms.iter().enumerate() {
                    self.out.push_str(if i == 0 { " " } else { " or " });
                    self.block(b);
                }
            }
            ExprKind::Switch { scrutinee, arms, default } => {
                let names: Vec<String> = match self.m.tys.kinds().get(scrutinee.ty.index()) {
                    Some(TyKind::Enum(id)) => match self.type_def_of(*id).map(|d| &d.kind) {
                        Some(TypeDefKind::Enum { variants }) => variants.iter().map(|(n, _)| n.clone()).collect(),
                        _ => Vec::new(),
                    },
                    _ => Vec::new(),
                };
                self.out.push_str("switch ");
                self.expr(scrutinee);
                self.out.push_str(" {");
                self.indent += 1;
                for (tag, b) in arms {
                    self.nl();
                    match names.get(*tag as usize) {
                        Some(n) => self.out.push_str(n),
                        None => {
                            let _ = write!(self.out, "{tag}");
                        }
                    }
                    self.out.push_str(" => ");
                    self.block(b);
                }
                if let Some(b) = default {
                    self.nl();
                    self.out.push_str("_ => ");
                    self.block(b);
                }
                self.indent -= 1;
                self.nl();
                self.out.push('}');
            }
            ExprKind::Block(b) => self.block(b),
            // `build __i < 8 { … }`: of each `__i` below `n`, an element;
            // `build __i < 8 call { … }` of an expanded call (R-363).
            ExprKind::Build { var, n, body, call } => {
                self.out.push_str("build ");
                self.local(*var);
                let _ = write!(self.out, " < {n} {}", if *call { "call " } else { "" });
                self.block(body);
            }
            ExprKind::Move(p) => {
                self.out.push_str("move ");
                self.place(p);
            }
            ExprKind::RefOf(p) => {
                self.out.push_str("ref ");
                self.place(p);
            }
            ExprKind::Dup(p) => {
                self.out.push_str("dup ");
                self.place(p);
            }
            ExprKind::Panic { msg: id, shown, .. } => {
                match self.m.messages.get(id.0 as usize) {
                    Some(text) => {
                        let _ = write!(self.out, "panic({text:?}");
                    }
                    None => {
                        let _ = write!(self.out, "panic(<bad message {}>", id.0);
                    }
                }
                // The values a failed `assert` shows: `panic("assert a == 1"; a, 1:I32)`.
                if !shown.is_empty() {
                    self.out.push_str("; ");
                    self.exprs(shown);
                }
                self.out.push(')');
            }
        }
    }
}
