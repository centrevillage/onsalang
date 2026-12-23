//! The functions of the unit: the body of each, one [`FnEmitter`] for each,
//! and the helpers of the C text they write.

mod build;
mod dest;
mod expr;
mod place;
mod prim;
mod signature;
mod stmt;
mod text;

use std::cell::Cell;

use super::*;
use text::TEMP;

// ------------------------------------------------------------ functions

/// How a local is reached from C: by its name, or through the pointer of
/// that name (an `inout` or a borrowed parameter, an alias, `out`).
#[derive(Debug, Clone)]
struct LocalC {
    name: String,
    ptr: bool,
}

impl LocalC {
    /// Its C lvalue (`x`, `(*s)`, `(*out)`).
    fn lvalue(&self) -> String {
        if self.ptr { format!("(*{})", self.name) } else { self.name.clone() }
    }
}

pub(crate) struct FnEmitter<'a, 'm> {
    cx: &'a mut Cx<'m>,
    f: FnId,
    def: &'m FnDef,
    out: String,
    indent: usize,
    locals: HashMap<LocalId, LocalC>,
    split: HashMap<LocalId, Vec<String>>,
    saved_names: HashMap<LocalId, String>,
    saved: HashMap<LocalId, &'m Expr>,
    used_names: Scope,
    temps: u32,
    /// Whether the C names `out`, the local of the result (§12.7): else
    /// the body says `(void)out;`.
    out_named: Cell<bool>,
    /// The definition of the guarded twin, once the signature is known.
    guarded: Option<String>,
    /// The declarations the body reads ([`Self::unread_use`]).
    read: HashSet<Bound>,
    /// Copies omitted by assign_to, known once the body is emitted (R-653).
    omitted: HashSet<*const Expr>,
    /// The `Exits` around the statement, the innermost last: the label
    /// after it, named at its first `Leave` ([`Self::leave`]), and where
    /// the value of a `Leave` of it goes (none: nowhere).
    exits: Vec<(Option<String>, Option<Owned>)>,
    /// The labels of the `Exits` named: the next is `onsa__m` and one more.
    labels: u32,
    /// By the C loop around the statement, the innermost last: the flags
    /// of the jumps past it ([`Self::jump`]).
    loops: Vec<Vec<Jump>>,
    /// The environments of the closures the body makes, declared at its
    /// head, and their number ([`Self::region`]).
    regions: (String, u32),
}

/// A destination of [`dest::Dest`] kept: the value of a `Leave` goes to it.
type Owned = (String, CTy, Option<Place>);

/// The names of the flags: of a `break` and of a `continue` past a C loop.
const FLAGS: [&str; 2] = ["onsa__break", "onsa__continue"];

/// A jump past a C loop: whether a `break`, the bodies of loops it is past
/// after that one, and its flag.
struct Jump {
    brk: bool,
    n: u32,
    flag: String,
}

/// A declaration whose reads are counted: a statement, or a parameter.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Bound {
    Stmt(*const Stmt),
    Local(LocalId),
}

impl<'a, 'm> FnEmitter<'a, 'm> {
    pub fn new(cx: &'a mut Cx<'m>, f: FnId) -> Self {
        let def = cx.m.fn_(f);
        FnEmitter {
            cx,
            f,
            def,
            out: String::new(),
            indent: 1,
            locals: HashMap::new(),
            split: HashMap::new(),
            saved: def.saved_reads(),
            saved_names: HashMap::new(),
            used_names: Scope::default(),
            temps: 0,
            out_named: Cell::new(false),
            guarded: None,
            read: HashSet::new(),
            omitted: HashSet::new(),
            exits: Vec::new(),
            labels: 0,
            loops: Vec::new(),
            regions: (String::new(), 0),
        }
    }

    // -------------------------------------------------------- helpers

    fn line(&mut self, s: &str) {
        for _ in 0..self.indent {
            self.out.push_str("  ");
        }
        self.out.push_str(s);
        self.out.push('\n');
    }

    fn open(&mut self, s: &str) {
        self.line(s);
        self.indent += 1;
    }

    fn close(&mut self, s: &str) {
        self.indent -= 1;
        self.line(s);
    }

    /// `(void)x;` for a parameter or a binding the body never reads (S-288:
    /// an unused `let`, a pattern's binding, a `var` only assigned, a local
    /// whose comparisons Core folded), so the C has no `-Wunused-*`. The one
    /// place of that decision, of each declaration: a local a flow binds in
    /// several blocks may be read in some only (R-523).
    fn unread_use(&self, b: Bound, cname: &str) -> Option<String> {
        (!self.read.contains(&b)).then(|| format!("(void){cname};"))
    }

    fn omit_copy(&mut self, e: &Expr) {
        onsa_core::walk::built_expr(e, &mut |x| {
            self.omitted.insert(std::ptr::from_ref(x));
        });
    }

    /// The declarations `body` reads: a read is of the last declaration of
    /// its local met ([`built_decls`]), else of the local (a parameter), and
    /// so is the root of the place an alias names (`&g.a[i]` uses `g`) and
    /// of the place a `Move` takes; the
    /// root of a place written is not (C warns of a local set and not used).
    /// A scope that closes does not give back the one before: neither do the
    /// C names (`locals`), and Core reads no local out of its scope.
    fn count_reads(&mut self, body: &Block) {
        // V-39: a skipped copy contains just one Local under zero or
        // more fields. Ignore this occurrence, not other uses of the source.
        let recount = !self.omitted.is_empty();
        let previous = std::mem::take(&mut self.read);
        let mut skipped = std::mem::take(&mut self.omitted);
        if !self.def.no_fill.is_empty() {
            for s in &body.stmts {
                if let StmtKind::Let(l, e) = &s.kind
                    && self.def.skips_fill(*l)
                {
                    let mut root = e;
                    while let ExprKind::Field { base, .. } = &root.kind {
                        root = base;
                    }
                    skipped.insert(std::ptr::from_ref(root));
                }
            }
        }
        let mut last = HashMap::new();
        let mut read = |last: &HashMap<_, _>, l: &LocalId| {
            self.read.insert(last.get(l).copied().unwrap_or(Bound::Local(*l)));
        };
        built_decls(body, &mut |m| match m {
            Met::Expr(e) if skipped.contains(&std::ptr::from_ref(e)) => {}
            Met::Expr(Expr { kind: ExprKind::Local(l), .. }) => read(&last, l),
            Met::Expr(Expr { kind: ExprKind::Move(p) | ExprKind::Dup(p), .. }) => read(&last, &p.root()),
            Met::Expr(_) => {}
            Met::Decl(s, l) => {
                if let StmtKind::Alias(_, p) = &s.kind {
                    read(&last, &p.root());
                }
                last.insert(l, Bound::Stmt(s));
            }
        });
        // When recounting for parameters, a use through a home counts,
        // including the (void) already emitted for an unused binding.
        if !recount {
            return;
        }
        for h in &self.def.homes {
            if let Some(b) = last.get(&h.local)
                && (self.read.contains(b) || !previous.contains(b))
            {
                self.read.insert(Bound::Local(h.at.root()));
            }
        }
    }

    fn fresh_local(&mut self, l: LocalId) -> String {
        self.used_names.local(&self.def.locals[l.0 as usize].name, &self.cx.names.file)
    }

    fn flag(&mut self, k: usize) -> String {
        self.used_names.claim(FLAGS[k].into(), None)
    }

    fn temp(&mut self, ty: CTy) -> (String, String) {
        self.temps += 1;
        let name = self.used_names.claim(format!("{TEMP}{}", self.temps), None);
        let tn = self.cx.names.name(ty);
        (name, tn)
    }

    fn loc(&mut self, span: Span) -> String {
        self.cx.loc(span)
    }

    /// What `t` is, one level deep.
    fn kind(&self, t: CTy) -> &'m TyKind {
        self.cx.m.tys.kind(t)
    }

    fn local_ty(&self, l: LocalId) -> CTy {
        self.def.locals[l.0 as usize].ty
    }

    fn local(&self, l: LocalId) -> R<&LocalC> {
        self.out_named.set(self.out_named.get() || Some(l) == self.def.result_local());
        self.locals.get(&l).ok_or_else(|| internal("unknown local"))
    }

    /// Store `e` in local `l` of a storage of its own already: hoisted
    /// (R-481) or the result's (§12.7), as a value assigned to it.
    fn store_in(&mut self, l: LocalId, e: &Expr) -> R<()> {
        let target = self.locals.get(&l).ok_or_else(|| internal("unknown local"))?.lvalue();
        self.assign_to((&target, self.local_ty(l), Some(&Place::Local(l))), e)
    }
}

/// The suffix of the guarded twin of a function: what a `panic = "poison"`
/// wrapper calls after its `setjmp` (R-167). The twin is never inlined, so the
/// body's variables live in the twin's frame and not in the frame that
/// `longjmp` returns to (no gcc `-Wclobbered`, and nothing that the wrapper
/// changes after the `setjmp` is read after the `longjmp`, C11 §7.13.2.1).
pub(crate) const GUARDED_SUFFIX: &str = "__guarded";

/// A state the C backend cannot be in: an internal error (S-67), not E0200.
/// The driver's guard reports it with the function being emitted.
pub(crate) fn internal(msg: &str) -> Diagnostic {
    onsa_diag::internal::bug(None, format!("internal C backend error: {msg}"))
}
