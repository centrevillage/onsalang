//! The names of a body as a chain (§15.1, §4.5, §2.2): a chain of an
//! expression (`a.b.c`), the path of a hole of a string (§2.4), of a pattern
//! and of a struct literal. The head of a chain is a local, a parameter of
//! the heading (§4.5), in a flow body a builtin name of the flow (§2.2,
//! §11.4), or a name of the body of the module (`Modules::lookup`: the
//! prelude and the builtin types, the items, the names of the `use`), in
//! that order ([`Walker::head`]);
//! the elements after it are members of what the one before names
//! (`Modules::members`), up to a value, whose fields and methods are the
//! types stage's; after a type parameter, the members its bounds give. The
//! path of a pattern or a struct literal names an item of the module's names
//! alone.
//!
//! A name that is not found, or whose kind the place does not take, is the
//! error of the names stage that stops the walk of the body (§18.1); a name
//! the names stage holds as an error stops it with no diagnostic (S-692).

use onsa_diag::{Code, Diagnostic, Edit, Fix, Span, Stage};
use onsa_syntax::ast::{Ast, ExprId, ExprKind, Ident, PatId, Path, TypeArgList};
use onsa_syntax::constexpr::NameChain;
pub(super) use onsa_syntax::constexpr::{path_of, span_of};

use super::calls::Square;
use super::kinds::Want;
use super::{Fail, PatRes, PathRes, StructRes, W, Walker};
use crate::Analysis;
use crate::def::{Bound, GenericKind};
use crate::flow_names::FlowBuiltin;
use crate::names::{BuiltinMember, builtin_ty};
use crate::resolve::NameKind;
use crate::resolve::{Builtin, Entity, ResolveError};
use crate::slot::{Form, inside};
use crate::traits::{MAX, MIN, implies, member_note};
use crate::ty::{Ty, TyId};

/// What the types stage does with the end of a chain of names.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Place {
    /// A value, whose fields may follow.
    Value,
    /// The callee of `v.(x)`: as a value.
    DotCallee(ExprId),
    /// The callee of the call `.0` (`f(x)`, `a.m(x)`, `x.m!(y)`): its last
    /// name may be a method of the value before it, or an associated function.
    Callee(ExprId),
    /// The callee of the instance `.0` (`f~(x)`) of a flow body: its errors
    /// come before the `~` of `flow.rs` (§2.6, S-590, R-247). Outside a flow
    /// body the call is an E0821 before its callee (S-815).
    Instance(ExprId),
    /// The `[…]` of a callee after a field (`p.m[I32](1)`): the type
    /// arguments of a method or an index, which the types stage tells apart
    /// (§4.5); the walk records what it finds, but a method named through
    /// its type, neither of them (E0308).
    TypeOrValue,
}

/// The names of a chain from its head as the walk reads them (§4.5), with
/// the node of each in an expression ([`NameChain`]); none in a hole of a
/// string, a pattern or a struct literal, whose paths take no parentheses.
#[derive(Debug, Clone, Copy)]
pub(super) struct Names<'n> {
    pub segs: &'n [&'n Ident],
    nodes: &'n [ExprId],
}

impl<'n> Names<'n> {
    pub fn new(segs: &'n [&'n Ident], nodes: &'n [ExprId]) -> Names<'n> {
        Names { segs, nodes }
    }

    /// Its first `k` names.
    pub fn first(self, k: usize) -> Names<'n> {
        Names { segs: &self.segs[..k], nodes: &self.nodes[..k.min(self.nodes.len())] }
    }

    pub fn last(self) -> &'n Ident {
        self.segs[self.segs.len() - 1]
    }

    /// The node of its last name; none out of an expression.
    pub(super) fn node(self) -> Option<ExprId> {
        self.nodes.get(self.segs.len() - 1).copied()
    }

    /// Its span as written ([`NameChain::span`]): that of the node of its
    /// last name, with the parentheses of the names before it (`(K).x`) and
    /// its own (S-1316: a candidate that takes it off takes them too,
    /// `(main).other()` is `other()`); out of an expression, from its first
    /// name to its last.
    pub fn span(self, ast: &Ast) -> Span {
        self.node().map_or_else(|| span_of(self.segs), |e| ast.expr(e).span)
    }

    /// Where its first `k` names start as written, as the receiver of the
    /// name `k`: at the parentheses around that receiver, which may be those
    /// of its type arguments (`(Option::[I32]).None`), else [`Names::written`]
    /// of the first `k`. What a candidate that takes them off starts at
    /// (§3.1, S-1316 (b)).
    pub fn start_before(self, ast: &Ast, k: usize) -> u32 {
        match self.nodes.get(k).map(|&e| &ast.expr(e).kind) {
            Some(ExprKind::Field { base, .. }) => ast.expr(*base).span.start,
            _ => self.first(k).span(ast).start,
        }
    }

    /// Its path, of the span [`Names::span`].
    pub fn path(self, ast: &Ast) -> Path {
        Path { segments: self.segs.iter().map(|&s| s.clone()).collect(), span: self.span(ast) }
    }

    /// Its names, in a message ([`Path::dotted`]).
    pub fn dotted(self) -> String {
        path_of(self.segs).dotted()
    }
}

/// Where the head of a chain ends ([`Walker::head`]).
pub(super) enum Head {
    /// At what the walk does not look up further: a local, a parameter of
    /// the heading, a builtin name of a flow, or an error at the head.
    Done((Vec<PathRes>, Option<Fail>)),
    /// At an item of the module's names, and the type an alias or `Self`
    /// stands for (`Analysis::path_head`).
    Item(Entity, Option<TyId>),
    /// Found nowhere: the E0302 of [`Walker::not_found`].
    NotFound,
}

/// The function `panic` of the prelude (§9.2).
pub(super) const PANIC: Entity = Entity::Builtin(Builtin::Panic);

/// Whether the entity is a value at the place of a value: a function (of
/// an `extern` block too, a value of the error type), a constant, a variant
/// or `panic` ([`NameKind::is_value`]). The
/// fields and methods of a value follow it; a name after what is neither a
/// value nor a namespace has no members.
pub(crate) fn is_value(a: &Analysis, e: Entity) -> bool {
    NameKind::of(e, &a.defs).is_some_and(NameKind::is_value)
}

/// For E0413 only, borrow the signature of Float.from with the integer as
/// Self. Calls and values use the usual inference before reporting the error.
fn missing_conversion(a: &Analysis, typed: &mut crate::names::typed::Typed, len: usize) -> bool {
    if let Some(ResolveError::NotFound { name, .. }) = &typed.err
        && typed.reached.len() + 2 == len
        && let Some(to) = builtin_ty(a, typed.at)
        && crate::prim::integer_from(a, to, name)
        && let Some(d) = crate::traits::member(a, &[Bound::Float], name)
    {
        typed.reached.push(Entity::Member(d));
        typed.owner = Some(to);
        typed.err = None;
        true
    } else {
        false
    }
}

impl<'a> Walker<'a> {
    /// The records of the chain of names `e` ends at the place `place`, at
    /// the nodes of the names it resolves; a node that is no chain walks its
    /// children.
    pub(super) fn name_at(&mut self, e: ExprId, place: Place) -> W {
        let Some(NameChain { names: chain, lists }) = self.ast.chain(e) else {
            return match &self.ast.expr(e).kind {
                // A member after `[…]` (`Buf[F32].zeroed`, `ops[i].x`).
                ExprKind::Field { base, .. } if matches!(self.ast.expr(*base).kind, ExprKind::Index { .. }) => {
                    self.index(*base, Square::Member)
                }
                ExprKind::Index { .. } if matches!(place, Place::DotCallee(_)) => self.index(e, Square::DotCalled),
                // A field of a value that is no name (`f().x`).
                ExprKind::Path(_) | ExprKind::Field { .. } => self.exprs(self.ast.work_exprs(e)),
                // After a member of such a value (`f().m::[I32]`, S-977).
                ExprKind::TypeArgs { base, args } => {
                    self.name_at(*base, Place::Value)?;
                    let ExprKind::Field { name, .. } = &self.ast.expr(*base).kind else {
                        onsa_diag::internal::bug(Some(args.span), "type arguments after no name (E0002, §6.1)")
                    };
                    self.member_args(e, Names::new(&[name], &[]), args);
                    Ok(())
                }
                _ => self.expr(e),
            };
        };
        let (nodes, names): (Vec<ExprId>, Vec<&Ident>) = chain.iter().copied().unzip();
        self.listed = lists.clone();
        let (records, fail) = self.resolve(&names, &nodes, place);
        self.listed.clear();
        let fail = match lists.is_empty() {
            true => fail,
            false => self.lists((&nodes, &names), &lists, &records, fail),
        };
        for (&(e, _), r) in chain.iter().zip(records) {
            self.out.paths.insert(e, r);
        }
        if matches!(fail, Some(Fail::Held)) {
            self.out.held.insert(e);
            // In a constant expression, the names after it are read
            // (`Self::const_expr`).
            if self.in_const {
                self.const_held = true;
                return Ok(());
            }
        }
        fail.map_or(Ok(()), |f| Err(self.fail(f)))
    }

    /// The head of the chain `segs` (§4.5), in the one order of the names
    /// of a body: a local, a parameter of the heading, a builtin name of a
    /// flow, and a name of the module's names.
    pub(super) fn head(&mut self, segs: &[&Ident], nodes: &[ExprId], place: Place) -> Head {
        let head = segs[0];
        if let Some(b) = self.lookup(head).or_else(|| self.outer.get(&head.name).copied()) {
            return Head::Done((vec![PathRes::Local(b)], None));
        }
        if head.name == crate::names::SELF_VALUE {
            let d = Diagnostic::new(Stage::Names, Code::E0302, head.span, "`self` is only available inside a method");
            return Head::Done((Vec::new(), Some(Fail::Report(d.with_found(crate::names::SELF_VALUE)))));
        }
        match self.heading(head) {
            Some(PathRes::TypeParam(i)) => return Head::Done(self.type_param(i, segs, nodes, place)),
            Some(r) => return Head::Done((vec![r], None)),
            None => {}
        }
        let n = Names::new(segs, nodes);
        if let Some(f) = self.effect_var(n, Some(place)) {
            return Head::Done((Vec::new(), Some(f)));
        }
        if let Some(b) = self.flow_name(&head.name) {
            return Head::Done(self.flow_builtin(b, segs, place));
        }
        let starts = |k| n.start_before(self.ast, k);
        match self.a.path_head(self.m, (&n.path(self.ast), Some(&starts)), self.self_ty) {
            Ok((first, owner)) => Head::Item(first, owner),
            Err(ResolveError::Failed) => Head::Done((Vec::new(), Some(Fail::Held))),
            Err(ResolveError::NotFound { .. }) => Head::NotFound,
            Err(err) => Head::Done((Vec::new(), Some(Fail::Report(err.into_diagnostic())))),
        }
    }

    /// The records of the names of a chain, one for each element from its
    /// head to the last one the names stage resolves, and the error that
    /// stopped it. `nodes`: the expression of each element, none in a hole
    /// of a string (where a candidate writes no other form).
    pub(super) fn resolve(&mut self, segs: &[&Ident], nodes: &[ExprId], place: Place) -> (Vec<PathRes>, Option<Fail>) {
        let (first, owner) = match self.head(segs, nodes, place) {
            Head::Done(resolved) => return self.in_order(resolved, segs, nodes),
            Head::Item(first, owner) => (first, owner),
            Head::NotFound => {
                let head = segs[0];
                let d = self.a.missing_name(self.m, head, self.not_found(head), |first| {
                    let n = Names::new(segs, nodes);
                    let (records, fail) = self.after_head(n, place, first, None, false);
                    fail.is_none() && self.reads_call(first, place, nodes, records)
                });
                return (Vec::new(), Some(Fail::Report(d)));
            }
        };
        self.after_head(Names::new(segs, nodes), place, first, owner, true)
    }

    fn after_head(
        &self,
        n: Names,
        place: Place,
        first: Entity,
        owner: Option<TyId>,
        record: bool,
    ) -> (Vec<PathRes>, Option<Fail>) {
        let (a, segs) = (self.a, n.segs);
        // `panic` is called, and is no value (§6.1, S-887).
        if first == PANIC
            && !(segs.len() == 1 && matches!(place, Place::Callee(_) | Place::DotCallee(_) | Place::Instance(_)))
        {
            return (Vec::new(), Some(Fail::Report(self.panic_as_a_value(n))));
        }
        let mut typed = a.typed_members(first, owner, segs[1..].iter().copied(), self.def, record);
        let missing = missing_conversion(a, &mut typed, segs.len());
        let (err, owner, of) = (typed.err, typed.owner, typed.at);
        let mut out = Vec::new();
        let mut cur = first;
        for e in typed.reached {
            out.push(PathRes::Namespace(cur));
            cur = e;
        }
        // The element that is no member of `of` (the last reached, or the
        // type an alias there stands for), and whether it is the name of the
        // method of a call.
        let at = out.len() + 1;
        let method = matches!(place, Place::Callee(_) | Place::Instance(_)) && at + 1 == segs.len();
        // `Option.None`, `Result.Ok(1)`, `O.None` (S-607).
        let (variant, called) = match &err {
            Some(ResolveError::NotFound { .. }) => {
                // A method of a builtin type with a name after it is no value
                // either (`Str.len.zz`, as `P.get.zz`).
                let place = if at + 1 == segs.len() { place } else { Place::Value };
                let called = self.builtin_called(of, n.first(at + 1), place);
                (self.qualified_variant(n, at, (of, owner)), called)
            }
            _ => (None, None),
        };
        // The namespace a name is not found in has its record, before the
        // type arguments after it (`Wrap::[Nope].nope2`, `type_args.rs`).
        if let Some(ResolveError::NotFound { .. }) = err {
            out.push(PathRes::Namespace(cur));
        }
        let item = PathRes::Item { entity: cur, owner, missing };
        let fail = match err {
            // An alias of the error type stands for a failed name (§18.1, S-728).
            None if (record || a.decls.ordering.is_none()) && a.alias_type(cur).is_err() => Some(Fail::Held),
            // An item its flow does not generate (`Out`) is not found, whatever
            // its kind: the E0302 of the types stage (§11.6, S-1087).
            None if matches!(cur, Entity::Member(d) if a.not_generated(d).is_some()) => {
                out.push(item);
                None
            }
            None => {
                out.push(item);
                let kind = NameKind::of(cur, &a.defs);
                kind.and_then(|k| self.kind_fail(k, n, place)).or_else(|| self.method_form(cur, n, place))
            }
            // A value, or the receiver of a method (what is no value there
            // is the types stage's error, unless the check does not read it;
            // in a constant expression, the reader's E0417, S-967); a method
            // named through its type is no value whatever follows it.
            Some(ResolveError::NotANamespace { .. }) if is_value(a, cur) => {
                let method = self.method_form(cur, n.first(at), Place::Value);
                if method.is_none() {
                    out.push(item);
                }
                method
            }
            Some(ResolveError::NotANamespace { kind: Some(k), .. }) if !k.is_namespace() => {
                Some(Fail::Report(self.no_namespace(n.first(at + 1), k, cur)))
            }
            // What is no namespace before the method of a call (a namespace
            // with no such member is the E0302 below: `Alloc.x()`, R-300).
            Some(err @ ResolveError::NotANamespace { kind, .. })
                if method
                    && !kind.is_some_and(NameKind::is_namespace)
                    && !a.unread(self.m, &path_of(&segs[..=at]), &err) =>
            {
                out.push(item);
                None
            }
            Some(ResolveError::NotFound { .. }) if variant.is_some() => variant.map(Fail::Report),
            Some(ResolveError::NotFound { .. }) if called.is_some() => called,
            Some(err) => Some(self.no_member(err, n, place, (at, of, owner))),
        };
        // A chain held as an error has no record, as one held at its head
        // (`BodyNames`): the types stage stops at its head.
        if matches!(fail, Some(Fail::Held)) {
            out.clear();
        }
        (out, fail)
    }

    /// The chain `segs` from the type parameter `param`, a type (§15.1): the
    /// member after it is of its bounds (§3.3, [`crate::traits::member`]),
    /// as the member of a type is; a name its bounds do not give is not
    /// found, of a parameter whose bounds were all read (§18.1).
    fn type_param(&self, param: u32, segs: &[&Ident], nodes: &[ExprId], place: Place) -> (Vec<PathRes>, Option<Fail>) {
        let (head, n) = (vec![PathRes::TypeParam(param)], Names::new(segs, nodes));
        let Some(name) = segs.get(1) else {
            let kind = self.kind_fail(NameKind::Type, n, place);
            return (head, Some(kind.unwrap_or_else(|| Fail::Report(self.not_found(segs[0])))));
        };
        let g = &self.generics[param as usize];
        let GenericKind::Type { bounds, unknown, .. } = &g.kind else {
            onsa_diag::internal::bug(Some(name.span), "a type parameter of another kind");
        };
        let Some(member) = crate::traits::member(self.a, bounds, &name.name) else {
            if *unknown {
                return (Vec::new(), Some(Fail::Held));
            }
            let float = bounds.iter().any(|&b| implies(b, Bound::Float));
            let d = ResolveError::NotFound { name: name.name.clone(), span: name.span }.into_diagnostic();
            let d = match (float.then(|| self.float_min(n, 1, place)).flatten(), member_note(&g.name, &name.name)) {
                (Some(fix), _) => d.with_fix(fix),
                (None, Some(note)) => d.with_rule(note),
                (None, None) => d,
            };
            return (head, Some(Fail::Report(d)));
        };
        // Up to the member, a value, whose fields and methods may follow.
        let (at, place_at) = if segs.len() == 2 { (n, place) } else { (n.first(2), Place::Value) };
        let entity = Entity::Member(member);
        let kind = NameKind::of(entity, &self.a.defs);
        let fail =
            kind.and_then(|k| self.kind_fail(k, at, place_at)).or_else(|| self.method_form(entity, at, place_at));
        (vec![head[0].clone(), PathRes::BoundMember { param, member }], fail)
    }

    /// The error `err` of the name `at` of `n`, no member of `of` as written
    /// (`owner`): after a float type, with the candidate of `MIN`.
    fn no_member(
        &self,
        err: ResolveError,
        n: Names,
        place: Place,
        (at, of, owner): (usize, Entity, Option<TyId>),
    ) -> Fail {
        let segs = n.segs;
        let fail = match self.member_error(&path_of(&segs[..=at]), self.written(err, n.first(at + 1), owner)) {
            Fail::Report(d) => Fail::Report(match (self.a.default_note(of, &segs[at].name), of) {
                (Some(note), _) => d.with_rule(note),
                // S-1112: the E0302 of an absent `process_inplace` (R-480) is of the names stage.
                (None, Entity::Def(flow)) => self.a.with_ungenerated_notes(d, flow, &segs[at].name),
                (None, _) => d,
            }),
            fail => fail,
        };
        let float = builtin_ty(self.a, of).is_some_and(|t| matches!(self.a.types.get(t), Ty::Float(_)));
        match (fail, float.then(|| self.float_min(n, at, place)).flatten()) {
            (Fail::Report(d), Some(fix)) => Fail::Report(d.with_fix(fix)),
            (fail, _) => fail,
        }
    }

    /// The candidate of the E0302 of `MIN`, the name `at` of `n`, after a
    /// float type or a `T: Float`, `-F32.MAX` (§6.6), in parentheses where a
    /// prefix form takes them or after a `-` (`--` is no prefix, §3.1),
    /// before the parentheses of the type (`-(F32).MAX`): none of another
    /// name, at a place that takes no such form (a callee, a hole of a
    /// string), and in a constant expression of §4.5, which has no float.
    fn float_min(&self, n: Names, at: usize, place: Place) -> Option<Fix> {
        let (segs, ty) = (n.segs, n.first(at));
        let last = at + 1 == segs.len();
        if segs[at].name != MIN || self.in_const || (last && place != Place::Value) {
            return None;
        }
        let slot = inside(self.ast, self.root, *n.nodes.get(at)?)?.slot;
        let (head, name) = (ty.span(self.ast), segs[at].span);
        let wraps = slot.wraps(Form::Prefix) || self.text[..head.start as usize].ends_with('-');
        let (open, close) = if wraps { ("(-", ")") } else { ("-", "") };
        let text = format!("{open}{}.{MAX}{close}", self.src(head));
        let edits = vec![Edit::insert(head.file, head.start, open), Edit::replace(name, format!("{MAX}{close}"))];
        Some(Fix::new(format!("write `{text}`"), edits))
    }

    /// E0308 for `panic` at the place of a value, or with a name after it
    /// (`n`, §6.1): it has no type to be a value of.
    fn panic_as_a_value(&self, n: Names) -> Diagnostic {
        let message = "`panic` is no value: it can only be called";
        Diagnostic::new(Stage::Names, Code::E0308, n.span(self.ast), message).with_found(n.dotted()).with_rule(
            "call it as `panic(\"…\")`; a function value that panics is an anonymous function \
                 with its result type written, `fn(x: I32) -> I32 { panic(\"…\") }` (§6.1)",
        )
    }

    /// The error of a path that did not resolve (`err`): none for what the
    /// check does not read ([`Analysis::unread`]), else its diagnostic.
    fn member_error(&self, path: &Path, err: ResolveError) -> Fail {
        match self.a.unread(self.m, path, &err) {
            true => Fail::Held,
            false => Fail::Report(err.into_diagnostic()),
        }
    }

    /// E0302 for the head of a chain not found: one form wherever the chain
    /// is (a value, a callee, a hole, a constant expression).
    pub(super) fn not_found(&self, head: &Ident) -> Diagnostic {
        // S-1341: at the name alone, of a name in parentheses (`(nope)`) too.
        let d = ResolveError::NotFound { name: head.name.clone(), span: head.span }.into_diagnostic();
        if self.flow
            && let Some(block) = super::flow_forms::binding_block(self.ast, self.root, &head.name)
            && !block.contains(head.span.start)
        {
            return d.with_note(block, "this `let` is visible only inside this block (§11.2)");
        }
        d
    }

    /// E0302 for the variant of the prelude `path[at]` named through its
    /// type `of` (`Option.None`, `Result.Ok(1)`, `Option.None =>`; §4.1,
    /// S-607): the variants are names of the prelude, not members of the
    /// type. The candidate takes off the qualifier, and then reads the name
    /// of the prelude (none when an item clashes with it, an E0304, and in a
    /// constant expression, where a variant is no constant), with the type
    /// arguments of the qualifier after it (`None::[I32]`): those written
    /// after the type, or those of the type an alias stands for (`alias`).
    fn qualified_variant(&self, n: Names, at: usize, (of, alias): (Entity, Option<TyId>)) -> Option<Diagnostic> {
        let a = self.a;
        let name = n.segs[at];
        let variant = a.prelude.get(&name.name).copied()?;
        let (Entity::Def(ty), Entity::Variant(owner, _)) = (of, variant) else { return None };
        if ty != owner {
            return None;
        }
        let msg = format!("`{}` is a variant of the prelude, not a member of the type `{}`", name.name, a.def(ty).name);
        let d = Diagnostic::new(Stage::Names, Code::E0302, name.span, msg)
            .with_found(name.name.clone())
            .with_rule(format!("a variant of the prelude is written by its name alone (`{}`, §4.1)", name.name));
        let args = match (&self.listed[..], alias) {
            ([], None) => Some(String::new()),
            ([], Some(t)) => self.shown_args(t),
            (&[(k, x)], _) if k + 1 == at => match &self.ast.expr(x).kind {
                ExprKind::TypeArgs { args, .. } => Some(self.src(args.span)),
                _ => None,
            },
            _ => None,
        };
        let (Some(args), false) = (args, self.in_const) else { return Some(d) };
        let names = (&a.prelude, &a.defs, &a.builtin_key);
        let starts = |k| n.start_before(self.ast, k);
        Some(match a.modules.body_fix(self.m, (&n.path(self.ast), Some(&starts)), at, Some(variant), names) {
            Ok(fix) if args.is_empty() => d.with_fix(fix),
            Ok(fix) => {
                let edits = [fix.edits(), &[Edit::insert(name.span.file, name.span.end, &args)]].concat();
                d.with_fix(Fix::new(format!("write `{}{args}`", name.name), edits))
            }
            // An item that clashes with the name of the prelude (E0304).
            Err(_) => d,
        })
    }

    /// The type arguments of the type `t` an alias stands for, as written
    /// after a name (`::[I32]` of `Option[I32]`): none when one names a type
    /// the module does not see by its name, or is a type with an error (it
    /// has no text of a type: `type X = Option[Nope]`, `X.None`).
    fn shown_args(&self, t: TyId) -> Option<String> {
        let a = self.a;
        let Ty::Named(_, args) = a.types.get(t) else { return Some(String::new()) };
        let seen = |n: crate::DefId| a.modules.lookup(self.m, &a.def(n).name, &a.prelude) == Some(Entity::Def(n));
        let shown = (args.iter())
            .map(|&x| {
                let written =
                    a.types.named(x).into_iter().all(seen) && !a.types.mentions_param(x) && !a.types.has_error(x);
                written.then(|| a.display_type(x))
            })
            .collect::<Option<Vec<_>>>()?;
        Some(if shown.is_empty() { String::new() } else { format!("::[{}]", shown.join(", ")) })
    }

    /// The builtin name of a flow `name` is, in a flow body, where no item
    /// or `use` takes it (that one is an E0304, and held as an error).
    pub(super) fn flow_name(&self, name: &str) -> Option<FlowBuiltin> {
        let a = self.a;
        let found = a.modules.lookup(self.m, name, &a.prelude).is_some() || a.modules.held_as_error(self.m, name);
        FlowBuiltin::named(name).filter(|_| self.flow && !found)
    }

    /// A builtin name of a flow body alone at `segs` (§2.2, §11.4): the
    /// callee of a call (`prev~(x)`, `sample_rate()`; its mark is `flow.rs`'s,
    /// E0811, E0812); anywhere else, after it a `.` too (`prev.x~(x, 0.0)`,
    /// S-723), E0308 (S-720, the one place of its error in a body).
    fn flow_builtin(&self, b: FlowBuiltin, segs: &[&Ident], place: Place) -> (Vec<PathRes>, Option<Fail>) {
        let called = match place {
            Place::Instance(_) | Place::Callee(_) => segs.len() == 1,
            Place::Value | Place::DotCallee(_) | Place::TypeOrValue => false,
        };
        let fail = (!called).then(|| Fail::Report(b.misplaced(segs.iter().map(|s| s.span), self.text)));
        (vec![PathRes::FlowBuiltin(b)], fail)
    }

    /// The error `err` of the last name of `n` as written, when an alias or
    /// `Self` passed (`owner`): `Q.nope`, not the name of the type it stands
    /// for (W4-04 U6).
    fn written(&self, err: ResolveError, n: Names, owner: Option<TyId>) -> ResolveError {
        match err {
            ResolveError::NotFound { span, .. } if owner.is_some() => {
                ResolveError::NotFound { name: self.src(n.span(self.ast)), span }
            }
            err => err,
        }
    }

    /// The type or const parameter `name` of the heading.
    pub(super) fn heading(&self, name: &Ident) -> Option<PathRes> {
        let (i, g) = (0..).zip(self.generics).find(|(_, g)| g.name == name.name)?;
        self.a.note_use(g.span, name.span);
        match g.kind {
            GenericKind::Type { .. } => Some(PathRes::TypeParam(i)),
            GenericKind::Const(_) => Some(PathRes::ConstParam(i)),
            GenericKind::Effect => None,
        }
    }

    /// The E0308 of the effect row variable of the heading at the head of
    /// `segs`, a name that is neither a namespace nor a value (§15.1, §8.1):
    /// of a `.` after it, as in a heading (R-406), and of it alone at `place`
    /// (R-411); none for another path, and where `place` reads no value.
    fn effect_var(&self, n: Names, place: Option<Place>) -> Option<Fail> {
        let g = self.generics.iter().find(|g| g.name == n.segs[0].name && matches!(g.kind, GenericKind::Effect))?;
        let kind = NameKind::of_generic(&g.kind);
        match n.segs {
            [head, next, ..] => Some(Fail::Report(crate::sig::member_error(head, next, kind).into_diagnostic())),
            _ => self.kind_fail(kind, n, place?),
        }
    }

    /// The item a path of a pattern or a struct literal names, of the names
    /// of the module (as a type is named), and the type an alias or `Self`
    /// before it stands for; a path that ends at an alias or at `Self` names
    /// the type (`P { x }`, `Self { x }`). A name of a kind the place does
    /// not take (`want`) is E0308 (§15.1, §7): a struct literal and a struct
    /// pattern name a type, a path with fields after it a variant, and one
    /// with nothing after it a variant or a constant (the form of each is the
    /// types stage's).
    fn item(&mut self, path: &Path, want: Want) -> Result<(Entity, Option<TyId>, Entity), Fail> {
        let a = self.a;
        let segs: Vec<&Ident> = path.segments.iter().collect();
        let (head, n) = (segs[0], Names::new(&segs, &[]));
        // A builtin name of a flow in a pattern (`prev(z) =>`, S-720).
        if let Some(b) = self.flow_name(&head.name) {
            return Err(Fail::Report(b.misplaced(path.segments.iter().map(|s| s.span), self.text)));
        }
        // A type or const parameter in a pattern (S-185) or at the head of
        // a struct literal (`M { x: 1 }`, R-302).
        if let ([_], Some(r)) = (&segs[..], self.heading(head)) {
            let kind = if matches!(r, PathRes::ConstParam(_)) { NameKind::ConstParam } else { NameKind::Type };
            // A type parameter is a type, and no struct (`T { x: 1 }`).
            let no_struct = || Fail::Report(not_a_struct(head.name.clone(), head.span));
            return Err(self.want(kind, n, want).unwrap_or_else(no_struct));
        }
        if let Some(f) = self.effect_var(n, None) {
            return Err(f);
        }
        let (first, typed) = a.typed_path(self.def, path, self.self_ty).map_err(|err| {
            let missing = matches!(err, ResolveError::NotFound { .. });
            match self.member_error(path, err) {
                Fail::Report(d) if missing => Fail::Report(a.missing_name(self.m, head, d, |first| {
                    let typed = a.typed_members(first, None, &path.segments[1..], self.def, false);
                    self.item_after(path, n, want, first, typed).is_ok()
                })),
                f => f,
            }
        })?;
        self.item_after(path, n, want, first, typed)
    }

    fn item_after(
        &self,
        path: &Path,
        n: Names,
        want: Want,
        first: Entity,
        typed: crate::names::typed::Typed,
    ) -> Result<(Entity, Option<TyId>, Entity), Fail> {
        let (a, segs) = (self.a, n.segs);
        let error = |err| self.member_error(path, err);
        let at = typed.reached.len() + 1;
        match typed.err {
            // A pattern takes no type arguments (§4.5).
            Some(err @ ResolveError::NotFound { .. }) => match self.qualified_variant(n, at, (typed.at, None)) {
                Some(d) => Err(Fail::Report(d)),
                // An associated name of a builtin type (`F32.PI { x: 1 }`, R-302).
                None => {
                    let member = (at + 1 == segs.len())
                        .then(|| crate::names::builtin_member(a, typed.at, &segs[at].name))
                        .flatten();
                    match (member.and_then(|_| self.want(NameKind::Function, n, want)), member) {
                        (Some(f), _) => Err(f),
                        (None, Some(BuiltinMember::Missing { feature })) => {
                            Err(Fail::Report(self.missing_name(feature, n)))
                        }
                        (None, _) => Err(error(self.written(err, n.first(at + 1), typed.owner))),
                    }
                }
            },
            Some(err) => Err(error(err)),
            None => {
                let end = typed.reached.last().copied().unwrap_or(first);
                let (entity, owner) = match a.alias_type(end).map_err(error)? {
                    Some((ns, t)) => (ns, Some(t)),
                    // An alias of no struct: the types stage reads the alias.
                    None => (end, typed.owner),
                };
                // An item its flow does not generate (`Out`) is not found, whatever
                // its kind: the E0302 of the types stage (§11.6, S-1087).
                let absent = matches!(entity, Entity::Member(d) if a.not_generated(d).is_some());
                match NameKind::of(entity, &a.defs).filter(|_| !absent).and_then(|k| self.want(k, n, want)) {
                    Some(f) => Err(f),
                    None => Ok((entity, owner, end)),
                }
            }
        }
    }

    /// The member of the type parameter that the path `segs` of two names
    /// starts at, read as an expression reads it ([`Self::type_param`]), of
    /// the kind `want` takes. `None` for another path.
    fn bound_member(&self, segs: &[&Ident], want: Want) -> Option<Result<PatRes, Fail>> {
        let [head, _] = segs else { return None };
        let Some(PathRes::TypeParam(i)) = self.heading(head) else { return None };
        let (records, fail) = self.type_param(i, segs, &[], Place::Value);
        let Some(&PathRes::BoundMember { param, member }) = records.last() else {
            return fail.map(Err);
        };
        let kind = NameKind::of(Entity::Member(member), &self.a.defs);
        Some(match kind.and_then(|k| self.want(k, Names::new(segs, &[]), want)) {
            Some(f) => Err(f),
            None => Ok(PatRes::BoundMember { param, member }),
        })
    }

    /// The item the path of the pattern `p` names (§7).
    pub(super) fn ctor(&mut self, p: PatId, path: &Path, want: Want) -> W {
        let segs: Vec<&Ident> = path.segments.iter().collect();
        let found = match self.bound_member(&segs, want) {
            Some(found) => found,
            None => self.item(path, want).map(|(entity, owner, _)| PatRes::Ctor { entity, owner }),
        };
        match found {
            Ok(r) => {
                self.out.pats.insert(p, r);
                Ok(())
            }
            Err(f) => self.fail_at_let(f),
        }
    }

    /// The item the path of the struct literal `e` names, and its type
    /// arguments `lists` (§4.5): of the struct, after its name
    /// (`Pr::[U8] { a: 1 }`); after any other name (a module, `Self`), E0412.
    pub(super) fn struct_lit(&mut self, e: ExprId, path: &Path, lists: &[(usize, TypeArgList)], filled: bool) -> W {
        let (entity, owner, end) = self.item(path, Want::Type).map_err(|f| self.fail(f))?;
        self.out.structs.insert(e, StructRes { entity, owner });
        if let (true, Entity::Def(d) | Entity::Member(d)) = (filled, entity) {
            self.out.filled.insert(d);
        }
        self.struct_args(e, path, lists, end);
        Ok(())
    }
}

/// E0401 for the struct literal whose path `shown` at `span` names a type
/// that is no struct (`I32 { x: 1 }`, a type parameter `T { x: 1 }`; the form
/// in a kind, not E0308, §15.1, S-713).
pub(crate) fn not_a_struct(shown: String, span: Span) -> Diagnostic {
    let msg = format!("`{shown}` is not a struct");
    Diagnostic::new(Stage::Types, Code::E0401, span, msg).with_found(shown)
}
