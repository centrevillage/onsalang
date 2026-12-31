//! The calls of a body (§6.1, §15.1, §2.6): the form of a call that the
//! names of its callee decide, read from the form of the callee in the AST
//! and the records of the walk (A1): (i) a chain of names (`f(x)`,
//! `inc.(1)`), (ii) a chain of names with `[…]` after it (`ops[i](x)`),
//! (iii) anything else, whose form the syntax stage or the types stage
//! decides. A wrong form is the E0020 of a row of `onsa_syntax::foreign`
//! (`value_call`, `item_dot_call`, `indexed_value_call`, and
//! `type_args_square` of a `[…]` after an item or a type, called or not),
//! which stops the walk (§18.1).

use onsa_diag::internal::bug;
use onsa_diag::{Diagnostic, Edit, Fix, Span};
use onsa_syntax::ast::{Arg, Ast, CallKind, ExprId, ExprKind, Ident};
use onsa_syntax::foreign::{self, CALL_WITH_DOT, RowId, TYPE_ARGS_WITH_COLONS};

use super::kinds::value_call_fix;
use super::paths::{Place, path_of};
use super::type_args::Form;
use super::{Fail, PathRes, W, Walker};
use crate::Analysis;
use crate::DefId;
use crate::flow_names::FlowBuiltin;
use crate::resolve::{Callee, Entity, NameKind};

/// What the record of a callee is, as the forms of a call read it: the one
/// table of the values and the items of a call (§15.1, §6.1; A6, D-15).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Called {
    /// A value that is no unit variant: a local, a const parameter, a
    /// constant, a constant of a builtin type.
    Value,
    /// A unit variant (`None`, `E.A`), whose `E.A()` is the E0412 of the
    /// types stage (S-514).
    UnitVariant,
    /// What is called as `f(x)`: a function, an associated function, a
    /// function of a namespace, a variant with elements, an associated
    /// function of a builtin type.
    Item,
    /// A flow ([`Callee::Flow`]), called with `~` (§2.6).
    Flow(DefId),
    /// Anything else (a type, a module, a builtin name of a flow).
    Other,
}

impl Called {
    /// A value, a unit variant or not.
    pub(super) fn is_value(self) -> bool {
        matches!(self, Called::Value | Called::UnitVariant)
    }
}

/// Whether the entity is a variant with no elements.
fn unit_variant(a: &Analysis, e: Entity) -> bool {
    match e {
        Entity::Variant(d, i) => a.def(d).as_enum().is_some_and(|en| en.variants[i as usize].fields.is_empty()),
        _ => false,
    }
}

impl Walker<'_> {
    /// S-603: a function named as a value may be a missing local. For
    /// calls, run the usual form and flow checks on disposable records,
    /// without walking the arguments or registering an instance.
    pub(super) fn reads_call(&self, first: Entity, place: Place, nodes: &[ExprId], records: Vec<PathRes>) -> bool {
        if NameKind::of(first, &self.a.defs) == Some(NameKind::Function)
            && (nodes.len() != 1 || !matches!(place, Place::Callee(_) | Place::Instance(_)))
        {
            return false;
        }
        let e = match place {
            Place::Callee(e) | Place::Instance(e) | Place::DotCallee(e) => e,
            _ => return true,
        };
        let ExprKind::Call { callee, kind, .. } = self.ast.expr(e).kind else { return false };
        let mut trial = Walker::new(self.a, self.def, self.ast, self.text, (self.generics, self.self_ty, self.root));
        trial.flow = self.flow;
        trial.out.paths.extend(nodes.iter().copied().zip(records));
        trial.form(callee, kind).is_ok() && trial.call_mark(e, callee, kind).is_ok()
    }

    fn call_mark(&mut self, e: ExprId, callee: ExprId, kind: CallKind) -> W {
        match self.flow {
            true => self.flow_mark(e, callee, kind),
            false => self.call_outside(e, callee, kind, true),
        }
    }

    /// The call `e` (§6.1): its callee, the form of the call that the
    /// callee decides, then its arguments.
    pub(super) fn call(&mut self, e: ExprId, callee: ExprId, kind: CallKind, args: &[Arg]) -> W {
        if !self.flow {
            self.call_outside(e, callee, kind, false)?;
        }
        let place = match kind {
            CallKind::Value { .. } => Place::DotCallee(e),
            CallKind::Flow => Place::Instance(e),
            _ => Place::Callee(e),
        };
        let sites = self.type_sites.len();
        let indexed = self.ast.indexed(callee).map(|(head, _)| head);
        let whole = kind != CallKind::Plain || indexed.is_some();
        let outer = self.order.callee.replace((super::named(self.ast, indexed.unwrap_or(callee)), whole));
        match self.ast.indexed(callee) {
            Some((head, indices)) if !matches!(place, Place::DotCallee(_)) => {
                self.indexed_callee(callee, kind, head, &indices)?
            }
            _ => {
                self.name_at(callee, place)?;
                self.form(callee, kind)?;
            }
        }
        self.order.callee = outer;
        // The receiver of a method of a flow body, a function value (§11.2);
        // a `~` there is an E0812 of its callee (§2.6, S-811).
        if self.flow && kind != CallKind::Flow {
            self.function_receiver(callee, sites)?;
        }
        // The `~` after the names of the callee, before its arguments (R-286).
        self.call_mark(e, callee, kind)?;
        // The constant of a delay (`delay~(x, N)`, §11.4) and the N of a
        // modifier (`.down~(N)`, §11.9).
        let constant = match self.out.paths.get(&super::named(self.ast, callee)) {
            Some(PathRes::FlowBuiltin(FlowBuiltin::Delay(d))) => d.const_index(),
            _ => self.out.modifiers.get(&e).and_then(|m| m.modifier.ratio_op()).map(|_| 0),
        };
        // In a flow body, an `inout` or `move` argument is E0806 (R-342).
        // The past values an argument reads (§11.2, `flow_order.rs`).
        let reach = self.order.reach;
        let walked = (0..).zip(args).try_for_each(|(k, a)| {
            if self.flow {
                self.flow_arg(a)?;
                self.order.reach = self.arg_reach((e, callee, k), reach);
            }
            match Some(k) == constant {
                true => self.const_expr(a.expr),
                false => self.expr(a.expr),
            }
        });
        self.order.reach = reach;
        walked
    }

    /// What the record of a callee is ([`Called`]): of the kind of its name
    /// at the callee ([`NameKind::at_callee`]); a local is a value.
    pub(super) fn called(&self, r: &PathRes) -> Called {
        let a = self.a;
        let (kind, entity) = match r {
            PathRes::Local(_) => return Called::Value,
            PathRes::ConstParam(_) => (NameKind::ConstParam, None),
            PathRes::Item { entity, .. } => match NameKind::of(*entity, &a.defs) {
                Some(k) => (k, Some(*entity)),
                None => return Called::Other,
            },
            PathRes::BoundMember { member, .. } => match NameKind::of(Entity::Member(*member), &a.defs) {
                Some(k) => (k, None),
                None => return Called::Other,
            },
            _ => return Called::Other,
        };
        match (kind.at_callee(false), entity) {
            (Callee::Flow, Some(Entity::Def(d) | Entity::Member(d))) => Called::Flow(d),
            (Callee::Value, _) => Called::Value,
            (Callee::Called, Some(e)) if kind == NameKind::Variant && unit_variant(a, e) => Called::UnitVariant,
            (Callee::Called, _) => Called::Item,
            _ => Called::Other,
        }
    }

    /// The form (i) of the call of the chain of names `callee`: a value
    /// called as `f(x)` is the E0020 of the row `value_call` (a constant is
    /// found as the chain resolves, `kinds.rs`; a unit variant is the E0412
    /// of the types stage, S-514), and an item called with `.(` the E0020 of
    /// the row `item_dot_call` (a flow is no value there, E0308, S-816). A
    /// value called with `!(` is the types stage's (E0714, E0401, S-812),
    /// the E0806 of a flow body (`flow.rs`).
    fn form(&mut self, callee: ExprId, kind: CallKind) -> W {
        let Some(r) = self.out.paths.get(&super::named(self.ast, callee)) else { return Ok(()) };
        let span = self.ast.expr(callee).span;
        let d = match (kind, self.called(r)) {
            (CallKind::Plain, Called::Value) => self.call_form(RowId::ValueCall, span, value_call_fix(span)),
            (CallKind::Value { dot }, Called::Item) => {
                self.call_form(RowId::ItemDotCall, span, Self::without_dot(self.ast, callee, dot))
            }
            _ => None,
        };
        d.map_or(Ok(()), |d| Err(self.fail(Fail::Report(d))))
    }

    /// The candidate that calls the item `callee` written with `.(` (its `.` at
    /// `dot`) as `f(x)`: it takes off the `.`, up to its end, which may start
    /// the next line (§2.5), and the parentheses around the callee, which no
    /// name before `(` has (§3.1, S-1316: `(inc).(1)` is `inc(1)`).
    pub(super) fn without_dot(ast: &Ast, callee: ExprId, dot: Span) -> Fix {
        Fix::new("call the item without `.`", unwrapped(ast, callee, dot.end, ""))
    }

    /// The E0020 of the row `row` of a call at `span`, with the candidate
    /// `fix`. In a flow body the form a candidate writes is an E0806 (§11.2,
    /// S-811): a value called as `f(x)` has no candidate there, and an item
    /// called with `.(` is the E0806 of its `.(` (`flow.rs`). The one place of
    /// that judgment for the rows of a call.
    pub(super) fn call_form(&self, row: RowId, span: Span, fix: Fix) -> Option<Diagnostic> {
        match (self.flow, row) {
            (false, _) => Some(foreign::report(row, self.text, span, vec![fix])),
            (true, RowId::ItemDotCall) => None,
            (true, _) => Some(foreign::report(row, self.text, span, Vec::new())),
        }
    }

    /// The callee `ops[i]` whose head is `head`: after an item or a type,
    /// [`Self::square`]; a value there (the form (ii), a chain of names)
    /// called as `f(x)` is the E0020 of the row `indexed_value_call`, whose
    /// candidate calls it with `.(`, none when its indices, walked first,
    /// have an error of the names stage that the candidate would leave
    /// (`g[F32](x)`, §18.1, S-974). One `[…]` after a field (`p.m[I32](1)`)
    /// is the type arguments of a method or an index, which the types stage
    /// tells apart (§4.5).
    fn indexed_callee(&mut self, callee: ExprId, kind: CallKind, head: ExprId, indices: &[ExprId]) -> W {
        self.square(callee, (head, indices), Square::Called)?;
        let span = self.ast.expr(callee).span;
        if kind == CallKind::Plain && self.out.paths.get(&head).is_some_and(|r| self.called(r).is_value()) {
            let left = self.exprs(indices.iter().copied()).is_err() && matches!(self.failure, Some(Fail::Report(_)));
            let fix = Fix::insert(CALL_WITH_DOT, span.file, span.end, ".");
            let d = match left {
                true => Some(foreign::report(RowId::IndexedValueCall, self.text, span, Vec::new())),
                false => self.call_form(RowId::IndexedValueCall, span, fix),
            };
            if let Some(d) = d {
                return Err(self.fail(Fail::Report(d)));
            }
        }
        let typed = indices.len() == 1 && matches!(self.ast.expr(head).kind, ExprKind::Field { .. });
        match (typed, indices) {
            (true, &[i]) => self.type_or_value(i, true),
            _ => self.exprs(indices.iter().copied()),
        }
    }

    /// The one `[…]` `i` after a field (`top`), which the types stage reads
    /// as the type arguments of a method or as an index (§4.5): its names
    /// are taken as types or values, a type parameter alone too
    /// (`self.conv[T](x)`; the types stage's E0401 of an index), and so the
    /// other elements of a tuple or an array in it (`v.conv[(I32, I32)](1)`,
    /// the E0020 of no candidate of the types stage, S-974).
    fn type_or_value(&mut self, i: ExprId, top: bool) -> W {
        let ast = self.ast;
        match &ast.expr(i).kind {
            // In a tuple or an array, the E0308 of no value, as ever.
            ExprKind::Path(p) if self.form_of(p) == Form::Type(None) => {
                let Some(r) = self.heading(&p.segments[0]).filter(|_| top) else { return self.expr(i) };
                self.out.paths.insert(i, r);
                return Ok(());
            }
            ExprKind::Tuple(_) | ExprKind::Array(_) => {
                ast.work_exprs(i).into_iter().try_for_each(|x| self.type_or_value(x, false))?
            }
            ExprKind::Repeat { elem, len } => {
                self.type_or_value(*elem, false)?;
                self.const_expr(*len)?
            }
            _ if self.ast.chain(i).is_some() => return self.name_at(i, Place::TypeOrValue),
            _ => return self.expr(i),
        }
        self.out.diverging.note_expr(ast, i, false);
        Ok(())
    }

    /// The `[…]` `e` that is no callee, at `at` ([`Self::square`]), then its indices.
    pub(super) fn index(&mut self, e: ExprId, at: Square) -> W {
        let (head, indices) = self.ast.indexed(e).unwrap_or_else(|| bug(Some(self.ast.expr(e).span), "no `[…]`"));
        self.square(e, (head, &indices), at)?;
        self.exprs(indices)
    }

    /// The `[…]` `x` after `head` at `at`, and the names of `head`: after a
    /// chain of names that ends at an item called as `f(x)` or at a type,
    /// the E0020 of the row `type_args_square` (§4.5, §6.1, S-256, R-179),
    /// up to its last `]`. Its candidate puts `::` before its `[`, when there
    /// is one `[…]` ([`Self::fits_square`]) and it makes no other error of
    /// the names stage: a type only before a member (`Buf::[F32].zeroed(4)`,
    /// not called or a value), an item not called with `.(` (S-974). A type
    /// is read by its form, no value there (its E0308).
    fn square(&mut self, x: ExprId, (head, indices): (ExprId, &[ExprId]), at: Square) -> W {
        let names = self.ast.chain(head).filter(|c| c.lists.is_empty()).map(|c| c.names);
        let names: Vec<&Ident> = names.iter().flatten().map(|&(_, n)| n).collect();
        let Some(&last) = names.last() else { return self.name_at(head, Place::Value) };
        let (r, takes) = match self.form_of(&path_of(&names)) {
            Form::Type(Some(entity)) => (PathRes::item(entity, None), at == Square::Member),
            Form::Type(None) => (self.heading(last).unwrap_or_else(|| bug(None, "no parameter")), at == Square::Member),
            _ => {
                self.name_at(head, Place::Value)?;
                match self.out.paths.get(&head) {
                    // Not one whose heading a syntax error cut (S-59): no diagnostic.
                    Some(r) if self.called(r) == Called::Item && !self.cut(r, last) => {
                        (r.clone(), at != Square::DotCalled)
                    }
                    _ => return Ok(()),
                }
            }
        };
        let fits = takes && indices.len() == 1 && self.fits_square(&r, last, indices[0]);
        let end = self.ast.expr(head).span.end;
        let fixes = fits.then(|| Fix::new(TYPE_ARGS_WITH_COLONS, unwrapped(self.ast, head, end, "::")));
        let span = Span { start: end, ..self.ast.token(x) };
        let fixes = fixes.into_iter().collect();
        Err(self.fail(Fail::Report(foreign::report(RowId::TypeArgsSquare, self.text, span, fixes))))
    }
}

/// The edits that write `text` after the expression `e`, in place of what
/// is from its end to `end`, and take off the parentheses around it: of a
/// candidate that leaves `e` where a path of names is written, which takes
/// no parentheses (`(inc).(1)` is `inc(1)`, `(Wrap)[U8]` is `Wrap::[U8]`;
/// §3.1, S-1316 (b)). They change only the parentheses and what is between
/// them and `e` (§18.1).
pub(crate) fn unwrapped(ast: &Ast, e: ExprId, end: u32, text: &str) -> Vec<Edit> {
    let (outer, inner) = (ast.expr(e).span, ast.inside(e));
    let open = (outer.start < inner.start).then(|| Edit::delete(Span { end: inner.start, ..outer }));
    open.into_iter().chain([Edit::replace(Span { start: inner.end, end, ..outer }, text)]).collect()
}

/// Where a `[…]` after a chain of names is ([`Walker::square`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Square {
    /// The callee of `f(x)`, `f!(x)`, `f~(x)`.
    Called,
    /// The callee of `f.(x)`.
    DotCalled,
    /// Before a member (`Buf[F32].zeroed`).
    Member,
    Value,
}
