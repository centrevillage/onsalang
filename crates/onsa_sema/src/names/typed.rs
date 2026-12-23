//! The types a path names by an alias or by `Self` (§4.4, §2.2, S-91,
//! S-595): an alias (`type P = Point`) and `Self` in the body of an `impl`
//! stand for their type, once, at the head of a path and after a module.
//! Its members are those of the type, which is the owner of what they name
//! (the type arguments of `type Samples = Buf[F32]`, of `Self` of
//! `impl[T] G[T]`). The one place of this question for a body, a constant
//! expression and a signature (D-15).

use onsa_diag::unsupported::Feature;
use onsa_syntax::ast::{Ident, Path};

use crate::def::{DefId, DefKind, DerivedFn, ModId};
use crate::resolve::{Builtin, Entity, NameKind, ResolveError};
use crate::ty::{Ty, TyId};
use crate::{Analysis, builtin};

/// What the elements after the head of a path name, through the types its
/// aliases and `Self` stand for.
pub(crate) struct Typed {
    /// What each element names, up to the first that is no member.
    pub reached: Vec<Entity>,
    /// The error of that element.
    pub err: Option<ResolveError>,
    /// The type the last alias or `Self` passed stands for.
    pub owner: Option<TyId>,
    /// What the element after the last reached is looked up in: the last
    /// reached (or the head), or the type an alias there stands for.
    pub at: Entity,
}

/// What a path names at its end ([`Analysis::path_end`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PathEnd {
    Entity(Entity),
    /// An associated name of the builtin type `of` the compiler's table has
    /// (`Option.unwrap`); std's (`F32.PI`, `Buf.zeroed`) are its members.
    Builtin {
        of: Entity,
        member: BuiltinMember,
    },
}

/// What an associated name of a builtin type is in the compiler's tables:
/// a method (`Option.unwrap`), called with `!` or not (the table has no
/// associated function; std's are members, `Buf.zeroed`), or a name of the
/// spec this version has not (`Str.from_utf8`, the E0200 of `feature`, R-294).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum BuiltinMember {
    Method { bang: bool },
    Missing { feature: Feature },
}

impl PathEnd {
    /// The kind of what it names, at `span`.
    pub(crate) fn kind(self, a: &Analysis, span: onsa_diag::Span) -> NameKind {
        match self {
            PathEnd::Entity(e) => NameKind::of_named(e, &a.defs, span),
            // Of the kind of §15.1: a method is a function.
            PathEnd::Builtin { .. } => NameKind::Function,
        }
    }

    /// Whether it is a method named through its type (`P.get`, `Str.len`),
    /// and whether it is called with `!` (an `inout self`, §6.2).
    pub(crate) fn method(self, a: &Analysis) -> Option<bool> {
        match self {
            PathEnd::Entity(Entity::Member(d)) => match &a.def(d).kind {
                DefKind::Fn(f) => f.self_mode.map(|_| f.takes_inout_self()),
                _ => None,
            },
            PathEnd::Builtin { member: BuiltinMember::Method { bang }, .. } => Some(bang),
            PathEnd::Builtin { .. } | PathEnd::Entity(_) => None,
        }
    }
}

/// Whether the item `entity` names is a callee whose signature is not
/// known: its heading a syntax error cut (S-260), or a function declared
/// with `self` outside an `impl` ([`self_outside_impl`]). Its value and its
/// call are of the error type, with no diagnostic (§18.1).
pub(crate) fn unknown_callee(a: &Analysis, entity: Entity) -> bool {
    matches!(entity, Entity::Def(d) | Entity::Member(d) if a.heading_failed(d)) || self_outside_impl(a, entity)
}

/// A function declared with `self` outside an `impl` (`fn f(self)`), whose
/// E0002 is its declaration's (§6.2): what names it sees a declaration with
/// an error, a value of the error type with no diagnostic (§18.1). A method
/// is a member of an `impl`, named through its type ([`PathEnd::method`]).
fn self_outside_impl(a: &Analysis, entity: Entity) -> bool {
    let (Entity::Def(d) | Entity::Member(d)) = entity else { return false };
    let def = a.def(d);
    def.owner.is_none() && def.as_fn().is_some_and(|f| f.self_mode.is_some())
}

impl Analysis {
    /// The namespace of the type `ty` an alias or `Self` stands for: a
    /// struct, an enum or a type a flow generates by its def, a builtin type;
    /// none for a type with no members (a tuple, an array, a function, a
    /// type parameter) and for the error type. An alias of one has no
    /// members either, so its `A.default()` is an E0302 (§4.4, S-912).
    fn type_namespace(&self, ty: TyId) -> Option<Entity> {
        match self.types.get(ty) {
            Ty::Named(d, _) => Some(Entity::Def(*d)),
            Ty::Builtin(b, _) => Some(Entity::Builtin(Builtin::Generic(*b))),
            Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Char => Some(Entity::Builtin(Builtin::Scalar(ty))),
            _ => None,
        }
    }

    /// The note of the E0302 of the member `name` of `of`, `A.default()` of
    /// an alias of a tuple, an array or `()` (§4.4, §6.3, S-912).
    pub(crate) fn default_note(&self, of: Entity, name: &str) -> Option<&'static str> {
        let Entity::Def(d) = of else { return None };
        let DefKind::Alias(t) = self.def(d).kind else { return None };
        let parts = matches!(self.types.get(t), Ty::Tuple(_) | Ty::Array(..) | Ty::Unit);
        (parts && name == DerivedFn::Default.name()).then_some(
            "a tuple, an array and `()` have no members, nor an alias of one: their default value is a literal \
             (`(0.0, 0)`, `[0.0; N]`, `()`), or `T.default()` of a type parameter (§4.4, §6.3)",
        )
    }

    /// The type the alias `e` stands for, by its namespace: none for what is
    /// no alias, or an alias of a type with no members (`type T2 = (F32,
    /// F32)`, whose `T2.x` has none). `Err(Failed)` for an alias of the error
    /// type, whose declaration has the error (§18.1).
    pub(crate) fn alias_type(&self, e: Entity) -> Result<Option<(Entity, TyId)>, ResolveError> {
        let Entity::Def(d) = e else { return Ok(None) };
        let DefKind::Alias(t) = self.def(d).kind else { return Ok(None) };
        // Read as the order of the declarations lowers: only once lowered.
        if self.decls.ordering.is_some() && self.decls.lowered.get(&d) != Some(&true) {
            onsa_diag::internal::bug(Some(self.def(d).name_span), "an alias read before the order lowered it");
        }
        match self.type_namespace(t) {
            Some(ns) => Ok(Some((ns, t))),
            None if matches!(self.types.get(t), Ty::Error) => Err(ResolveError::Failed),
            None => Ok(None),
        }
    }

    /// The head of `path` outside a `use`, and the type it stands for: `Self`
    /// (§2.2, S-595) in the body of an `impl`, whose type is `self_ty` (with
    /// the `impl`'s own type parameters), by its namespace, and out of one
    /// E0302; else a name of the body of `from`. An `impl` of a type with no
    /// members has its error at its heading (held here).
    pub(crate) fn path_head(
        &self,
        from: ModId,
        (path, starts): super::lookup::Written,
        self_ty: Option<TyId>,
    ) -> Result<(Entity, Option<TyId>), ResolveError> {
        let head = &path.segments[0];
        if super::is_self_type(&head.name) {
            let Some(t) = self_ty else { return Err(ResolveError::SelfOutsideImpl { span: head.span }) };
            return self.type_namespace(t).map(|ns| (ns, Some(t))).ok_or(ResolveError::Failed);
        }
        match self.modules.lookup(from, &head.name, &self.prelude) {
            Some(e) => {
                self.note_entity(e, head.span);
                Ok((e, None))
            }
            None => Err(self.modules.head_error(from, (path, starts), (&self.prelude, &self.defs, &self.builtin_key))),
        }
    }

    /// Keep the alias before expansion loses it, including a path ending
    /// at the alias itself (a type, a struct literal or a pattern).
    fn note_alias(&self, by: DefId, e: Entity) {
        if let Entity::Def(d) = e
            && matches!(self.def(d).kind, DefKind::Alias(_))
        {
            self.alias_reads.borrow_mut().entry(by).or_default().push(d);
        }
    }

    /// The members of the elements `segs` after `head` (as
    /// [`crate::resolve::Modules::members`]), where an alias stands for its
    /// type; `owner` is the type `head` stands for already (`Self`,
    /// [`Self::path_head`]).
    pub(crate) fn typed_members<'i>(
        &self,
        head: Entity,
        owner: Option<TyId>,
        segs: impl IntoIterator<Item = &'i Ident>,
        by: DefId,
        record: bool,
    ) -> Typed {
        if record {
            self.note_alias(by, head);
        }
        let names = (&self.prelude, &self.defs, &self.builtin_key);
        let mut t = Typed { reached: Vec::new(), err: None, owner, at: head };
        for seg in segs {
            // A speculative use is not an edge of the declaration order.
            // An alias it passes may only have its name yet (S-603).
            if !record
                && self.decls.ordering.is_some()
                && let Entity::Def(d) = t.at
                && let Some(ns) = self.decls.heads.get(&d)
            {
                let Some(ns) = ns else {
                    t.err = Some(ResolveError::Failed);
                    return t;
                };
                t.at = *ns;
            } else {
                match self.alias_type(t.at) {
                    Ok(Some((ns, ty))) => (t.at, t.owner) = (ns, Some(ty)),
                    Ok(None) => {}
                    Err(err) => {
                        t.err = Some(err);
                        return t;
                    }
                }
            }
            match self.modules.member(t.at, seg, self.def(by).module, names) {
                Ok(next) => {
                    if record {
                        self.note_alias(by, next);
                        self.note_entity(next, seg.span);
                    }
                    t.reached.push(next);
                    t.at = next;
                }
                Err(err) => {
                    t.err = Some(err);
                    return t;
                }
            }
        }
        t
    }

    /// A path outside a `use`: its head ([`Self::path_head`]), whose error
    /// it is, then its members.
    pub(crate) fn typed_path(
        &self,
        by: DefId,
        path: &Path,
        self_ty: Option<TyId>,
    ) -> Result<(Entity, Typed), ResolveError> {
        let (head, owner) = self.path_head(self.def(by).module, (path, None), self_ty)?;
        Ok((head, self.typed_members(head, owner, &path.segments[1..], by, true)))
    }

    /// What `path` outside a body names (a type, a bound, an effect row, a
    /// constant expression): [`Self::typed_path`] to its end, where an
    /// associated name of a builtin type the compiler's table has is found
    /// with what it is ([`builtin_member`]). The error of what it does not
    /// find.
    pub(crate) fn path_end(&self, by: DefId, path: &Path, self_ty: Option<TyId>) -> Result<PathEnd, ResolveError> {
        let (head, typed) = self.typed_path(by, path, self_ty)?;
        self.end_after(path, head, typed)
    }

    /// An error in a heading. Only an unknown first name can be supplied
    /// by a `use`; a member or a type parameter's member cannot.
    pub(crate) fn heading_error(
        &self,
        by: DefId,
        path: &Path,
        err: ResolveError,
        want: NameKind,
    ) -> onsa_diag::Diagnostic {
        let head = &path.segments[0];
        if !matches!(&err, ResolveError::NotFound { span, .. } if *span == head.span) {
            return err.into_diagnostic();
        }
        self.missing_name(self.def(by).module, head, err.into_diagnostic(), |first| {
            let typed = self.typed_members(first, None, &path.segments[1..], by, false);
            self.end_after(path, first, typed).is_ok_and(|end| end.kind(self, path.span) == want)
        })
    }

    fn end_after(&self, path: &Path, head: Entity, typed: Typed) -> Result<PathEnd, ResolveError> {
        let Some(err) = typed.err else {
            return Ok(PathEnd::Entity(typed.reached.last().copied().unwrap_or(head)));
        };
        let at = typed.reached.len() + 1;
        if let ResolveError::NotFound { .. } = err {
            match builtin_member(self, typed.at, &path.segments[at].name) {
                Some(member) if at + 1 == path.segments.len() => return Ok(PathEnd::Builtin { of: typed.at, member }),
                // A member with a name after it (`Str.len.zz`),
                // as `P.get.zz` and `P.N.x`.
                Some(_) => {
                    let (name, span) = (path.segments[at].name.clone(), path.segments[at + 1].span);
                    return Err(ResolveError::NotANamespace { name, span, kind: Some(NameKind::Function) });
                }
                None => {}
            }
        }
        match err {
            // As written, when an alias or `Self` passed (`Self.nope`, not the
            // name of the type it stands for; W4-04 U6).
            ResolveError::NotFound { span, .. } if typed.owner.is_some() => {
                let names = path.segments[..=at].iter().map(|s| s.name.as_str());
                Err(ResolveError::NotFound { name: names.collect::<Vec<_>>().join("."), span })
            }
            err => Err(err),
        }
    }
}

/// The builtin type `of` names, by its key (a generic type by its own).
pub(crate) fn builtin_ty(a: &Analysis, of: Entity) -> Option<TyId> {
    match of {
        Entity::Builtin(Builtin::Scalar(t)) => Some(t),
        Entity::Builtin(Builtin::Generic(g)) => a.builtin_key.get(&g).copied(),
        _ => None,
    }
}

/// What the associated name `name` of the builtin type `of` is in the
/// compiler's tables (§15.1): a method or a name this version has not
/// ([`builtin::missing`]); none of a name they have not (std's members,
/// `F32.PI`, `Str.len`, `Option.unwrap`, are found before it is asked). The
/// one place of this question (D-15).
pub(crate) fn builtin_member(a: &Analysis, of: Entity, name: &str) -> Option<BuiltinMember> {
    let ty = builtin_ty(a, of)?;
    let (form, feature) = builtin::missing(&a.types, ty, name)?;
    Some(match form {
        builtin::Form::Method => BuiltinMember::Method { bang: false },
        builtin::Form::Function => BuiltinMember::Missing { feature },
    })
}
