//! Effect-row consistency (T3-13, S-23, S-77, S-82; spec §8.1, §10, §12.2):
//! a body cannot use an effect its row lacks (E0601), at the first use of it
//! (S-783), `rt` or not, of every effect (S-97, `Record::lacking`). `test`
//! bodies get `Alloc` and `Random` from the runner (§8.5), and `const`
//! initializers `Alloc` from the compiler (§6.6). A row can have `Alloc` alone
//! in this version (D-08), so the E0601 of another effect has no fix.

use onsa_diag::hash::HashSet;
use onsa_diag::internal::bug;
use onsa_diag::{Code, Diagnostic, Edit, Fix, Span, Stage};
use onsa_syntax::ast::{Ast, ExprId, ExprKind, ItemKind, StmtKind, TypeKind};

use crate::binding::{Head, LitClass};
use crate::body::{BodyInfo, Copied, CopiedWhy, LocalId, RowFrom, generics_of};
use crate::def::{BodyKind, GenericKind};
use crate::drop_alloc::{Drop, Root, copy_would_free};
use crate::names::body::Origin;
use crate::resolve::Entity;
use crate::uses::{Record, Scope, Use, What, holds};
use crate::{Analysis, DefId, Package, module_of_def};

/// The E0601 of the bodies of `records` ([`crate::uses::records`]): for
/// each, one for each effect its row lacks.
pub(crate) fn check_all(pkg: &Package, a: &Analysis, records: &[Record]) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    for r in records {
        let _scope = onsa_diag::internal::item_scope(a.def(r.id).span);
        let lacking = r.lacking(a);
        let Some(module) = module_of_def(pkg, a, r.id).filter(|_| !lacking.is_empty()) else { continue };
        let lets = lets_of(a, &module.parsed.ast, r.id);
        diags.extend(
            lacking.into_iter().filter_map(|(scope, effect, u)| first_use(a, (module, r, &lets), scope, effect, u)),
        );
    }
    diags
}

/// The spans of the `let`s that are heads of the body of `id`, by their end
/// then their start: made once for its E0601 (R-465).
fn lets_of(a: &Analysis, ast: &Ast, id: DefId) -> Vec<Span> {
    let heads = a.bodies[&id].heads.keys();
    let mut lets: Vec<Span> =
        heads.filter_map(|h| if let Head::Let(s) = h { Some(ast.stmt(*s).span) } else { None }).collect();
    lets.sort_unstable_by_key(|s| (s.end, s.start));
    lets
}

/// The E0601 of `u`, the first use in `scope` of the body of `r` of
/// `effect`, which its row lacks: at the use (S-82, S-783), with the notes
/// of [`notes`]. Where the function is not `rt`, the fix inserts the effect
/// into the signature; an `rt` one cannot have `Alloc` (§10 rule 1), an
/// anonymous function, the body of a `par` (§7), a `test` and an initializer
/// have no fix (§8.1, S-1041),
/// nor an effect no row of the module can have (S-97, S-1054).
fn first_use(
    a: &Analysis,
    (module, r, lets): (&crate::Module, &Record, &[Span]),
    scope: &Scope,
    effect: DefId,
    u: &Use,
) -> Option<Diagnostic> {
    let (ast, text) = (&module.parsed.ast, &module.text);
    let def = a.def(r.id);
    let src = |span: Span| span.text_in(text).to_string();
    let name = &a.def(effect).name;
    let of = match (scope.closure, scope.par) {
        (Some(_), _) => "the anonymous function".into(),
        (_, Some(_)) => "the body of `par`".into(),
        (None, None) => format!("`{}`", def.name),
    };
    let message = format!(
        "{}: that needs `{name}`, which is not in the effect row of {of} (§8.1)",
        u.describe(a, (ast, r.id), &src)
    );
    let d = Diagnostic::new(Stage::Effects, Code::E0601, u.at, message).with_found(src(u.at));
    let d =
        notes(a, (ast, &src), (r, lets), (scope, effect), u).into_iter().fold(d, |d, (at, why)| d.with_note(at, why));
    let d = rules(a, r, scope, effect).into_iter().fold(d, |d, why| d.with_rule(why));
    let fixed = match a.body_kind(r.id) {
        Some(BodyKind::Fn(_)) => scope.is_body() && !scope.rt && a.effect_written(effect, def.module),
        Some(BodyKind::Test(_) | BodyKind::Initializer(_)) => false,
        // `records` reads no other (`root_of`).
        Some(BodyKind::Flow(_)) | None => bug(Some(def.span), "an E0601 of no body the effects stage reads"),
    };
    if !fixed {
        return Some(d);
    }
    // No fix where the name does not name the effect in the module (an item
    // of it, an E0304): the row would read that (§18.1, S-1060).
    if a.modules.lookup(def.module, name, &a.prelude) != Some(Entity::Def(effect)) {
        return Some(d);
    }

    // The fix (§18.1): into the row of the function where it has one (after
    // its last effect or its `{`, W3-02/b); else a row after the signature,
    // where a result that is a function type with no parentheses goes in
    // them, or the row would be its own (`-> (fn(I32) -> I32) uses {Alloc}`,
    // R-455, the rule of S-364 on the type as written).
    let decl = def.item.and_then(|it| match &ast.item(it).kind {
        ItemKind::Fn(f) => Some(f),
        _ => None,
    });
    let (title, file) = (format!("add `uses {{{name}}}`"), def.name_span.file);
    if let Some(row) = decl.and_then(|f| f.effects.as_ref()) {
        let (at, sep) = row.effects.last().map_or((row.span.start + 1, ""), |p| (p.span.end, ", "));
        return Some(d.with_fix(Fix::insert(title, file, at, format!("{sep}{name}"))));
    }
    let row = format!(" uses {{{name}}}");
    if let Some(t) = decl.and_then(|f| f.ret).map(|t| ast.ty(t))
        && t.parens == 0
        && matches!(t.kind, TypeKind::Fn { .. })
    {
        let edits = vec![Edit::insert(file, t.span.start, "("), Edit::insert(file, t.span.end, format!("){row}"))];
        return Some(d.with_fix(Fix::new(title, edits)));
    }
    let body_start = decl.and_then(|f| f.body).map_or(def.span.end, |b| ast.expr(b).span.start);
    let mut sig_end = body_start as usize;
    while sig_end > def.name_span.start as usize && text.as_bytes()[sig_end - 1].is_ascii_whitespace() {
        sig_end -= 1;
    }
    Some(d.with_fix(Fix::insert(title, file, sig_end as u32, row)))
}

/// The notes of the E0601 of `u` in `scope` of the body of `r` for `effect`,
/// all built here (§8.1 fixes what they show, not their text or order): (1)
/// of the scope and the effect; (2) the drop points away from where the value
/// is written, each place once (S-783 C1); (3) of the use: the first element that made a
/// literal owned (S-613), the type parameters `Copy` would free (S-1052);
/// of a binding dropped (or assigned as a whole), each consumption that
/// copied its value and why (S-1035); (4) the other uses of the effect in
/// the scope (R-83 (3)), and of a binding they drop, its copies (R-466 F3).
/// No bound on them: a use is in the notes of one report at most, and the
/// copies of a binding once in it, so all the notes are linear in the body. O(P log L + U + G + C) for P points, L
/// `let`s that are heads (`lets`, [`lets_of`]), U uses of the scope
/// ([`Record::of_scope`]), G type parameters, C copies (R-465).
fn notes(
    a: &Analysis,
    (ast, src): (&Ast, &dyn Fn(Span) -> String),
    (r, lets): (&Record, &[Span]),
    (scope, effect): (&Scope, DefId),
    u: &Use,
) -> Vec<(Span, String)> {
    let (mut notes, mut noted) = (Vec::new(), HashSet::default());
    let name = &a.def(effect).name;
    let alloc = a.alloc() == Some(effect);
    if let Some(c) = scope.closure {
        // No fix; a note of where its row comes from, of an expected type the
        // type alone (not where it was expected) (S-1041).
        let (e, fun) = (ast.expr(c), "the anonymous function");
        let fn_at = Span::new(e.span.file, e.span.start, e.span.start + 2);
        let ExprKind::Closure { body, .. } = &e.kind else { bug(Some(e.span), "a scope of no anonymous function") };
        let head = src(Span::new(e.span.file, e.span.start, ast.expr(*body).span.start));
        let write = match a.effect_written(effect, a.def(r.id).module) {
            true => format!("; write its row: `{} uses {{{name}}} {{ … }}`", head.trim_end()),
            false => String::new(),
        };
        let why = match scope.from {
            Some(RowFrom::Written) => format!("{fun} has the effect row it writes (§8.1)"),
            Some(RowFrom::Expected(t)) => {
                format!(
                    "{fun} has the effect row of the function type expected where it is, `{}` (§8.1)",
                    a.display_in(t, r.id)
                )
            }
            Some(RowFrom::Joining) => format!(
                "{fun} is a later branch of a merge, which takes no effect row from the one before, so its row is empty{write} (§4.7, §8.1)"
            ),
            // `Record::lacking` checks no use of it.
            Some(RowFrom::Unread) => bug(Some(fn_at), "an E0601 of an anonymous function whose row is not known"),
            Some(RowFrom::NoneExpected) | None => {
                format!("no function type is expected where {fun} is, so its effect row is empty{write} (§8.1)")
            }
        };
        notes.push((fn_at, why));
    } else if let Some(p) = scope.par {
        let head = crate::names::body::par_head(ast.expr(p).span, None);
        notes.push((head, "the body of `par` is checked with an empty effect row (§7)".into()));
    }
    if scope.rt && alloc {
        notes.push(rt_note(a, ast, r.id, scope.closure.or(scope.within), name));
    }
    if let What::Drop { drop, points } = &u.what {
        // Not where it is written: in or around its place (a temporary's,
        // a rest's), the end of the `let` that binds it to no name (S-1036).
        let discard = match drop {
            Drop::Discard { .. } => true,
            Drop::Local(..)
            | Drop::Rest { .. }
            | Drop::Value { .. }
            | Drop::IterRest { .. }
            | Drop::Temp { .. }
            | Drop::Overwrite { .. }
            | Drop::Unplaced { .. } => false,
        };
        let ends_let = |p: &Span| {
            let at = lets.partition_point(|s| s.end < p.start);
            lets[at..].iter().take_while(|s| s.end == p.start).any(|&s| holds(s, u.at))
        };
        let away =
            |p: &&Span| (p.end <= u.at.start || u.at.end <= p.start) && !(discard && p.is_empty() && ends_let(p));
        // A binding of a choice is dropped at the end of its arm once by each
        // alternative (`Q.A(b, n) | Q.B(n, b)`), the same place.
        let mut placed = HashSet::default();
        let points = points.iter().filter(away).filter(|&&p| placed.insert(p));
        notes.extend(points.map(|&p| (p, "dropped here".to_string())));
        if let Some(e) = first_owned(a, ast, r.id, drop) {
            let why = format!("`{}` is the first element that makes the literal owned (§5.4)", src(ast.expr(e).span));
            notes.push((ast.expr(e).span, why));
        }
        // A note, and the fix `uses {Alloc}` alone (S-1052).
        let generics = generics_of(a, r.id);
        for g in copy_would_free(a, r.id, drop).into_iter().map(|i| &generics[i]) {
            let dup = if matches!(g.kind, GenericKind::Type { dup: false, .. }) { " in place of `?Dup`" } else { "" };
            notes.push((
                g.span,
                format!("with the bound `Copy` on `{}`{dup}, its drop needs no `Alloc` (§12.2)", g.name),
            ));
        }
        notes.extend(copies(a, (ast, src), r.id, (drop, &mut noted)));
    }
    // In an `rt` function and an anonymous function too, of the scope alone (S-1050).
    for o in r.of_scope(u.scope).filter(|o| o.at != u.at && o.needs(a, effect)) {
        notes.push((o.at, format!("{}: it needs `{name}` too", o.describe(a, (ast, r.id), src))));
        if let What::Drop { drop, .. } = &o.what {
            notes.extend(copies(a, (ast, src), r.id, (drop, &mut noted)));
        }
    }
    notes
}

/// The note of `Alloc` (`name`) in an `rt` scope: what is `rt`, the
/// anonymous function `closure` (that a `par` is in too) or else the function
/// `id` (§10 rule 1, R-567).
fn rt_note(a: &Analysis, ast: &Ast, id: DefId, closure: Option<ExprId>, name: &str) -> (Span, String) {
    let (at, what) = match closure.map(|c| ast.expr(c).span) {
        Some(s) => {
            (Span::new(s.file, s.start, s.start + 2), "the anonymous function is `rt` by the type expected".into())
        }
        None => (a.def(id).name_span, format!("`{}` is `rt`", a.def(id).name)),
    };
    (at, format!("{what}, which cannot have `{name}` in its effect row (§10 rule 1)"))
}

/// The notes of each consumption in the body of `id` that copied the value
/// of the binding `drop` drops (S-1035, R-466: a local; the old value of a
/// binding assigned as a whole, the rest of one, of a `for` too, as the modes
/// stage records it) and did not move it, unless that binding is in `noted`
/// (each once in a report, S-783), each note once: linear in the copies.
fn copies(
    a: &Analysis,
    (ast, src): (&Ast, &dyn Fn(Span) -> String),
    id: DefId,
    (drop, noted): (&Drop, &mut HashSet<LocalId>),
) -> Vec<(Span, String)> {
    // A path assigned is S-1034's.
    let (Drop::Local(root, _)
    | Drop::Rest { root: Root::Local(root, _), .. }
    | Drop::Overwrite { root: Some(root), .. }
    | Drop::IterRest { root: Some(root), .. }) = *drop
    else {
        return Vec::new();
    };
    if !noted.insert(root) {
        return Vec::new();
    }
    let (info, mut seen) = (&a.bodies[&id], HashSet::default());
    (info.copied_of(root).iter()).flat_map(|c| copied((ast, src), info, c)).filter(|n| seen.insert(n.clone())).collect()
}

/// The notes of the consumption `c` that copied the value of the binding
/// `c.root` and did not move it (S-1035, R-466, §5.2, §5.4): why, by the
/// binding written (F4: and how it is of the root), and where it is used,
/// borrowed or held; of a borrow head whose value is the binding (through
/// parentheses), the head that moves it. No fix: which way to go is the
/// writer's.
fn copied((ast, src): (&Ast, &dyn Fn(Span) -> String), info: &BodyInfo, c: &Copied) -> Vec<(Span, String)> {
    let at = ast.expr(c.at).span;
    let copied = format!("`{}` is copied here and not moved", src(at));
    let name = &info.locals[c.root.0 as usize].name;
    let who = |b: LocalId| match b == c.root {
        true => format!("`{name}`"),
        false => format!("`{}` (a borrow of `{name}`)", info.locals[b.0 as usize].name),
    };
    let (why, by) = match c.why {
        CopiedWhy::After(u, b) => {
            (format!("{copied}, as {} is used after (§5.2)", who(b)), Some((u, "used after here".to_string())))
        }
        CopiedWhy::Loop(u, b) => (
            format!("{copied}, as the next iteration of the loop uses {} (§5.2)", who(b)),
            Some((u, "used here by the next iteration".to_string())),
        ),
        CopiedWhy::InCall(u, b) => (
            format!("{copied}, as another argument of the call borrows {} (§5.2)", who(b)),
            Some((u, "borrowed here".to_string())),
        ),
        CopiedWhy::Part => {
            (format!("{copied}: a path of an element is copied, and the drop of the whole `{name}` stays (§5.2)"), None)
        }
        CopiedWhy::Held(h) => {
            let (head, value) = (heading(h), ast.expr(h.value(ast).0).span);
            let head =
                if let Head::Match { .. } = h { format!("a guard of the {head}") } else { format!("the {head}") };
            let why = format!(
                "{copied}: {head} holds `{name}`, and a place a borrowed `for` or a guard holds is not moved from (§5.2)"
            );
            (why, Some((value, "held here".to_string())))
        }
        // The head by its kind and a note at its value (its text may be long, and a report has
        // the notes of many roots); how to move, of the binding itself, there.
        CopiedWhy::Head(h, own) => {
            let ((value, pat), head) = (h.value(ast), heading(h));
            let fix = match (own, h, pat) {
                (true, Head::Match { .. }, _) => format!("; `match move {name}` moves `{name}`"),
                (true, _, Some(p)) => {
                    format!("; `for {} in move {name}` moves the elements of `{name}`", src(ast.pat(p).span))
                }
                _ => String::new(),
            };
            let note = format!("the {head} borrows `{name}` here{fix}");
            (
                format!("{copied}: it is a borrow of `{name}`, from the {head} (§5.4)"),
                Some((ast.expr(value).span, note)),
            )
        }
    };
    // A use by the next iteration may be the consumption itself.
    let by = by.filter(|&(u, _)| u != at);
    std::iter::once((at, why)).chain(by).collect()
}

/// The word of the head `h`.
fn heading(h: Head) -> &'static str {
    match h {
        Head::Match { .. } => "`match`",
        Head::For(_) => "`for`",
        Head::Let(_) => "`let`",
    }
}

/// The notes with no place of the E0601 of `effect` in `scope` of the body
/// of `r`: of the row the compiler gives an initializer (§6.6, S-1055), and
/// of an effect no row of the module can have in this version (S-97, S-1054).
fn rules(a: &Analysis, r: &Record, scope: &Scope, effect: DefId) -> Vec<String> {
    let def = a.def(r.id);
    let mut rules = Vec::new();
    match a.body_kind(r.id) {
        Some(BodyKind::Initializer(_)) if scope.is_body() => {
            rules.push("an initializer has the effect row `{Alloc}` alone, which the compiler gives (§6.6)".into());
        }
        Some(BodyKind::Fn(_) | BodyKind::Test(_) | BodyKind::Initializer(_)) => {}
        Some(BodyKind::Flow(_)) | None => bug(Some(def.span), "an E0601 of no body the effects stage reads"),
    }
    if !a.effect_written(effect, def.module) {
        rules.push(match a.modules.lang.random() == Some(effect) {
            true => "`Random` is given in the body of a `test` alone in this version (§8.5, §11.8)".into(),
            false => "an effect row can have `Alloc` alone in this version (§8.1)".into(),
        });
    }
    rules
}

/// The first element that made the aggregate literal the drop `d` drops
/// owned (S-613, §5.4: `BodyInfo::lits`), through the literals in it it
/// made owned: of a value, a `let`, a `for` or a `match` head. None where the
/// value is no such literal, or its own type makes it owned.
fn first_owned(a: &Analysis, ast: &Ast, id: DefId, d: &Drop) -> Option<ExprId> {
    let mut e = match d {
        Drop::Local(l, _) => match a.names.get(&id)?.bindings[l.0 as usize].origin {
            Origin::Let(s) | Origin::For(s) => match &ast.stmt(s).kind {
                StmtKind::Let { init: e, .. } | StmtKind::For { iter: e, .. } => *e,
                _ => return None,
            },
            Origin::Arm { scrutinee, .. } => scrutinee,
            _ => return None,
        },
        Drop::Value { value, .. }
        | Drop::Temp { value, .. }
        | Drop::IterRest { iter: value, .. }
        | Drop::Unplaced { value, .. } => *value,
        Drop::Rest { .. } | Drop::Overwrite { .. } | Drop::Discard { .. } => return None,
    };
    let (lits, start) = (&a.bodies[&id].lits, e);
    while let Some(&LitClass::Owned { first }) = lits.get(&e)
        && first != e
    {
        e = first;
    }
    (e != start).then_some(e)
}
