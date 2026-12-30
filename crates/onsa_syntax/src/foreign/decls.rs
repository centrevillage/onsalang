//! The rows of the declarations, statements and attributes of other languages
//! (`let mut`, `loop`, `proc`, `#[…]` and `#[derive]`, `pub(crate)`).

use std::collections::HashSet;

use super::spaces::{marked_name, with_mark};
use super::*;
use crate::kinds::KIND_CONSTRAINTS;

/// `let mut x` of Rust: `var x` (§5.1).
pub(super) fn let_mut(c: &Cursor) -> Option<Hit> {
    if c.kind(c.at) != TokenKind::Ident || c.top() != Some(NodeKind::LetStmt) {
        return None;
    }
    let m = c.before(c.at).filter(|&m| c.mut_word(m))?;
    let l = c.before(m).filter(|&l| c.kind(l) == TokenKind::KwLet)?;
    let span = c.file_span(c.span(l).start, c.span(m).end);
    let fix = Fix::new(
        "write `var`",
        vec![Edit::replace(c.span(l), "var"), Edit::delete(c.file_span(c.span(m).start, c.span(c.at).start))],
    );
    hit(span, vec![fix])
}

/// `loop { }` of Rust: `while true { }` (§7). `loop` alone is a statement,
/// and the parser fails at its `{`.
pub(super) fn endless_loop(c: &Cursor) -> Option<Hit> {
    if c.kind(c.at) != TokenKind::LBrace
        || c.top() != Some(NodeKind::Block)
        || !matches!(c.closed, [(NodeKind::PathExpr, _), (NodeKind::ExprStmt, _)])
    {
        return None;
    }
    let l = c.before(c.at).filter(|&l| c.is_ident(l, "loop"))?;
    hit(c.span(l), vec![Fix::replace("write `while true`", c.span(l), "while true")])
}

/// `proc name` (the older keyword) among the items of a module: `flow name`
/// (§11). In a list of members a flow is not a member (the general E0002).
pub(super) fn proc(c: &Cursor) -> Option<Hit> {
    if !c.is_ident(c.at, "proc")
        || c.top() != Some(NodeKind::Item)
        || c.open_at(1).is_none_or(|o| o.0 != NodeKind::SourceFile)
        || c.kind(c.at + 1) != TokenKind::Ident
    {
        return None;
    }
    hit(c.span(c.at), vec![Fix::replace("write `flow`", c.span(c.at), "flow")])
}

/// The name of the attribute of Rust and of the old version that derives
/// traits (`#[derive(…)]`, `@derive(…)`), whose form is the head of a struct
/// or an enum ([`derive`]).
const DERIVE: &str = "derive";

/// The rows [`hash_attribute`] names ([`super::Matcher::many`]).
pub(super) const HASH_ATTRIBUTE_ROWS: &[RowId] =
    &[RowId::HashAttribute, RowId::HashAttributeNoCandidate, RowId::HashAttributeUnfixable, RowId::LinkAttribute];

/// `#[name(...)]` of Rust: `@name(...)` (§6.5), when the attribute of Onsa
/// that it spells goes in its place (the table of the attributes,
/// [`crate::attrs::accepts`]; `#[repr(C)]` is `@repr(c)`, the same value
/// spelled otherwise, S-463); `#[derive(…)]` is the head of a struct or an
/// enum ([`derive`]). Any other is the row with no candidate (`#[inline]`,
/// `#[repr(rust)]`, a derive on a fn, S-483), and one whose candidate cannot
/// be made as it is written is the row of its own (a derive whose names or
/// head do not read, one not closed on its line). In the head of a
/// declaration, one that closes on its line is read on after (§18.1, S-435)
/// and the parser asks about it when it has read the head, at the place of
/// the declaration (`c.place`, `c.declaration`; [`super::at_heading_hash`]).
/// At a flow input, field or variant (the node opened at the `#`), the
/// parser fails at it.
/// After an item on its line, a `#[` before an item starts the next one,
/// whose line the general E0002 makes (S-401, [`Want::LineEnd`]).
pub(super) fn hash_attribute(c: &Cursor) -> Option<(RowId, Hit)> {
    if c.want == (Want::LineEnd { breaks: true }) {
        return None;
    }
    hash_attribute_in(c, false)
}

/// [`hash_attribute`], `head_failed` when the parser asks about it after the
/// head of a declaration that began and failed (`pub(crate struct`): no
/// place is known, and the form cannot be written out as it stands. Where
/// no declaration is (`#[inline]` before a `let`), the place has no Onsa
/// form of it (W3-08).
pub(super) fn hash_attribute_in(c: &Cursor, head_failed: bool) -> Option<(RowId, Hit)> {
    use crate::attrs::Place;
    if c.kind(c.at) != TokenKind::Hash || c.kind(c.at + 1) != TokenKind::LBracket {
        return None;
    }
    let close = crate::scan::closing_on_line(c.tokens, c.at + 1);
    let end = close.map_or(c.span(c.at + 1).end, |e| c.span(e).end);
    let span = c.file_span(c.span(c.at).start, end);
    let found = |row, fixes, note| Some((row, Hit::new(span, fixes).with_note(note)));
    let no_form = || found(RowId::HashAttributeNoCandidate, Vec::new(), None);
    let unfixable = || found(RowId::HashAttributeUnfixable, Vec::new(), None);
    let unread = c.open_at(0).is_some_and(|o| o.1 == c.span(c.at).start);
    let opened_in =
        |outer: &[NodeKind]| unread && outer.iter().enumerate().all(|(n, &k)| c.open_at(n).is_some_and(|o| o.0 == k));
    let place = c
        .place
        .or_else(|| opened_in(&[NodeKind::Param, NodeKind::ParamList, NodeKind::Flow]).then_some(Place::FlowInput))
        .or_else(|| opened_in(&[NodeKind::Name, NodeKind::Field]).then_some(Place::Field))
        .or_else(|| opened_in(&[NodeKind::Name, NodeKind::Variant]).then_some(Place::Variant));
    let Some(e) = close else {
        // Not closed on its line: in the head of a declaration, the head
        // is not read on (§18.1, S-435), so its place is not known.
        let attribute_place = place.is_some() || opened_in(&[NodeKind::Attr, NodeKind::Item]);
        return if attribute_place { unfixable() } else { no_form() };
    };
    let Some(place) = place else { return if head_failed { unfixable() } else { no_form() } };
    if c.kind(c.at + 2) != TokenKind::Ident {
        return no_form();
    }
    let name = c.src(c.at + 2);
    if let Some(hit) = c.declaration.filter(|_| name == LINK).and_then(|decl| link(c, decl, e)) {
        return Some((RowId::LinkAttribute, hit));
    }
    if name == DERIVE {
        let Some(decl) = c.declaration.filter(|&d| derives(c, d)) else { return no_form() };
        return match derive(c, decl, c.at + 3, e - 1, e) {
            Some((fix, note)) => found(RowId::HashAttribute, vec![fix], note),
            None => unfixable(),
        };
    }
    // The sole value, as the table reads it of an attribute of Onsa
    // ([`crate::attrs::sole_value`]), in the parentheses right before the `]`.
    let args = c.kind(c.at + 3) == TokenKind::LParen;
    let value = args
        .then(|| closing(c, c.at + 3))
        .flatten()
        .filter(|&shut| c.sig_after(shut) == e)
        .and_then(|shut| crate::attrs::sole_value(c.tokens, c.at + 3, shut));
    let mut edits =
        vec![Edit::replace(c.file_span(c.span(c.at).start, c.span(c.at + 1).end), "@"), Edit::delete(c.span(e))];
    if args
        && value.is_none()
        && crate::attrs::attribute(name).is_some_and(|a| !matches!(a.args, crate::attrs::Args::Free))
    {
        return no_form();
    }
    if !crate::attrs::accepts(name, value.map(|v| c.src(v)), place) {
        // A value spelled otherwise (`C` for `c`): the same value, written as Onsa does.
        let lower = value.map(|v| c.src(v).to_lowercase());
        match (value, lower) {
            (Some(v), Some(l)) if crate::attrs::accepts(name, Some(&l), place) => {
                edits.push(Edit::replace(c.span(v), l));
            }
            _ => return no_form(),
        }
    }
    found(RowId::HashAttribute, vec![Fix::new("write the attribute with `@`", edits)], None)
}

/// The name of the attribute of Rust that names the library of a block of
/// C functions ([`link`]).
const LINK: &str = "link";

/// `#[link(name = "m")]` from `c.at` to its `]` at `e`, whose next code is
/// the head `extern "C" {` or `extern {` on its line (the declaration of
/// keyword token `decl`; §14.1, §18.1, S-601): the attribute names the
/// library, so the two forms are one, from the `#` to before the `{`. The
/// candidate takes the attribute out and writes `extern "C" lib "m" {`: the
/// tokens of the head are looked at, and nothing is read on trial. `None`
/// with another key, another ABI or another head (`pub extern "C" {`), and
/// in a list of members, where a block is no member.
fn link(c: &Cursor, decl: usize, e: usize) -> Option<Hit> {
    use TokenKind::{Eq, KwExtern, LBrace, LParen, RParen, Str};
    let at = c.at;
    let lib = at + 6;
    let keyed = c.kind(at + 3) == LParen
        && c.is_ident(at + 4, "name")
        && c.kind(at + 5) == Eq
        && c.kind(lib) == Str
        && c.kind(at + 7) == RParen
        && at + 8 == e;
    let member = c.open.iter().any(|o| o.0 == NodeKind::ItemList);
    if !keyed || member || c.kind(decl) != KwExtern || c.sig_after(e) != decl {
        return None;
    }
    let abi = Some(decl + 1).filter(|&s| c.kind(s) == Str && c.src(s) == "\"C\"");
    let last = abi.unwrap_or(decl);
    if c.kind(last + 1) != LBrace {
        return None;
    }
    let head = if abi.is_some() { String::new() } else { " \"C\"".to_string() };
    let insert = Edit::insert(c.file, c.span(last).end, format!("{head} lib {}", c.src(lib)));
    let fix = Fix::new("name the library in the head of the block", vec![remove_attribute(c, at, e), insert]);
    Some(Hit::new(c.file_span(c.span(at).start, c.span(last).end), vec![fix]))
}

/// Whether the declaration whose keyword is token `decl` derives traits at
/// its head, `: A + B` (a struct or an enum, §6.4).
fn derives(c: &Cursor, decl: usize) -> bool {
    matches!(c.kind(decl), TokenKind::KwStruct | TokenKind::KwEnum)
}

/// The edit that takes the attribute of tokens `first..=last` out: with the
/// blanks and the line break after it up to the next code, unless a comment
/// is between them (the comment would take the next line in, §18.1), and
/// then the attribute's tokens only.
fn remove_attribute(c: &Cursor, first: usize, last: usize) -> Edit {
    let next = c.sig_after(last);
    let end = if (last + 1..next).any(|i| c.comment(i)) { c.span(last).end } else { c.span(next).start };
    Edit::delete(c.file_span(c.span(first).start, end))
}

/// The derive of the attribute whose first token is `c.at` and last `last`
/// (`#[derive(A, B)]`, `@derive(A, B)`; `open` and `shut` its parentheses)
/// before the struct or the enum whose keyword is token `decl`: the traits
/// are written at the head of the declaration, `struct S: A + B` (§6.4,
/// S-463). The names are written as they are, but the kind constraints
/// `Copy` and `Dup` ([`KIND_CONSTRAINTS`], §4.6), which go; when none is
/// left, the attribute goes alone. A head with a `:` already takes the names
/// after its last trait, but the names it has. With the candidate, the note
/// on the kinds left out, if any (the rule of `copy_bound`, S-463). None when
/// the names or the head do not read.
fn derive(c: &Cursor, decl: usize, open: usize, shut: usize, last: usize) -> Option<(Fix, Option<&'static str>)> {
    if c.kind(open) != TokenKind::LParen || c.kind(shut) != TokenKind::RParen {
        return None;
    }
    // The traits: names separated with `,` in the parentheses, a `,` after
    // the last one or not (W3-08).
    let mut traits = Vec::new();
    let mut i = open;
    loop {
        i += 1;
        if c.kind(i) != TokenKind::Ident {
            return None;
        }
        traits.push(c.src(i));
        i += 1;
        match c.kind(i) {
            TokenKind::Comma if i + 1 == shut => break,
            TokenKind::Comma => {}
            TokenKind::RParen if i == shut => break,
            _ => return None,
        }
    }
    if c.kind(decl + 1) != TokenKind::Ident {
        return None;
    }
    // After the name, or after its type parameters (`struct S[T]: A`, §6.4).
    let mut head = decl + 1;
    if c.kind(head + 1) == TokenKind::LBracket {
        head = closing(c, head + 1)?;
    }
    // The traits the head has, and the token after which more go: the list
    // after the `:` (names and paths joined by `+`, a line break after a
    // `+`, §6.4) ends at any other token (the `{` of the body, a line break).
    // Sets, as the names may be many (linear in them). A trait the head has
    // is a name alone: the words of a path (`std.Eq`) are none, as the
    // derives are read after (one segment, S-488).
    let mut written: HashSet<&str> = HashSet::new();
    let mut after = head;
    let colon = c.kind(c.after(head)) == TokenKind::Colon;
    if colon {
        after = c.after(head);
        // The name last read, while no `.` follows it.
        let mut name = None;
        loop {
            let next = if c.kind(after) == TokenKind::Plus { c.sig_after(after) } else { c.after(after) };
            match c.kind(next) {
                TokenKind::Ident if c.kind(after) == TokenKind::Dot => {}
                TokenKind::Ident => written.extend(name.replace(c.src(next))),
                TokenKind::Dot => name = None,
                TokenKind::Plus => written.extend(name.take()),
                _ => break,
            }
            after = next;
        }
        written.extend(name);
        if c.kind(after) != TokenKind::Ident {
            return None;
        }
    }
    let left_out = traits.iter().any(|t| KIND_CONSTRAINTS.contains(t));
    // In the order they are written, each once.
    let mut add: Vec<&str> = Vec::new();
    let mut added = HashSet::new();
    for t in traits {
        if !KIND_CONSTRAINTS.contains(&t) && !written.contains(t) && added.insert(t) {
            add.push(t);
        }
    }
    let mut edits = vec![remove_attribute(c, c.at, last)];
    if !add.is_empty() {
        let text = if colon { format!(" + {}", add.join(" + ")) } else { format!(": {}", add.join(" + ")) };
        edits.push(Edit::insert(c.file, c.span(after).end, text));
    }
    let fix = Fix::new("write the traits at the head of the declaration", edits);
    Some((fix, left_out.then_some(row(RowId::CopyBound).rule)))
}

/// The rows [`old_attribute`] names ([`super::Matcher::many`]).
pub(super) const OLD_ATTRIBUTE_ROWS: &[RowId] = &[
    RowId::DeriveAttribute,
    RowId::RelaxedAttribute,
    RowId::BulkAttribute,
    RowId::MemFast,
    RowId::OldAttributeNoCandidate,
];

/// The old attributes (§6.5, S-34, S-43, S-57), asked where the parser read
/// one (`c.at` its `@`, `c.place` its place): `@derive(…)` before a struct
/// or an enum is the head of the declaration ([`derive`]), `@relaxed` on a fn
/// or a flow is `@fp(relaxed)`, `@bulk` on a `let` is `@mem(bulk)`, and
/// `@mem(fast)` on a `let` or a constant goes (redundant). In a place that does not take
/// the Onsa form, the row with no candidate. A blank or a line break after
/// the `@` goes in the candidates too (§6.5, S-959, [`with_mark`]).
pub(super) fn old_attribute(c: &Cursor) -> Option<(RowId, Hit)> {
    use crate::attrs::{FAST, FP, MEM, Place, RELAXED};
    let n = if c.gap_after(c.at).is_some() { marked_name(c)? } else { c.at + 1 };
    if c.kind(c.at) != TokenKind::At || c.kind(n) != TokenKind::Ident {
        return None;
    }
    let place = c.place?;
    let name = c.src(n);
    let args = c.kind(n + 1) == TokenKind::LParen && c.gap(n + 1) == Gap::None;
    let last = if args { closing(c, n + 1)? } else { n };
    let span = c.file_span(c.span(c.at).start, c.span(last).end);
    let no_candidate = || found(RowId::OldAttributeNoCandidate, span, Vec::new());
    let mut out = match name {
        DERIVE if args => {
            match c.declaration.filter(|&d| derives(c, d)).and_then(|d| derive(c, d, n + 1, last, last)) {
                Some((fix, note)) => Some((RowId::DeriveAttribute, Hit::new(span, vec![fix]).with_note(note))),
                None => no_candidate(),
            }
        }
        "relaxed" | "bulk" if !args => {
            let (row, outer) =
                if name == RELAXED { (RowId::RelaxedAttribute, FP) } else { (RowId::BulkAttribute, MEM) };
            // The places of the attribute of Onsa it is written as (§6.5).
            if place == Place::Const || !crate::attrs::attribute(outer).is_some_and(|a| a.places.contains(&place)) {
                return no_candidate();
            }
            // The name stays; the attribute is written around it (S-251).
            let s = c.span(n);
            let edits = vec![Edit::insert(s.file, s.start, format!("{outer}(")), Edit::insert(s.file, s.end, ")")];
            let fix = Fix::new(format!("write `@{outer}({name})`"), edits);
            found(row, span, vec![fix])
        }
        MEM if matches!(place, Place::Let | Place::Const)
            && args
            && crate::attrs::sole_value(c.tokens, n + 1, last).is_some_and(|i| c.is_ident(i, FAST)) =>
        {
            found(RowId::MemFast, span, vec![Fix::new("remove `@mem(fast)`", vec![remove_attribute(c, c.at, last)])])
        }
        _ => None,
    }?;
    out.1.fixes = out.1.fixes.into_iter().map(|f| with_mark(c, f)).collect();
    Some(out)
}

/// The rows [`visibility_form`] names ([`super::Matcher::many`]).
pub(super) const VISIBILITY_FORM_ROWS: &[RowId] =
    &[RowId::PubCrate, RowId::PubPkg, RowId::PubRestricted, RowId::FieldPubCrate];

/// A visibility of another language, `pub(…)`, the `(` on the line of the
/// `pub` with blanks or none between (§15.1, S-36, S-412, S-417, S-420): the
/// parser fails at its `(` (`Parser::parse_vis`). The form is `pub` to the
/// `)` that closes it on its line (one not closed is the general E0002).
/// `pub(crate)` and `pub(pkg)` go (the default visibility of the place),
/// but on a field of a `pub struct`, where taking them out would let the
/// field out of the package; any other form has no candidate. The head is
/// read on after the `)` (§18.1, S-435, [`Hit::resume`]).
pub(super) fn visibility_form(c: &Cursor) -> Option<(RowId, Hit)> {
    if c.kind(c.at) != TokenKind::LParen || c.top() != Some(NodeKind::Vis) {
        return None;
    }
    let public = c.sig_before(c.at).filter(|&p| c.kind(p) == TokenKind::KwPub)?;
    let close = crate::scan::closing_on_line(c.tokens, c.at)?;
    let span = c.file_span(c.span(public).start, c.span(close).end);
    let inner: Vec<usize> = (c.at + 1..close).filter(|&i| !c.comment(i)).collect();
    let word = match inner.as_slice() {
        [w] if c.kind(*w) == TokenKind::Ident => Some(c.src(*w)),
        _ => None,
    };
    let field_of_pub_struct =
        c.open_at(1).is_some_and(|o| o.0 == NodeKind::Field) && struct_visibility(c) == Some(TokenKind::KwPub);
    let row = match word {
        Some("crate" | "pkg") if field_of_pub_struct => {
            return found_reading_on(RowId::FieldPubCrate, span, Vec::new(), close + 1);
        }
        Some("crate") => RowId::PubCrate,
        Some("pkg") => RowId::PubPkg,
        _ => return found_reading_on(RowId::PubRestricted, span, Vec::new(), close + 1),
    };
    let end = c.space_after(close).map_or(span.end, |s| s.end);
    found_reading_on(row, span, vec![Fix::delete("remove the visibility", c.file_span(span.start, end))], close + 1)
}

/// The visibility word of the struct whose field is read (`pub`, `priv`).
fn struct_visibility(c: &Cursor) -> Option<TokenKind> {
    let (_, start) = c.open.iter().rev().find(|o| o.0 == NodeKind::Struct)?;
    let k = c.kind(c.sig_before(c.index_at(*start))?);
    matches!(k, TokenKind::KwPub | TokenKind::KwPriv).then_some(k)
}

/// The word `i` and the blanks after it go.
fn remove_word(c: &Cursor, i: usize, title: &str) -> Fix {
    let end = c.space_after(i).map_or(c.span(i).end, |s| s.end);
    Fix::delete(title, c.file_span(c.span(i).start, end))
}

/// The visibility word `pub` of a field, read at `c.at` (§15.1): a field
/// inherits the visibility of its struct, so `pub` on it is redundant and
/// goes. `priv` is written on a field of any struct (S-672).
pub(super) fn field_pub(c: &Cursor) -> Option<Hit> {
    if c.top() != Some(NodeKind::Field) || c.kind(c.at) != TokenKind::KwPub {
        return None;
    }
    hit(c.span(c.at), vec![remove_word(c, c.at, "remove the visibility")])
}

/// `priv use`, read at its `priv` (§15.1): the names a `use` brings in are
/// within its module, so `priv` is redundant and goes.
pub(super) fn priv_use(c: &Cursor) -> Option<Hit> {
    if c.kind(c.at) != TokenKind::KwPriv || c.kind(c.sig_after(c.at)) != TokenKind::KwUse {
        return None;
    }
    hit(c.span(c.at), vec![remove_word(c, c.at, "remove `priv`")])
}

pub(super) const UNPLACED_WORD_ROWS: &[RowId] = &[RowId::VisibilityContainer, RowId::VisibilityInherited];

/// A visibility word at `c.at` in a place that takes none (§15.1, S-491),
/// where the parser judged it (`c.word`): on a block whose members have
/// their own, no candidate (taken out, it would leave the members with a
/// visibility the writer did not mean); on a declaration with none of its
/// own or one that takes its owner's, the word goes.
pub(super) fn unplaced_word(c: &Cursor) -> Option<(RowId, Hit)> {
    match c.word? {
        WordOn::Container => found(RowId::VisibilityContainer, c.span(c.at), Vec::new()),
        WordOn::Inheriting => {
            found(RowId::VisibilityInherited, c.span(c.at), vec![remove_word(c, c.at, "remove the visibility")])
        }
    }
}

/// `const fn h` of Rust (§6.6, S-464): the parser fails at the keyword of
/// the function after `const` (`Parser::keyword_before_keyword`); a function
/// that a constant calls has no mark, and `const` goes.
pub(super) fn const_fn(c: &Cursor) -> Option<Hit> {
    if !matches!(c.kind(c.at), TokenKind::KwFn | TokenKind::KwRt) || c.top() != Some(NodeKind::Const) {
        return None;
    }
    let k = c.before(c.at).filter(|&k| c.kind(k) == TokenKind::KwConst)?;
    hit(c.span(k), vec![remove_word(c, k, "remove `const`")])
}

/// `extern "C" fn h` and `extern fn h` of Rust and C (§14.1, §14.2, S-464):
/// the parser fails at the keyword of the function after `extern` and its
/// string. The form may mean a function that C calls (`@export`) or one of
/// C (an `extern` block), so there is no candidate (S-639).
pub(super) fn extern_fn(c: &Cursor) -> Option<Hit> {
    if !matches!(c.kind(c.at), TokenKind::KwFn | TokenKind::KwRt) || c.top() != Some(NodeKind::Extern) {
        return None;
    }
    let last = c.before(c.at)?;
    let first = if c.kind(last) == TokenKind::Str { c.before(last)? } else { last };
    if c.kind(first) != TokenKind::KwExtern {
        return None;
    }
    hit(c.file_span(c.span(first).start, c.span(last).end), Vec::new())
}

/// `export "C" fn h` of the old version (§14.2, S-464): the parser fails at
/// `export`, a word before the head (`Parser::words_before_head`); there is
/// no candidate, as for [`extern_fn`].
pub(super) fn export_c(c: &Cursor) -> Option<Hit> {
    if !c.is_ident(c.at, "export") || c.top() != Some(NodeKind::Item) {
        return None;
    }
    let s = Some(c.after(c.at)).filter(|&s| c.kind(s) == TokenKind::Str)?;
    if !matches!(c.kind(c.after(s)), TokenKind::KwFn | TokenKind::KwRt) {
        return None;
    }
    hit(c.file_span(c.span(c.at).start, c.span(s).end), Vec::new())
}

/// The rows [`tuple_struct`] names ([`super::Matcher::many`]).
pub(super) const TUPLE_STRUCT_ROWS: &[RowId] = &[RowId::TupleStruct, RowId::TupleStructMany];

/// A tuple struct, `struct Hz(F32)` (S-39, R-51): the parser fails at its
/// `(` (the `FieldList` opened there). One element is a struct with the
/// field `value` (§4.4): the brackets are the field's, when the element
/// reads as a type (else the candidate would leave an error, S-236); with
/// more, the names of the fields are the writer's, and there is no candidate.
/// The field is `priv`, as an element of a tuple struct is of its module
/// (§4.1 `pub struct Q { priv value: F32 }`; S-494), but in a `priv struct`,
/// where both forms reach the same (§15.1, S-672).
pub(super) fn tuple_struct(c: &Cursor) -> Option<(RowId, Hit)> {
    if c.kind(c.at) != TokenKind::LParen
        || c.top() != Some(NodeKind::FieldList)
        || c.open_at(0).is_none_or(|o| o.1 != c.span(c.at).start)
    {
        return None;
    }
    // Over lines too: a line break in brackets does not change the form (§2.5, R-414).
    let close = c.brackets().closing(c.at)?;
    let (_, start) = c.open_at(1).filter(|o| o.0 == NodeKind::Struct)?;
    let span = c.file_span(c.span(c.at).start, c.span(close).end);
    let mut depth = 0u32;
    let mut commas = 0;
    for i in c.at + 1..close {
        match c.kind(i) {
            TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
            TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => depth -= 1,
            TokenKind::Comma if depth == 0 => commas += 1,
            _ => {}
        }
    }
    let empty = (c.at + 1..close).all(|i| c.comment(i) || c.kind(i) == TokenKind::Newline);
    let trailing = c.sig_before(close).is_some_and(|p| c.kind(p) == TokenKind::Comma);
    if empty || commas > usize::from(trailing) {
        return found(RowId::TupleStructMany, span, Vec::new());
    }
    let last = c.sig_before(close).map(|p| if trailing { c.sig_before(p).unwrap_or(p) } else { p })?;
    let run = (c.full[c.sig_after(c.at)] as usize, c.full[last] as usize);
    if !crate::parser::reads_as_type(c.file, c.text, c.all, c.literals, run) {
        return found(RowId::TupleStructMany, span, Vec::new());
    }
    let indent = c.indent(start).to_string();
    let eol = c.line_break(start);
    let field = if struct_visibility(c) == Some(TokenKind::KwPriv) { "value" } else { "priv value" };
    // The `{` one blank after the head, the field on its own line; the
    // `,` after it once, whether the element has one or not (comments
    // after the element stay, the `)` alone is replaced).
    // The line breaks before the element go too. Comments on lines before it
    // stay before the field, a doc comment documenting it (R-414, S-433).
    let first = c.sig_after(c.at);
    let next = (c.at + 1..first).find(|&i| c.kind(i) != TokenKind::Newline);
    let lines = (c.at + 1..first).any(|i| c.kind(i) == TokenKind::Newline);
    let start = c.space_before(c.at).map_or(c.span(c.at).start, |s| s.start);
    let mut edits = match (next, lines) {
        (None, _) => {
            vec![Edit::replace(c.file_span(start, c.span(first).start), format!(" {{{eol}{indent}  {field}: "))]
        }
        (Some(n), true) => vec![
            Edit::replace(c.file_span(start, c.span(n).start), format!(" {{{eol}{indent}  ")),
            Edit::insert(c.file, c.span(first).start, format!("{field}: ")),
        ],
        (Some(_), false) => {
            let end = c.space_after(c.at).map_or(c.span(c.at).end, |s| s.end);
            vec![Edit::replace(c.file_span(start, end), format!(" {{{eol}{indent}  {field}: "))]
        }
    };
    // What documents nothing in the struct is a plain comment (§2.1, S-997).
    for i in (c.at + 1..close).filter(|&i| c.kind(i) == TokenKind::ModuleDoc || c.kind(i).is_doc() && i > last) {
        let text = &c.text[c.span(i).start as usize + 3..c.span(i).end as usize];
        edits.push(Edit::replace(c.span(i), format!("//{text}")));
    }
    let comments = (last + 1..close).any(|i| c.comment(i));
    match (comments, trailing, c.sig_before(close)) {
        // A `)` on a line of its own after the comments is the `}` (S-997).
        (true, _, _) if c.at_line_head(close) => {
            if !trailing {
                edits.push(Edit::insert(c.file, c.span(last).end, ","));
            }
            edits.push(Edit::replace(c.span(close), "}"));
        }
        (true, _, _) => {
            edits.push(Edit::replace(c.span(close), format!("{}{eol}{indent}}}", if trailing { "" } else { "," })))
        }
        // A `,` written stays (S-251): the blanks before it go, the edit of the `)` starts after it.
        (false, true, Some(p)) => {
            let gap = c.file_span(c.span(last).end, c.span(p).start);
            if !gap.is_empty() {
                edits.push(Edit::delete(gap));
            }
            edits.push(Edit::replace(c.file_span(c.span(p).end, c.span(close).end), format!("{eol}{indent}}}")));
        }
        (false, _, _) => {
            edits.push(Edit::replace(c.file_span(c.span(last).end, c.span(close).end), format!(",{eol}{indent}}}")))
        }
    }
    found(RowId::TupleStruct, span, vec![Fix::new("write a struct with the field `value`", edits)])
}

/// `return`, `break` or `continue` as the whole body of an arm of `match`
/// (`None => return 0,`; S-89): they are statements, so the one candidate puts
/// the block around the statement, up to the `,` or the `}` that ends the arm.
pub(super) fn arm_return(c: &Cursor) -> Option<Hit> {
    if c.want != Want::Expr
        || !matches!(c.kind(c.at), TokenKind::KwReturn | TokenKind::KwBreak | TokenKind::KwContinue)
        || c.top() != Some(NodeKind::MatchArm)
        || c.sig_before(c.at).is_none_or(|p| c.kind(p) != TokenKind::FatArrow)
    {
        return None;
    }
    // The last token of the statement: before the `,` or the `}` of the arms.
    let mut depth = 0u32;
    let mut last = c.at;
    let mut i = c.at;
    loop {
        i = c.sig_after(i);
        match c.kind(i) {
            TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
            TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace if depth > 0 => depth -= 1,
            TokenKind::Comma | TokenKind::RBrace if depth == 0 => break,
            TokenKind::Eof | TokenKind::RParen | TokenKind::RBracket => return hit(c.span(c.at), Vec::new()),
            _ => {}
        }
        last = i;
    }
    let edits = vec![Edit::insert(c.file, c.span(c.at).start, "{ "), Edit::insert(c.file, c.span(last).end, " }")];
    hit(c.span(c.at), vec![Fix::new("put the statement in a block", edits)])
}
