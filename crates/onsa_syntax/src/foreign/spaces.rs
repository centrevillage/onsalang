//! The rows of the blanks inside a line (§2.5, W3-06): a blank before a
//! postfix opener (S-89, S-123, S-399), around the member `.` (S-203), and a
//! name written right against a string literal (S-400).

use onsa_diag::{Diagnostic, Edit, Fix, Span};

use super::edits::move_token_down;
use super::{Cursor, Hit, RowId, Want, closed_expr, closing, found, hit};
use crate::cst::NodeKind;
use crate::literal::Literals;
use crate::token::{Gap, TokenKind};

/// The rows [`space_before_open`] names ([`super::Matcher::many`]).
pub(super) const SPACE_BEFORE_OPEN_ROWS: &[RowId] = &[
    RowId::SpaceBeforeParen,
    RowId::SpaceBeforeBracket,
    RowId::SpaceBeforeBang,
    RowId::SpaceInFnBang,
    RowId::SpaceBeforeTilde,
];

/// A blank before a postfix opener that the parser did not read on
/// (`square (x)`, `xs [0]`, `fn f (x: I32)`, `p.scale !(2)`, `lp ~(x)`;
/// [`super::Detached`], S-89, S-123): E0020, and the candidate takes
/// the blank out (`xs [0]` has the call `xs([0])` as the second, §2.5).
/// When the token before is no path of names (`)`, `]`, `}`, a literal, `?`;
/// S-399), the form is the missing `,` in a list
/// ([`super::lists::list_fixes`]); out of a list the candidate is made only
/// when the code without the blank reads (`h(x) [0]`; `g(x) (y)` has none:
/// E0002, R-203). When no candidate reads in a list (`(I32 [I32; 2])`: an
/// array type is no list of type arguments), the form is the missing `,`
/// too (S-387, S-236). A line break before the opener is the missing `,`
/// in a list, and elsewhere the general E0002 with the line break taken out
/// (S-89; the parser's `fail_with`). The mark `!` of a function type and
/// the `(` after it are of the row of their own (`fn !(U32)`, `fn! (U32)`,
/// S-1029); the parser reads no `!` after a line break there (§2.5).
pub(super) fn space_before_open(c: &Cursor) -> Option<(RowId, Hit)> {
    let d = c.detached.filter(|d| d.at == c.at)?;
    // A line break before a required list is the blank of it (S-412: the
    // `(` after `fn` in a list, where a line break is a blank).
    let newline = c.at_line_head(c.at);
    if newline && !d.required {
        return None;
    }
    let fn_type = c.top() == Some(NodeKind::FnTypeParams);
    let row = match c.kind(c.at) {
        TokenKind::LParen if fn_type && c.sig_before(c.at).is_some_and(|b| c.kind(b) == TokenKind::Bang) => {
            RowId::SpaceInFnBang
        }
        TokenKind::LParen => RowId::SpaceBeforeParen,
        TokenKind::LBracket => RowId::SpaceBeforeBracket,
        TokenKind::Bang if fn_type => RowId::SpaceInFnBang,
        TokenKind::Bang => RowId::SpaceBeforeBang,
        TokenKind::Tilde => RowId::SpaceBeforeTilde,
        _ => return None,
    };
    let in_list = matches!(c.want, Want::Separator(_));
    if !d.by_name && in_list {
        return None;
    }
    let mut fixes = Vec::new();
    let mark = matches!(c.kind(c.at), TokenKind::Bang | TokenKind::Tilde);
    if mark && c.gap_after(c.at).is_some() {
        // A gap between the mark and its `(` (S-412): the one candidate takes
        // both gaps out (`saw ~ (f0)` is one form), after a path of names
        // (`t.0 ~ (x)` takes no mark, S-606).
        if !d.by_name {
            return found(row, c.span(c.at), fixes);
        }
        let paren = c.tokens.iter().enumerate().skip(c.at + 1).find(|(_, t)| !t.kind.is_trivia()).map(|(k, _)| k)?;
        let after =
            crate::edits::move_up(c.file, c.text, c.all, "remove the space", c.span(c.at).end, c.tokens[paren], "")?;
        match c.gap(c.at) {
            Gap::None => fixes.push(after),
            Gap::Space => {
                let mut edits = vec![Edit::delete(c.space_before(c.at)?)];
                edits.extend(after.edits().iter().cloned());
                fixes.push(Fix::new("remove the spaces", edits));
            }
            Gap::Newline => {}
        }
    } else if d.joins(c) {
        fixes.extend(super::lists::join_fix(c));
    }
    if row == RowId::SpaceBeforeBracket
        && d.expr
        && d.by_name
        && let Some(close) = closing(c, c.at)
        && let Some(space) = c.space_before(c.at)
    {
        fixes.push(Fix::new(
            "call it with the array",
            vec![Edit::replace(space, "("), Edit::insert(c.file, c.span(close).end, ")")],
        ));
    }
    if fixes.is_empty() && in_list {
        return None;
    }
    found(row, c.span(c.at), fixes)
}

/// A run with no delimiter of other languages in it: the string and
/// character literals right against a name (`f"{x}"`, `r"\d"`, `b"x"`,
/// `u8"x"`, `b'x'`, `"x"_s`, `x"a"y`, `"a"b"c"`), the prefixes and suffixes of
/// other languages (§2.4, S-400, S-856), as the lexer found them
/// ([`crate::literal::Run`]), where the parser fails at any part of it. E0002
/// with the note and no candidate; found before the missing `,` of a list
/// (S-387), so no `,` goes between them. The literals are not read (S-406):
/// one that does not close or holds an error is the form too. The lexer's
/// errors in them are held: [`held_errors`] reports those of the forms no
/// row reported.
pub(super) fn string_prefix(c: &Cursor) -> Option<Hit> {
    let range = c.literals.touch(c.span(c.at)).filter(|r| !r.delimiter)?.range;
    // A `'` after the name may be the delay of FAUST, `x'` (its note).
    Some(Hit::new(range, Vec::new()).holding(range).with_note(super::faust::prime_note(c.text, range)))
}

/// The lexer's errors held in the runs ([`crate::literal::Run::held`]) whose
/// form no row reported, `reported` being the ranges of those it did
/// ([`super::Failure::prefixed`]): the literal was read as one (`extern "C"
/// lib"m\q"` by the grammar of the heading), and its errors are its own.
pub(crate) fn held_errors<'l>(literals: &'l Literals, reported: &[Span]) -> impl Iterator<Item = &'l Diagnostic> {
    let reported: std::collections::HashSet<&Span> = reported.iter().collect();
    literals.runs().iter().filter(move |r| !reported.contains(&r.range)).flat_map(|r| &r.held)
}

/// A space before or after a member `.` inside a line (`p . x`, `f .(x)`,
/// §2.5, S-203): the candidate removes it. A `.` that starts a line
/// continues the expression; one at the end of a line, or before what no
/// member is, is the general E0002.
pub(super) fn space_around_dot(c: &Cursor) -> Option<Hit> {
    if c.want != Want::Postfix || c.kind(c.at) != TokenKind::Dot {
        return None;
    }
    let (before, after) = (c.gap(c.at), c.gap_after(c.at));
    if after == Gap::Newline || (before != Gap::Space && after != Gap::Space) {
        return None;
    }
    let next = c.kind(c.at + 1);
    // A keyword too, unlike after a line break (`lines::newline_after_dot`).
    if !(crate::starts::starts_member(next) || crate::starts::names_a_member(next)) {
        return None;
    }
    let mut blanks = Vec::new();
    if before == Gap::Space {
        blanks.extend(c.space_before(c.at));
    }
    if after == Gap::Space {
        blanks.extend(c.space_after(c.at));
    }
    // `1 . 5` would become the number `1.5` and `1 .e3` the float `1.e3`
    // (S-452): no candidate keeps their reading. `1 .(2)`, `1 .abs()` and
    // `t.0 .1` keep it (S-350): an integer and its member, two indexes.
    let fix = crate::edits::take_out_blanks("remove the space", blanks);
    if crate::edits::joining(c.file, c.text, c.all, fix.edits()).iter().any(|j| j.any()) {
        return None;
    }
    hit(c.span(c.at), vec![fix])
}

/// A blank before a postfix `?` (`o ?`, S-203): `x ?` reads as the start of
/// the conditional operator of C. The candidate takes the blank out, where
/// the chain of an expression would read the `?` ([`Cursor::question_detached`],
/// R-214).
pub(super) fn space_before_question(c: &Cursor) -> Option<Hit> {
    if !c.question_detached() || c.gap(c.at) != Gap::Space {
        return None;
    }
    hit(c.span(c.at), vec![crate::edits::take_out_blanks("remove the space", vec![c.space_before(c.at)?])])
}

/// The rows [`space_after_prefix`] names ([`super::Matcher::many`]).
pub(super) const SPACE_AFTER_PREFIX_ROWS: &[RowId] =
    &[RowId::SpaceAfterPrefix, RowId::SpaceAfterCaret, RowId::LeadingMinus];

/// A blank after a prefix `-` / `!` (`- x`, `! done`, also of a negative
/// literal pattern `- 1`; S-123, S-411) or after the `^` of a name (`^ y`):
/// the candidate takes the blank out. A stack of prefix operators with
/// blanks is the E0012 of the stack (S-410), which the parser reads on.
pub(super) fn space_after_prefix(c: &Cursor) -> Option<(RowId, Hit)> {
    let mut row = RowId::SpaceAfterPrefix;
    let kind = c.kind(c.at);
    // The parser judged the gap after a `-` / `!` (`Want::Prefix`); a `^`
    // with no name right after it fails where an expression goes.
    let want = if kind == TokenKind::Caret { Want::Expr } else { Want::Prefix };
    if !matches!(kind, TokenKind::Minus | TokenKind::Bang | TokenKind::Caret)
        || c.want != want
        || c.gap_after(c.at) != Gap::Space
    {
        return None;
    }
    let next = c.kind(c.at + 1);
    let mut fixes = vec![Fix::delete("remove the space", c.space_after(c.at)?)];
    if kind == TokenKind::Caret {
        if next != TokenKind::Ident {
            return None;
        }
        row = RowId::SpaceAfterCaret;
    } else if !crate::starts::starts_operand(next) {
        return None;
    }
    // A line that starts with `- b` or `^ b` after an operand goes on the
    // line before as the binary operator too (S-123): the line joined is the
    // second candidate, and a `- b` is the row `leading_minus` (§2.5).
    if kind != TokenKind::Bang
        && let Some((s, prev)) = c.head_symbol_after_operand().filter(|&(s, _)| s == c.at)
    {
        fixes.extend(super::lines::joined(c, prev, s));
        if kind == TokenKind::Minus {
            row = RowId::LeadingMinus;
        }
    }
    found(row, c.span(c.at), fixes)
}

/// The rows [`space_after_mark`] names ([`super::Matcher::many`]).
pub(super) const SPACE_AFTER_MARK_ROWS: &[RowId] = &[RowId::SpaceAfterBoundQuestion, RowId::SpaceAfterAttributeAt];

/// A blank or a line break after a mark of the name after it that the
/// parser read (§2.5): the `?` of a bound (`T: ? Dup`, S-511) and the `@` of
/// an attribute (`@ fp(relaxed)`, S-489), the line break with a line comment
/// before it too (S-957). The candidate writes the mark against the name
/// ([`mark_edits`]). An attribute is asked with no place, after its own rows
/// and its E0005 found none (§6.5, S-959: `Parser::check_attrs`).
pub(super) fn space_after_mark(c: &Cursor) -> Option<(RowId, Hit)> {
    let row = match c.kind(c.at) {
        TokenKind::Question => RowId::SpaceAfterBoundQuestion,
        TokenKind::At if c.place.is_none() => RowId::SpaceAfterAttributeAt,
        _ => return None,
    };
    let title = if c.gap_after(c.at) == Gap::Space { "remove the space" } else { "write it against its name" };
    found(row, c.span(c.at), vec![Fix::new(title, mark_edits(c)?)])
}

/// The token after the mark at `i` when a blank on its line or a line
/// break (a line comment before it) is between them; none when they touch,
/// or with a block comment between (its own row, §2.5).
pub(super) fn partner(c: &Cursor, i: usize) -> Option<usize> {
    let n = c.sig_after(i);
    let between = (i + 1..n).all(|i| c.kind(i) == TokenKind::Newline || c.kind(i).is_line_comment());
    (c.gap_after(i).is_some() && between).then_some(n)
}

/// The name after the mark at `c.at`, [`partner`].
pub(super) fn marked_name(c: &Cursor) -> Option<usize> {
    partner(c, c.at).filter(|&n| c.kind(n) == TokenKind::Ident)
}

/// The edits that write the mark at `c.at` against its name ([`marked_name`]):
/// the blank goes, or the mark moves to the line of the name, the comments
/// between staying ([`move_token_down`], as a prefix `-`, S-957).
fn mark_edits(c: &Cursor) -> Option<Vec<Edit>> {
    marked_name(c)?;
    match c.gap_after(c.at) {
        Gap::Space => Some(vec![Edit::delete(c.space_after(c.at)?)]),
        _ => Some(move_token_down(c, "", c.at)?.edits().to_vec()),
    }
}

/// `fix`, a candidate of the error of its own of the attribute whose `@` is
/// at `c.at`, writing the `@` against its name too (§6.5, S-959,
/// [`mark_edits`]): the `@` moved goes before what `fix` inserts there. A
/// `fix` that takes the `@` out already is as it is.
pub(crate) fn with_mark(c: &Cursor, fix: Fix) -> Fix {
    let Some(marks) = mark_edits(c) else { return fix };
    let mut edits = fix.edits().to_vec();
    let meet = |a: Span, b: Span| a.start < b.end && b.start < a.end;
    if marks.iter().any(|m| edits.iter().any(|e| meet(m.span, e.span))) {
        return fix;
    }
    for m in marks {
        match edits.iter_mut().find(|e| e.span.is_empty() && m.span.is_empty() && e.span.start == m.span.start) {
            Some(e) => e.replace.insert_str(0, &m.replace),
            None => edits.push(m),
        }
    }
    Fix::new(fix.title(), edits)
}

/// A binary `-` / `^` / `+` with a blank before it and its operand touching
/// it (`a -b`, `[1 -1]`, `two(a -b, 1)`, `[a ^b]`, `[1 +1]`; S-398, S-405): it
/// reads as the prefix of a next element too. The candidates are the blanks
/// on both sides, and, in a list whose elements are expressions (arguments,
/// an array, a tuple), the `,` before it, which takes a `+` out
/// ([`super::lists::comma_before_sign`], S-370's order). `a - -b` has
/// blanks on both sides and is no such form. In the arms of a `match`, a
/// sign that a `=>` follows starts the next arm (S-386): the missing `,`.
pub(super) fn asymmetric_binary_space(c: &Cursor) -> Option<Hit> {
    if !matches!(c.kind(c.at), TokenKind::Minus | TokenKind::Caret | TokenKind::Plus) {
        return None;
    }
    if c.want == Want::Separator(NodeKind::MatchArms) && crate::scan::arm_ahead(c.tokens, c.brackets(), c.at) {
        return None;
    }
    if c.gap(c.at) != Gap::Space
        || c.gap_after(c.at) != Gap::None
        || !crate::starts::starts_operand(c.kind(c.at + 1))
        || closed_expr(c).is_none()
    {
        return None;
    }
    let prev = c.before(c.at)?;
    // After a `for`, a `while` or a declaration the sign follows no operand
    // (S-236): no candidate makes it binary.
    if c.ends_no_operand(prev) {
        return None;
    }
    let mut fixes = vec![Fix::insert("write blanks on both sides", c.file, c.span(c.at).end, " ")];
    if super::lists::expression_list(c) {
        fixes.push(super::lists::comma_before_sign(c, prev, c.at));
    }
    hit(c.span(c.at), fixes)
}
