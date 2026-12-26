//! The rows of the flow syntax (W3-09): the `~` of `if~` / `match~`
//! with a blank (S-354), the `~` on a later `if` of a chain (S-355), the
//! `~` after `par` (S-1551), and the clocks written on a binding
//! or in a type (S-102, S-356).

use onsa_diag::{Diagnostic, Edit, Fix, Span, Stage};

use super::{Cursor, Hit, RowId, Want, bit_not, diagnostic, hit};
use crate::cst::Class;
use crate::cst::{Cst, NodeId, NodeKind, TokenIdx};
// The clock written after a type is apart from the token after it (R-205).
use crate::edits::{Insertions, insert_apart};
use crate::token::{Gap, TokenKind};

// ------------------------------------------------------------ `if~`, `match~`

/// Where an `if` or a `match` stands whose `~` the parser failed at
/// ([`Cursor::branch`]).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Branch {
    /// A `match`, or the first `if` of a chain: its `~` is the mark of
    /// `match~` / `if~` (§2.6), before an expression.
    First,
    /// The `if` after an `else`: a later link of the chain of the first `if`
    /// (§11.5).
    Later,
}

impl Cursor<'_> {
    /// The place of the keyword at token `kw` when the parser failed right
    /// after it, in the expression it opened: the one judgment of the table
    /// of whether a `~` after `kw` belongs to `if~` / `match~`
    /// (S-354, S-355).
    /// The parser opens the node of an `if` or a `match` at the keyword (the
    /// `if` of a guard opens none, so it is no branch: its `~` is the prefix
    /// `~` of `faust_bit_not`), and reads the `if` after an `else` as the
    /// later link of the same chain (`Parser::parse_if`).
    pub(super) fn branch(&self, kw: usize) -> Option<Branch> {
        let k = self.open.len().checked_sub(1)?;
        let (node, start) = self.open[k];
        if start != self.span(kw).start {
            return None;
        }
        if node.branch_keyword() != Some(self.kind(kw)) {
            return None;
        }
        Some(match node {
            NodeKind::IfExpr if self.later_link(k) => Branch::Later,
            _ => Branch::First,
        })
    }

    /// The open `if` node `k` is the `if` after the `else` of the open `if`
    /// node around it.
    fn later_link(&self, k: usize) -> bool {
        k > 0
            && self.open[k - 1].0 == NodeKind::IfExpr
            && self.sig_before(self.index_at(self.open[k].1)).is_some_and(|e| self.kind(e) == TokenKind::KwElse)
    }

    /// The first `if` of the chain of the open `if` node `k`.
    fn chain_head(&self, mut k: usize) -> usize {
        while self.later_link(k) {
            k -= 1;
        }
        self.index_at(self.open[k].1)
    }
}

/// `if ~ c`, `if ~c`, `match ~ x` (S-354): the `~` of the first `if` of a
/// chain, or of a `match`, after a blank on the line, or after a line break
/// in a list or the arms of a `match`, where it is a blank (S-385). The
/// first candidate takes the blank out (`if~ c`), or moves the `~` up to the
/// keyword; a `~` that touches its operand (on its line, with no blank) is
/// also the bitwise negation of C, whose candidate (`if !c`) is the second.
pub(super) fn space_after_branch_keyword(c: &Cursor) -> Option<Hit> {
    if c.want != Want::Expr || c.kind(c.at) != TokenKind::Tilde || !c.gap(c.at).is_some() {
        return None;
    }
    let kw = c.sig_before(c.at)?;
    if c.branch(kw) != Some(Branch::First) {
        return None;
    }
    let title = format!("write `{}~`", c.src(kw));
    let first = if c.gap(c.at) == Gap::Space {
        let mut edits = vec![Edit::delete(c.space_before(c.at)?)];
        if c.gap_after(c.at) == Gap::None {
            edits.push(Edit::insert(c.file, c.span(c.at).end, " "));
        }
        Fix::new(title, edits)
    } else {
        super::edits::move_token_up(c, &title, c.at)?
    };
    let mut fixes = vec![first];
    fixes.extend(bit_not(c).unwrap_or_default());
    hit(c.span(c.at), fixes)
}

/// `par~ i`, `par ~i` (S-1551): a `~` after `par`, which
/// the parser reads (§2.6; in brackets after a line break too). The
/// candidate takes it out (the edits put a blank between tokens that would
/// touch, `par~i` to `par i`).
pub(super) fn tilde_after_keyword(c: &Cursor) -> Option<Hit> {
    let kw = c.sig_before(c.at)?;
    // SPEC-GAP(S-1553): `ser~` is not this row; it stays the E0200 of the reserved word, as `ser` is.
    if c.kind(c.at) != TokenKind::Tilde || c.kind(kw) != TokenKind::KwPar {
        return None;
    }
    // SPEC-GAP(S-1554): the E0020 is at the `~`, as the E0020 of a blank after `if` / `match`.
    let s = c.span(c.at);
    hit(s, vec![Fix::new("remove the `~`", vec![Edit::delete(s)])])
}

/// `else if~ d` (S-355): a `~` on a later `if` of a chain. The candidate takes
/// it out when the first `if` has one, else moves it to the first `if`; a
/// `~` that touches its operand has the bitwise negation as the second.
pub(super) fn else_if_tilde(c: &Cursor) -> Option<Hit> {
    if c.want != Want::Expr || c.kind(c.at) != TokenKind::Tilde || c.at_line_head(c.at) {
        return None;
    }
    let kw = c.before(c.at)?;
    if c.branch(kw) != Some(Branch::Later) {
        return None;
    }
    let head = c.chain_head(c.open.len() - 1);
    // The blanks around the `~` become one blank between `if` and the condition.
    let next = c.at + 1;
    let out = if matches!(c.kind(next), TokenKind::Newline | TokenKind::Eof) {
        Edit::delete(c.span(c.at))
    } else {
        Edit::replace(c.file_span(c.span(kw).end, c.span(next).start), " ")
    };
    let head_tilde = c.kind(head + 1) == TokenKind::Tilde && c.gap(head + 1) == Gap::None;
    let fix = if head_tilde {
        Fix::new("remove the `~`", vec![out])
    } else {
        // The writer's `~` moved (S-1187): a later candidate that takes it out undoes no step.
        let moved = Edit::insert(c.file, c.span(head).end, "~").with_writers(&[(0, 1)]);
        Fix::new("write the `~` on the first `if`", vec![moved, out])
    };
    let mut fixes = vec![fix];
    fixes.extend(bit_not(c).unwrap_or_default());
    hit(c.span(c.at), fixes)
}

// ------------------------------------------------------------ clocks

/// The clocks the parser read where no clock goes (§11.3): on the binding
/// side of a `let` or `var` and after the index of `for` and `par`
/// (`clock_on_binding`, S-378), and in a type or after the type of a
/// declaration that is no input or output (`clock_in_type`, S-356). Each
/// clock is an error of its own (one type may hold several). A clock whose
/// node, or the node its candidate reads, a syntax error left unfinished is
/// not reported: that error is the unit's, but for a second `at` right
/// after the clock ([`second_clock`]). No candidate goes over the
/// nesting limit (spec §2.5, `limit` the file and its units).
pub(crate) fn clocks(cst: &Cst, limit: crate::nesting::Limit, out: &mut Vec<Diagnostic>, marks: &mut Insertions) {
    let text = limit.text;
    // Where the parser failed: the starts of the syntax errors so far.
    let mut failed: Vec<u32> = out.iter().filter(|d| d.stage == Stage::Syntax).map(|d| d.span.start).collect();
    failed.sort_unstable();
    for (i, t) in cst.tokens().iter().enumerate() {
        if t.kind != TokenKind::KwAt {
            continue;
        }
        let clock = cst.token_parent(TokenIdx(i as u32));
        if cst.kind(clock) != NodeKind::Clock || !cst.is_complete(clock) {
            continue;
        }
        let Some(parent) = cst.parent(clock) else { continue };
        let mut side = Side::Flow;
        let second = second_clock(cst, clock, &failed);
        let found = match cst.kind(parent) {
            k if k.takes_clock() => None,
            NodeKind::LetStmt | NodeKind::VarStmt => to_value(cst, text, clock, parent, (marks, &mut side, second))
                .map(|fixes| (RowId::ClockOnBinding, fixes)),
            // The index of `for` and `par` has no value to take the clock:
            // the candidate takes it out, in a flow body or not (S-378).
            NodeKind::ForStmt | NodeKind::ParExpr => {
                side = Side::of(cst, parent);
                let fixes = take_out(cst, clock).map(|out| vec![Fix::new("remove the clock", out.edits(""))]);
                Some((RowId::ClockOnBinding, fixes.unwrap_or_default()))
            }
            _ => in_type(cst, text, clock, (marks, &mut side, second)).map(|fixes| (RowId::ClockInType, fixes)),
        };
        let Some((id, fixes)) = found else { continue };
        // A candidate that would nest deeper than the limit is not made
        // (§18.1): the note says how to split the form.
        let span =
            cst.ancestors(clock).find(|&a| cst.kind(a) == NodeKind::Item).map_or(cst.span(clock), |a| cst.span(a));
        // One level more than the parentheses: a clock moved onto a value
        // is an `at` node over it.
        let too_deep = crate::nesting::too_deep(limit, span, &fixes, 1);
        let fixes = if too_deep { Vec::new() } else { fixes };
        let note = (side == Side::Move).then_some(MOVE_NOTE);
        let mut d = diagnostic(text, id, Hit::new(cst.span(clock), fixes).with_note(note));
        if side == Side::Outside
            && let Some(rule) = d.notes.first_mut()
        {
            d.message = OUTSIDE.0.into();
            *rule = onsa_diag::Note::rule(OUTSIDE.1);
        }
        out.push(if too_deep { d.with_rule(crate::nesting::TOO_DEEP_RULE) } else { d });
    }
}

/// The insertions of the candidates, where the binding of the clock stands
/// ([`to_value`]), and whether a second `at` follows it ([`second_clock`]).
type Ins<'a> = (&'a mut Insertions, &'a mut Side, bool);

/// Where the binding of a clock stands, for the message and the notes of
/// its diagnostic.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Side {
    /// In a flow body (or the clock is in a type that no binding has).
    Flow,
    /// Outside a flow body, where a value takes no clock either (§11.1,
    /// S-820).
    Outside,
    /// In a flow body, on a binding whose value is `move a`, which no
    /// parentheses may hold (§5.2): no place takes the clock (S-381).
    Move,
}

impl Side {
    /// Whether `node` is in a flow body (a function or a closure in it is
    /// not).
    fn of(cst: &Cst, node: NodeId) -> Side {
        let body =
            cst.ancestors(node).find(|&n| matches!(cst.kind(n), NodeKind::Flow | NodeKind::Fn | NodeKind::ClosureExpr));
        if body.is_some_and(|n| cst.kind(n) == NodeKind::Flow) { Side::Flow } else { Side::Outside }
    }
}

/// The note of a clock on a binding whose value is `move a` (S-381).
const MOVE_NOTE: &str = "a clock is written after the whole value (`let y = x at sample`), and a `move` value has no \
     place for one: the operand of `move` is a postfix expression, and `(move a)` cannot be written (§5.2, §11.3)";

/// The code token after `clock` is a second `at` (`F32 at sample at param`,
/// S-382) and the parser failed at it (`failed`, sorted): it left the binding
/// or the type around the clock unfinished, but the first clock is still the
/// form of its row, the first error by position (§18.1). Its candidate takes
/// it out, as that of a clock after the type of a field: the value was not
/// read. Whether the line break before an `at` is a blank (in brackets) or
/// ends the statement (§2.5) is the parser's: it failed at the line break
/// in the second case, so the `at` on the next line is not counted.
fn second_clock(cst: &Cst, clock: NodeId, failed: &[u32]) -> bool {
    let after = cst.tokens()[cst.token_range(clock).end..].iter().find(|t| !t.kind.is_trivia() && !t.kind.is_comment());
    after.is_some_and(|t| t.kind == TokenKind::KwAt && failed.binary_search(&t.span.start).is_ok())
}

/// The message and the note of a clock on a binding outside a flow body, in
/// place of its row's (§11.1, §11.3, S-820).
const OUTSIDE: (&str, &str) = (
    "a binding outside a flow body has no clock",
    "outside a flow body neither a binding nor a value has a clock: an `at` on an expression there is \
     E0821 (§11.1, §11.3)",
);

/// The text a clock is written with after a value or a type: ` at name` or
/// ` at (name / N)` (S-1078), from the token after its `at`.
fn clock_text(cst: &Cst, text: &str, clock: NodeId) -> String {
    let code = |t: &crate::token::Token| t.kind != TokenKind::KwAt && !t.kind.is_trivia() && !t.kind.is_comment();
    let start = cst.token_range(clock).map(|k| cst.tokens()[k]).find(code);
    let start = start.map_or(cst.span(clock).end, |t| t.span.start);
    format!(" at {}", &text[start as usize..cst.span(clock).end as usize])
}

/// How a clock is taken out of the text ([`take_out`]).
struct Out {
    /// The end of the token before the clock.
    before: u32,
    /// The clock, `at` and its name.
    clock: Span,
    /// A comment lies between the token before and the clock: it stays, and
    /// so do the blanks around it (§18.2, S-216: an edit holds no comment).
    commented: bool,
}

impl Out {
    /// The edits that take the clock out and write `after` right after the
    /// token before it (`)` that closes a function type, a clock moved).
    fn edits(&self, after: &str) -> Vec<Edit> {
        let file = self.clock.file;
        if !self.commented {
            let whole = Span::new(file, self.before, self.clock.end);
            return vec![if after.is_empty() { Edit::delete(whole) } else { Edit::replace(whole, after) }];
        }
        let mut edits = Vec::new();
        if !after.is_empty() {
            edits.push(Edit::insert(file, self.before, after));
        }
        edits.push(Edit::delete(self.clock));
        edits
    }
}

/// How `clock` is taken out, with the blanks before it when no comment lies
/// there. `None` when a comment is inside the clock (`at // c` and the name
/// on the next line): no edit takes it out without the comment, and the
/// diagnostic has no candidate (S-48).
fn take_out(cst: &Cst, clock: NodeId) -> Option<Out> {
    let range = cst.token_range(clock);
    if range.clone().any(|k| cst.tokens()[k].kind.is_line_comment()) {
        return None;
    }
    let mut commented = false;
    let mut before = 0;
    for k in (0..range.start).rev() {
        let t = cst.tokens()[k];
        match t.kind {
            k if k.is_comment() => commented = true,
            k if k.is_trivia() => {}
            _ => {
                before = t.span.end;
                break;
            }
        }
    }
    Some(Out { before, clock: cst.span(clock), commented })
}

/// The candidates that move `clock` to the value of the binding `stmt`
/// (§11.3: `let y: F32 = x at sample`). A value that is no plain operand
/// takes parentheses ([`crate::ast::Operand::bare_before_as_at`], E0011).
/// A value that has a clock already (in parentheses or not) is no place for
/// another, nor is a value outside a flow body: the candidate takes the
/// clock out (S-356, S-820), and so does that of a clock before a second
/// `at` ([`second_clock`]). `None` when the
/// statement was not read whole; no candidate when the value is `move x`
/// or the clock holds a comment.
fn to_value(cst: &Cst, text: &str, clock: NodeId, stmt: NodeId, (marks, side, second): Ins) -> Option<Vec<Fix>> {
    let twice = !cst.is_complete(stmt);
    if twice && !second {
        return None;
    }
    // A value a syntax error cut on its line (`= 0..<3`: `0`, then `..<3`
    // left unread) is not the whole value: that error is the unit's (W3-09/b2).
    // The token after the statement on its line; a line break stops it.
    let next = cst.tokens()[cst.token_range(stmt).end..]
        .iter()
        .position(|t| !t.kind.is_blank_or_plain_comment())
        .map(|k| cst.token_range(stmt).end + k);
    if let Some(k) = next
        && !twice
        && cst.tokens()[k].kind != TokenKind::Newline
        && cst.kind(cst.token_parent(TokenIdx(k as u32))) == NodeKind::Error
    {
        return None;
    }
    let first_expr = |n: NodeId| cst.child_nodes(n).find(|&c| cst.kind(c).class() == Class::Expr);
    // Outside a flow body a value takes no clock either (§11.1, S-820).
    *side = Side::of(cst, stmt);
    let Some(out) = take_out(cst, clock) else { return Some(Vec::new()) };
    if twice || *side == Side::Outside {
        return Some(vec![Fix::new("remove the clock", out.edits(""))]);
    }
    let value = cst.child_nodes(stmt).filter(|&n| cst.kind(n).class() == Class::Expr).last()?;
    let mut inner = value;
    while cst.kind(inner) == NodeKind::ParenExpr {
        inner = first_expr(inner)?;
    }
    let at = clock_text(cst, text, clock);
    // S-1238: `at event`, which no value takes (§11.11, E0815), is taken
    // out.
    if cst.kind(inner) == NodeKind::AtExpr || at.strip_prefix(" at ") == Some(super::EVENT) {
        return Some(vec![Fix::new("remove the clock", out.edits(""))]);
    }
    let s = cst.span(value);
    let kinds: Vec<TokenKind> = cst.token_range(value).map(|i| cst.tokens()[i].kind).collect();
    let mut edits = out.edits("");
    match cst.kind(value) {
        // The operand of `move` takes no clock and no parentheses hold
        // `move a` (§5.2): no candidate, the E0002 with the note (§11.3, S-381).
        NodeKind::MoveExpr => {
            *side = Side::Move;
            return Some(Vec::new());
        }
        _ if !super::operand(&kinds).bare_before_as_at() => {
            edits.extend([Edit::insert(s.file, s.start, "("), insert_apart(s.file, s.end, &format!("){at}"), marks)]);
        }
        _ => edits.push(insert_apart(s.file, s.end, &at, marks)),
    }
    Some(vec![Fix::new("write the clock on the value", edits)])
}

/// The candidate of a clock in a type (S-356): moved after the type of the
/// input or output of a flow it is in, or to the value of the binding it is
/// in, when that place has no clock; else taken out. `None` when a type
/// around it was not read whole, but before a second `at`
/// (`Option[F32 at sample at param]`, [`second_clock`]); no
/// candidate when the clock holds a comment.
fn in_type(cst: &Cst, text: &str, clock: NodeId, (marks, side, second): Ins) -> Option<Vec<Fix>> {
    let mut place = clock;
    while let Some(p) = cst.parent(place) {
        place = p;
        if !cst.kind(p).type_part() {
            break;
        }
        if !cst.is_complete(p) && !second {
            return None;
        }
    }
    let has_clock = |n: NodeId| cst.child_nodes(n).any(|c| cst.kind(c) == NodeKind::Clock);
    let in_flow = |n: NodeId| {
        cst.kind(n) == NodeKind::Flow
            || (cst.kind(n) == NodeKind::Param
                && cst.parent(n).and_then(|l| cst.parent(l)).is_some_and(|f| cst.kind(f) == NodeKind::Flow))
    };
    let Some(out) = take_out(cst, clock) else { return Some(Vec::new()) };
    // The type of the input, the output or the binding: the type child of the node.
    let ty = cst.child_nodes(place).find(|&n| cst.kind(n).class() == Class::Type && cst.is_complete(n));
    // A function type that no `uses` closes: a clock after it belongs to its
    // result (S-367), so the type is parenthesized to take one after it.
    let open = |t: NodeId| cst.kind(t) == NodeKind::FnType && !has_effects(cst, t);
    if in_flow(place)
        && !has_clock(place)
        && let Some(ty) = ty
    {
        let s = cst.span(ty);
        let at = clock_text(cst, text, clock);
        let edits = if !open(ty) {
            let mut e = out.edits("");
            e.push(insert_apart(s.file, s.end, &at, marks));
            e
        } else if out.clock.end == s.end {
            // The clock was the end of the function type: the `)` goes where
            // the type ends without it, and the clock stays (R-237, S-251).
            vec![Edit::insert(s.file, s.start, "("), Edit::insert(s.file, out.before, ")")]
        } else {
            let mut e = vec![Edit::insert(s.file, s.start, "(")];
            e.extend(out.edits(""));
            e.push(insert_apart(s.file, s.end, &format!("){at}"), marks));
            e
        };
        return Some(vec![Fix::new("write the clock after the type", edits)]);
    }
    if matches!(cst.kind(place), NodeKind::LetStmt | NodeKind::VarStmt)
        && !has_clock(place)
        && let Some(fixes) = to_value(cst, text, clock, place, (marks, side, second))
        && !fixes.is_empty()
    {
        return Some(fixes);
    }
    // A clock in the type of a binding of `move a` is taken out below.
    if *side == Side::Move {
        *side = Side::Flow;
    }
    // Taken out of the end of a function type that no `uses` closes, the
    // clock after the type would become its result's (S-367): the function
    // type is parenthesized (`g: (fn(F32) -> F32) at sample`).
    if has_clock(place)
        && let Some(ty) = ty.filter(|&t| open(t))
        && cst.span(ty).end == out.clock.end
    {
        let s = cst.span(ty);
        let mut edits = vec![Edit::insert(s.file, s.start, "(")];
        edits.extend(out.edits(")"));
        return Some(vec![Fix::new("remove the clock", edits)]);
    }
    Some(vec![Fix::new("remove the clock", out.edits(""))])
}

/// The function type `ty` ends with its effect row (`uses {…}`), which closes
/// it: a clock after it is the clock of its position.
fn has_effects(cst: &Cst, ty: NodeId) -> bool {
    cst.child_nodes(ty).any(|n| cst.kind(n) == NodeKind::EffectRow)
}
