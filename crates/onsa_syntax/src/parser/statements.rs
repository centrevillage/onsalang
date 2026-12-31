//! The blocks and the statements.

use super::*;

/// How the form `move` is in the tree ([`Parser::parse_move`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum MoveAs {
    /// A `MoveExpr` node: an expression in a consuming position, the
    /// scrutinee of `match move x`.
    Node,
    /// No node: only the level is counted ([`Parser::without_node`]): an
    /// argument (`f(move x)`) and the iterated value of `for`.
    Level,
}

impl<'a> Parser<'a> {
    // ------------------------------------------------------------ blocks and statements

    /// The body of a declaration or a head (`fn`, `if`, `while`, ...): a block
    /// whose `{` is on the line of the head's last token ([`Parser::e0003_unless_on_the_line`]).
    pub(super) fn parse_body(&mut self) -> PResult<Completed> {
        self.e0003_unless_on_the_line(TokenKind::LBrace);
        self.parse_block_expr()
    }

    /// Whether the next code token is `kind` (an `else`, a `with`, the `if`
    /// after `else`, the `{` of a body, a struct literal or pattern, an
    /// effect row), looked for past the line breaks whatever the context. A
    /// line break before it is the E0003 of §2.5 (S-47, S-202, R-62, S-413 to
    /// S-415): at the token (R-160), with the candidate that moves it and the
    /// rest of its line up to the end of the code before it, before the
    /// comment there (S-216, [`crate::edits::move_up`]); the reading goes on
    /// past the line breaks, as if it were on the line.
    pub(super) fn e0003_unless_on_the_line(&mut self, kind: TokenKind) -> bool {
        self.e0003_unless_on_the_line_as(kind, |word| match kind {
            TokenKind::KwElse | TokenKind::KwWith => format!("`{word}` must be on the same line as the closing `}}`"),
            TokenKind::KwIf => "the `if` after `else` must be on the line of the `else`".to_string(),
            _ => format!("`{word}` must be on the line of the last token of what it belongs to"),
        })
    }

    /// [`Parser::e0003_unless_on_the_line`] with the message of its E0003
    /// made from the word (the `else` of a `target fn` is on the line of
    /// the declaration's heading, §15.2, S-661).
    pub(super) fn e0003_unless_on_the_line_as(
        &mut self,
        kind: TokenKind,
        message: impl FnOnce(&str) -> String,
    ) -> bool {
        let i = (self.pos..self.tokens.len()).find(|&k| !self.tokens[k].kind.is_trivia()).unwrap_or(self.pos);
        let t = self.tokens[i];
        if t.kind != kind {
            return false;
        }
        if self.tokens[self.pos..i].iter().any(|t| t.kind == TokenKind::Newline) {
            let word = self.token_text(t).to_string();
            let title = format!("move `{word}` to the end of the line before");
            let fix = crate::edits::move_up(self.file, self.text, &self.all, &title, self.last_end, t, " ");
            let message = message(&word);
            // No candidate (a literal that does not close, `move_up`): the E0002 of the form.
            let code = if fix.is_some() { Code::E0003 } else { Code::E0003.without_fixes(Stage::Syntax) };
            let mut d = Diagnostic::new(Stage::Syntax, code, t.span, message).with_found(word);
            d.fixes.extend(fix);
            self.report(d);
            self.with_nl(true, |p| p.skip_newlines());
        }
        true
    }

    /// `{ stmts }` as an expression (newlines significant inside).
    pub(super) fn parse_block_expr(&mut self) -> PResult<Completed> {
        let m = self.start(NodeKind::Block)?;
        self.expect(TokenKind::LBrace)?;
        let saved = std::mem::replace(&mut self.no_struct_lit, false);
        let block = self.with_nl(true, |p| p.parse_block_body());
        self.no_struct_lit = saved;
        block?;
        Ok(self.complete(m, NodeKind::Block))
    }

    fn parse_block_body(&mut self) -> PResult<()> {
        let recover = self.recover && self.in_body();
        // Only after consuming the opening brace. Lowering and the later
        // stages read this same mark, even if the block never closes.
        if recover {
            self.events.push(Event::RecoverBody);
        }
        loop {
            self.skip_newlines();
            if self.at(TokenKind::RBrace) {
                break;
            }
            if self.at(TokenKind::Eof) {
                return Err(self.unexpected("`}`"));
            }
            if self.unit_ends_unclosed() {
                return Err(ParseError);
            }
            let start = recover.then(|| self.snapshot());
            let mut init = None;
            if let Err(e) = self.parse_line(&mut init, recover) {
                let Some(start) = start else { return Err(e) };
                self.recover_stmt(start, init)?;
            }
        }
        self.expect(TokenKind::RBrace)?;
        Ok(())
    }

    /// Only in a declaration's body or a block nested in it, never in
    /// a heading (e.g. an array length), a constant or a member list.
    fn in_body(&self) -> bool {
        let mut block = false;
        for o in self.open.iter().rev() {
            let Event::Start { kind, .. } = self.events[o.event as usize] else { continue };
            match kind {
                Some(NodeKind::Fn | NodeKind::Flow | NodeKind::Test) => return block,
                Some(NodeKind::Item) => break,
                _ => block = kind == Some(NodeKind::Block),
            }
        }
        false
    }

    /// The terminator is part of the reading: even a complete initializer
    /// followed by junk on its line is lost.
    fn parse_line(&mut self, init: &mut Option<Snapshot>, recover: bool) -> PResult<()> {
        self.parse_stmt(init)?;
        match self.peek_kind() {
            TokenKind::Newline | TokenKind::RBrace => Ok(()),
            // A complete last statement before the missing closing brace.
            TokenKind::Eof if recover => Ok(()),
            _ => {
                let breaks = self.starts_only_a_line(self.peek_index(), false);
                Err(self.fail(Want::LineEnd { breaks }, "newline or `}`"))
            }
        }
    }

    /// Undo only this statement, keeping a binding through its `=` if read.
    /// Leave diagnostics for the unit. At a hard stop unwind to skip_unit
    /// with just the preceding statements, also in the enclosing blocks.
    fn recover_stmt(&mut self, start: Snapshot, init: Option<Snapshot>) -> PResult<()> {
        let depth = start.open.len();
        let first = self.skip_trivia(start.pos);
        let from = init.as_ref().map_or(first, |s| s.pos);
        let deep = self.diagnostics[start.diagnostics..].iter().any(|d| d.code == Code::E0006);
        let end = if deep { None } else { self.statement_end(first, from, &start.braces) };
        let mut keep = if end.is_some() { init.unwrap_or(start) } else { start };
        keep.diagnostics = self.diagnostics.len();
        self.restore(keep);
        let Some(end) = end else { return Err(ParseError) };
        let m = self.enter_unit(NodeKind::Error, self.tokens[from].span.start);
        for i in from..end {
            if !self.tokens[i].kind.is_trivia() {
                self.events.push(Event::Token(self.full[i]));
                self.last_end = self.tokens[i].span.end;
            }
        }
        self.pos = end;
        self.closed.clear();
        self.complete(m, NodeKind::Error);
        self.close_open(depth);
        Ok(())
    }

    /// From the first skipped token, never stop at the statement's own
    /// head. A new statement keyword can break a continuation or an open
    /// `(` or `[`, but never a nested brace. Losing a binding hides the
    /// rest of this block: a use there must not find an outer namesake.
    fn statement_end(&self, first: usize, from: usize, open: &crate::scan::OpenBrackets) -> Option<usize> {
        use TokenKind::*;
        let mut braces = open.clone();
        let base = braces.len();
        let mut lost = false;
        for i in from..self.tokens.len() {
            let kind = self.tokens[i].kind;
            if kind == Eof || self.ends_unclosed_at(i, &braces) {
                return None;
            }
            if !lost && kind == Newline && braces.len() == base && !self.lines.goes_on(i) {
                return Some(i);
            }
            if !braces.has_brace_from(base) {
                if kind == RBrace
                    || (!lost && i > first && self.lines.at_line_head(i) && self.starts_only_a_line(i, false))
                {
                    return Some(i);
                }
                // Patterns of match arms are inside their braces. Both
                // forms of replication start with the same keyword.
                lost |= matches!(kind, KwLet | KwVar | KwFor | KwPar | KwFn);
            }
            crate::scan::pair(&mut braces, &self.tokens, i, base);
        }
        None
    }

    /// A `let` after its keyword (the node `m` is open): `pat[: T] = e`.
    fn parse_let_rest(&mut self, m: Marker, init: &mut Option<Snapshot>) -> PResult<Completed> {
        self.parse_pattern()?;
        self.parse_binding(m, NodeKind::LetStmt, init)
    }

    fn parse_stmt(&mut self, init: &mut Option<Snapshot>) -> PResult<Completed> {
        // The attributes before a statement (§6.5, §12.4: `@mem(bulk) let`):
        // an `@` with a name after it (a blank or a line break between them
        // is the table's E0020, S-489, S-957; a block comment is its own E0020
        // first, S-960, as in `Parser::parse_attr`). A line break may come before the
        // statement, as before a declaration (fmt puts them on its line). Only
        // a `let` takes one (`@mem`); before any other statement, the table's
        // E0005, and the statement is read on.
        let i = self.peek_index();
        if self.tokens[i].kind == TokenKind::At
            && matches!(self.tokens[self.next_past_line_ends(i)].kind, TokenKind::Ident | TokenKind::BlockComment)
        {
            let attrs = self.parse_attrs(false)?;
            self.skip_newlines();
            if self.at(TokenKind::KwLet) {
                let m = self.precede(attrs[0].node, NodeKind::LetStmt)?;
                self.check_attrs(&attrs, Place::Let, None);
                self.bump();
                return self.parse_let_rest(m, init);
            }
            self.check_attrs(&attrs, Place::Other("a statement other than `let`"), None);
        }
        let t = self.peek();
        match t.kind {
            TokenKind::KwLet => {
                let m = self.start(NodeKind::LetStmt)?;
                self.bump();
                self.parse_let_rest(m, init)
            }
            TokenKind::KwVar => {
                let m = self.start(NodeKind::VarStmt)?;
                self.bump();
                self.parse_name(Declared::Variable, "variable name")?;
                self.parse_binding(m, NodeKind::VarStmt, init)
            }
            TokenKind::KwFor => {
                let m = self.start(NodeKind::ForStmt)?;
                self.bump();
                self.parse_pattern()?;
                self.parse_binding_clock()?;
                self.expect(TokenKind::KwIn)?;
                if self.at(TokenKind::KwMove) {
                    self.parse_move(MoveAs::Level, |p, mv| p.parse_moved_head(mv))?;
                } else {
                    self.parse_head_expr(true)?;
                }
                self.parse_body()?;
                Ok(self.complete(m, NodeKind::ForStmt))
            }
            TokenKind::KwWhile => {
                let m = self.start(NodeKind::WhileStmt)?;
                self.bump();
                self.parse_head_expr(false)?;
                self.parse_body()?;
                Ok(self.complete(m, NodeKind::WhileStmt))
            }
            TokenKind::KwBreak => {
                let m = self.start(NodeKind::BreakStmt)?;
                self.bump();
                Ok(self.complete(m, NodeKind::BreakStmt))
            }
            TokenKind::KwContinue => {
                let m = self.start(NodeKind::ContinueStmt)?;
                self.bump();
                Ok(self.complete(m, NodeKind::ContinueStmt))
            }
            TokenKind::KwReturn => {
                let m = self.start(NodeKind::ReturnStmt)?;
                self.bump();
                if !matches!(self.peek_kind(), TokenKind::Newline | TokenKind::RBrace | TokenKind::Eof) {
                    self.parse_consumed()?;
                }
                Ok(self.complete(m, NodeKind::ReturnStmt))
            }
            // `move a` on the last expression of a block (§5.2, S-100): where
            // the block stands decides the rest (the modes stage).
            TokenKind::KwMove => {
                let expr = self.parse_consumed()?;
                if self.peek_past_newlines().kind != TokenKind::RBrace {
                    return Err(self.error(
                        Code::E0002,
                        t.span,
                        "a `move` statement is written only as the last expression of a block (§5.2)",
                    ));
                }
                let m = self.precede(expr, NodeKind::ExprStmt)?;
                Ok(self.complete(m, NodeKind::ExprStmt))
            }
            TokenKind::KwAssert => {
                let m = self.start(NodeKind::AssertStmt)?;
                let kw = self.peek_index();
                self.bump();
                // Rust's `assert!(` is no negated condition (§7, S-964): the
                // table names the form at its `!`.
                let brackets = crate::scan::Brackets::of(&self.brackets, &self.tokens);
                if foreign::rust_assert(&self.tokens, &self.lines, brackets, kw).is_some() {
                    return Err(self.fail(Want::Expr, "the condition of `assert`"));
                }
                self.parse_expr()?;
                Ok(self.complete(m, NodeKind::AssertStmt))
            }
            _ => {
                debug_assert!(!crate::starts::starts_statement(t.kind), "{:?} starts a statement", t.kind);
                let expr = self.parse_expr()?;
                if self.at(TokenKind::Eq) {
                    let m = self.precede(expr, NodeKind::AssignStmt)?;
                    self.bump();
                    self.parse_consumed()?;
                    return Ok(self.complete(m, NodeKind::AssignStmt));
                }
                let m = self.precede(expr, NodeKind::ExprStmt)?;
                Ok(self.complete(m, NodeKind::ExprStmt))
            }
        }
    }

    fn parse_binding(&mut self, m: Marker, kind: NodeKind, init: &mut Option<Snapshot>) -> PResult<Completed> {
        self.parse_binding_clock()?;
        if self.eat(TokenKind::Colon).is_some() {
            self.parse_type()?;
        }
        self.parse_event_default(ClockAfter::Read)?;
        self.expect(TokenKind::Eq)?;
        *init = self.recover.then(|| self.snapshot());
        self.parse_consumed()?;
        Ok(self.complete(m, kind))
    }

    /// A clock on the binding side (§11.3, S-378): after the name or the
    /// pattern of a `let` or `var`, before its type annotation, and after the
    /// index of `for` and `par`. It is read as a clock, which is no place
    /// for one: the table reports it on the tree (`clock_on_binding`).
    pub(super) fn parse_binding_clock(&mut self) -> PResult<()> {
        if self.at(TokenKind::KwAt) {
            self.parse_clock(false)?;
        }
        Ok(())
    }

    /// An expression in a consuming position (§5.2, S-21) or where the
    /// function returns (S-100): `move <place>` or a plain expression.
    pub(super) fn parse_consumed(&mut self) -> PResult<Completed> {
        if !self.at(TokenKind::KwMove) {
            return self.parse_expr();
        }
        self.parse_move(MoveAs::Node, |p, mv| p.parse_marked(mv))
    }

    /// The form `move` at the next token (§5.2): the `move`, then `rest`
    /// reads its operand (given the `move`). It is a `MoveExpr` node or
    /// a level without one ([`MoveAs`]). The one reading of the form.
    pub(super) fn parse_move(
        &mut self,
        node: MoveAs,
        rest: impl FnOnce(&mut Self, Token) -> PResult<Completed>,
    ) -> PResult<Completed> {
        match node {
            MoveAs::Node => {
                let m = self.start(NodeKind::MoveExpr)?;
                let mv = self.bump();
                rest(self, mv)?;
                Ok(self.complete(m, NodeKind::MoveExpr))
            }
            MoveAs::Level => {
                let mv = self.bump();
                self.without_node(NodeKind::MoveExpr, mv.span, |p| rest(p, mv))
            }
        }
    }

    /// The operand of the mark `move` or `inout` (§5.2, R-42): a postfix
    /// expression, never the operand of a binary operator, `as` or `at`
    /// (`move y + 1` is E0002 at the `+`, not `move (y + 1)`).
    pub(super) fn parse_marked(&mut self, mark: Token) -> PResult<Completed> {
        let prefix = matches!(self.peek_kind(), TokenKind::Minus | TokenKind::Bang);
        let operand = if prefix { None } else { Some(self.parse_postfix()?) };
        let t = self.peek();
        match operand {
            Some(e) if !Self::operator_after(t) => Ok(e),
            _ => Err(self.marked_error(mark, t, prefix)),
        }
    }

    /// The head of `for … in move` (S-362): the `move` marks the whole head,
    /// read first as any head is. A range is the modes stage's E0703 (§7);
    /// any other operator's expression the E0002 of the mark (§5.2), at its
    /// first operator.
    fn parse_moved_head(&mut self, mark: Token) -> PResult<Completed> {
        let saved = std::mem::replace(&mut self.no_struct_lit, true);
        let prefix = matches!(self.peek_kind(), TokenKind::Minus | TokenKind::Bang).then(|| self.peek());
        let read = self.parse_prefix().and_then(|start| {
            let op = prefix.or(Some(self.peek()).filter(|&t| Self::operator_after(t)));
            Ok((
                self.parse_cast_rest(start, ClockAfter::Read)
                    .and_then(|e| self.parse_chain_rest(e, true, ClockAfter::Read))?,
                op,
            ))
        });
        self.no_struct_lit = saved;
        match read? {
            (e, Some(op)) if e.kind != NodeKind::RangeExpr => Err(self.marked_error(mark, op, prefix.is_some())),
            (e, _) => Ok(e),
        }
    }

    /// Whether `t` after an operand is a binary operator, `as` or `at`.
    fn operator_after(t: Token) -> bool {
        crate::starts::operator_after(t.kind)
    }

    /// The E0002 of a mark `move` or `inout` whose operand is not a postfix
    /// expression: at its operator `t`, a `prefix` one or after it (R-42).
    fn marked_error(&mut self, mark: Token, t: Token, prefix: bool) -> ParseError {
        let (mark, op) = (self.token_text(mark), self.token_text(t));
        let what = if prefix { "a prefix" } else { "the operand of" };
        self.error(
            Code::E0002,
            t.span,
            format!("the operand of `{mark}` is a postfix expression (a name and its fields, indexes and calls), not {what} `{op}` (§5.2)"),
        )
    }

    /// Head expression of `if` / `while` / `match` / `for` / `par`: no struct
    /// literal (S-08); ranges allowed only when `allow_range`.
    pub(super) fn parse_head_expr(&mut self, allow_range: bool) -> PResult<Completed> {
        let saved = std::mem::replace(&mut self.no_struct_lit, true);
        let r = self.parse_expr_inner(allow_range);
        self.no_struct_lit = saved;
        r
    }
}
