//! The declarations: their doc comments, attributes and visibility, the
//! dispatch on [`DECLARATIONS`](super::declarations::DECLARATIONS) and the parser of each declaration.

use super::heading::{EXTERN_HEAD, Heading};
use super::*;

impl<'a> Parser<'a> {
    // ------------------------------------------------------------ items

    /// Skip the blank lines and plain comments before an item; return the
    /// first and the last doc comment directly before it (blank lines and
    /// plain comments may come between the doc comments). This is where a
    /// doc comment is taken for the item (the `Docs` node). A `//!` there is
    /// taken too: it is not at the head of the file, and its E0004 has the
    /// candidate `///` where a `///` is taken (§2.1, [`crate::docs`]).
    pub(super) fn collect_docs(&mut self) -> Option<(usize, usize)> {
        let mut docs = None;
        loop {
            let t = self.tokens[self.pos];
            match t.kind {
                k if k.is_between_docs() => self.pos += 1,
                // A doc comment after code on its line documents nothing
                // (its E0004, [`crate::docs`]; §2.1, S-444).
                TokenKind::DocComment | TokenKind::ModuleDoc if !self.starts_its_line(self.pos) => self.pos += 1,
                TokenKind::DocComment | TokenKind::ModuleDoc => {
                    let first = docs.map_or(self.pos, |(f, _)| f);
                    docs = Some((first, self.pos));
                    self.pos += 1;
                }
                _ => break,
            }
        }
        docs
    }

    /// The doc comments before the next element of a list in which a line
    /// break is a blank (a field, a variant, an input of a flow, §2.1), as
    /// [`Parser::collect_docs`] takes them before an item.
    pub(super) fn element_docs(&mut self) -> Option<(usize, usize)> {
        let next = self.peek_index();
        let mut docs = (self.pos..next).filter(|&k| self.tokens[k].kind.is_doc() && self.starts_its_line(k));
        let first = docs.next()?;
        let last = docs.next_back().unwrap_or(first);
        self.pos = last + 1;
        Some((first, last))
    }

    /// Whether `tokens[k]` has no code before it on its line (S-444: a doc
    /// comment that does not is attached to nothing, [`crate::layout::Lines::at_line_head`]).
    fn starts_its_line(&self, k: usize) -> bool {
        self.lines.at_line_head(k)
    }

    /// The `Docs` node of the doc comments `docs` (from
    /// [`Parser::collect_docs`] or [`Parser::element_docs`]), in the node
    /// open: the one place a doc comment is attached (§2.1, S-51).
    pub(super) fn attach_docs(&mut self, docs: Option<(usize, usize)>) {
        if let Some((first, last)) = docs {
            let d = self.enter_unit(NodeKind::Docs, self.tokens[first].span.start);
            for k in first..=last {
                self.events.push(Event::Token(self.full[k]));
            }
            self.complete(d, NodeKind::Docs);
        }
    }

    /// The `//!` at the head of the file, before its first item and the doc
    /// comments of that item (§2.1): the `ModuleDocs` node, the documentation
    /// of the module.
    pub(super) fn module_docs(&mut self) {
        let mut docs = None;
        let mut k = self.pos;
        loop {
            match self.tokens[k].kind {
                k if k.is_between_docs() => {}
                TokenKind::ModuleDoc => docs = Some((docs.map_or(k, |(f, _)| f), k)),
                _ => break,
            }
            k += 1;
        }
        if let Some((first, last)) = docs {
            self.pos = last + 1;
            let d = self.enter_unit(NodeKind::ModuleDocs, self.tokens[first].span.start);
            for k in first..=last {
                self.events.push(Event::Token(self.full[k]));
            }
            self.complete(d, NodeKind::ModuleDocs);
        }
    }

    /// Open the `Item` node; its doc comments (from `collect_docs`) are its
    /// first child, `Docs`. The trivia before them belong to the enclosing list.
    pub(super) fn start_item(&mut self, docs: Option<(usize, usize)>) -> Marker {
        let start = self.peek().span.start;
        if docs.is_some() || self.starts_an_item(self.peek_index()) {
            self.item_starts.push(start);
        }
        let m = self.enter_unit(NodeKind::Item, start);
        self.attach_docs(docs);
        m
    }

    /// The attributes before a declaration, a parameter or a statement, as
    /// read ([`SeenAttr`]); the place is checked where the parser knows it
    /// ([`Parser::check_attrs`]). In the head of a declaration (`read_on`),
    /// one whose arguments do not read is read on after when it closes on
    /// its line ([`Parser::read_on_after_attribute`]), and is not among them;
    /// but not after E0006: the unit is read no further (§2.5).
    pub(super) fn parse_attrs(&mut self, read_on: bool) -> PResult<Vec<SeenAttr>> {
        let mut seen = Vec::new();
        loop {
            self.skip_newlines_if_followed_by(|k| k == TokenKind::At);
            if !self.at(TokenKind::At) {
                break;
            }
            let (at, depth, reported) = (self.peek_index(), self.open.len(), self.diagnostics.len());
            match self.parse_attr() {
                Ok(a) => seen.push(a),
                Err(_)
                    if read_on
                        && !self.diagnostics[reported..].iter().any(|d| d.code == Code::E0006)
                        && self.read_on_after_attribute(at, depth) => {}
                Err(e) => return Err(e),
            }
        }
        Ok(seen)
    }

    /// In a significant context, skip newlines only when the next real token satisfies `f`.
    fn skip_newlines_if_followed_by(&mut self, f: impl Fn(TokenKind) -> bool) {
        if self.at(TokenKind::Newline) && f(self.peek_past_newlines().kind) {
            self.skip_newlines();
        }
    }

    /// The attribute at the cursor ([`Parser::parse_attr_body`]).
    pub(super) fn parse_attr(&mut self) -> PResult<SeenAttr> {
        let at = self.peek_index();
        let m = self.start(NodeKind::Attr)?;
        self.expect(TokenKind::At)?;
        // A line break before the name is read, the table's E0020 (S-957),
        // and before a block comment, whose own E0020 is first.
        if matches!(self.tokens[self.next_past_line_ends(at)].kind, TokenKind::Ident | TokenKind::BlockComment) {
            self.skip_newlines();
        }
        let name = self.peek();
        let args = self.parse_attr_body()?;
        let done = self.complete(m, NodeKind::Attr);
        // The sole argument, when it is one name (`c`, `relaxed`, `bulk`).
        let value =
            args.and_then(|(open, close)| crate::attrs::sole_value(&self.tokens, open, close)).map(|i| self.tokens[i]);
        // The tokens of code in the parentheses (the candidates of E0005 keep the value among them).
        let arguments = args.map_or_else(Vec::new, |(open, close)| {
            self.tokens[open + 1..close].iter().filter(|t| t.kind.is_code()).copied().collect()
        });
        let args =
            args.map(|(open, close)| Span::new(self.file, self.tokens[open].span.start, self.tokens[close].span.end));
        Ok(SeenAttr { at, finish: self.events.len() - 1, node: done, span: done.span, name, args, value, arguments })
    }

    /// The name and the arguments of an attribute; the indices of the `(`
    /// and the `)` of its arguments, if any. The parentheses
    /// of one that takes a value of its list or none (`@fp`, `@export`) are
    /// a value whatever is in them (§6.5, S-834): when they do not read as
    /// arguments and close ([`crate::scan::Brackets::closing`]), they are
    /// read to their `)`, a value the table refuses.
    fn parse_attr_body(&mut self) -> PResult<Option<(usize, usize)>> {
        let name = self.peek();
        self.parse_ident("attribute name")?;
        if !self.touches(TokenKind::LParen, true, false) {
            return Ok(None);
        }
        let open = self.peek_index();
        if !crate::attrs::takes_value(self.token_text(name)) {
            return self.parse_attr_args(None).map(|close| Some((open, close)));
        }
        let (s, read) = self.trial(|p| p.parse_attr_args(None));
        // Only the general E0002: a form of its own in them (a row, E0006) is their error, and so
        // is one of the lexical stage there (E0001, and a block comment's E0020, a row found where
        // the reading stops). An item at the head of a line in them is the next one (§18.1): the
        // `(` is not closed.
        let general = self.diagnostics[s.diagnostics..].iter().all(|d| d.code == Code::E0002 && d.notes.is_empty());
        let close = crate::scan::Brackets::of(&self.brackets, &self.tokens).closing(open);
        let value = |c: usize| {
            !self.literals.errors_in(self.tokens[open].span.start, self.tokens[c].span.end)
                && !self.tokens[open..c].iter().any(|t| t.kind == TokenKind::BlockComment)
                && !(open + 1..c).any(|i| self.lines.at_line_head(i) && self.starts_an_item(i))
        };
        if let Some(c) = close.filter(|&c| read.is_err() && general && value(c)) {
            self.restore(s);
            return self.parse_attr_args(Some(c)).map(|c| Some((open, c)));
        }
        read.map(|close| Some((open, close)))
    }

    /// The parentheses of the arguments of an attribute at the cursor, read
    /// as arguments, or to the `)` at `value` ([`Parser::parse_attr_body`]):
    /// the index of the `)`.
    fn parse_attr_args(&mut self, value: Option<usize>) -> PResult<usize> {
        let m = self.start(NodeKind::AttrArgs)?;
        self.bump();
        let close = self.with_nl(false, |p| {
            while value.is_some_and(|c| p.peek_index() < c) {
                p.bump();
            }
            while value.is_none() && !p.at(TokenKind::RParen) {
                if p.at(TokenKind::Ident) && p.peek2().kind == TokenKind::Colon {
                    let a = p.start(NodeKind::AttrNamedArg)?;
                    p.parse_ident("key")?;
                    p.bump();
                    p.parse_expr()?;
                    p.complete(a, NodeKind::AttrNamedArg);
                } else if p.at(TokenKind::Str) {
                    p.expect(TokenKind::Str)?;
                } else {
                    p.parse_path("attribute argument")?;
                }
                if p.eat(TokenKind::Comma).is_none() {
                    break;
                }
            }
            let close = p.peek_index();
            p.close_list(NodeKind::AttrArgs, TokenKind::RParen)?;
            Ok(close)
        })?;
        self.complete(m, NodeKind::AttrArgs);
        Ok(close)
    }

    /// The attributes `seen` of a thing at `place`: each the table of the
    /// forms of other languages names (the old `@derive`, `@relaxed`,
    /// `@bulk`, `@mem(fast)`, [`foreign::at_read`]) or the table of the
    /// attributes refuses ([`crate::attrs::check`], E0005) is reported, and
    /// its node turns incomplete: it is no attribute of the thing (§18.1),
    /// and the unit goes on (its syntax error keeps its body unchecked). A
    /// blank or a line break after the `@` is in the candidates of these, and
    /// its own E0020 only with none of them (§6.5, S-959). The first that
    /// repeats the name of one before it is the E0005 of the repeat, whatever
    /// the arguments (§6.5, §4.5, S-490).
    pub(super) fn check_attrs(&mut self, seen: &[SeenAttr], place: Place, declaration: Option<usize>) {
        let mut repeat = onsa_diag::first_repeat(seen.iter().map(|a| self.token_text(a.name)));
        // SPEC-GAP(S-1623): a member's `@param` repeats independently of other attributes,
        // which already fail at their first occurrence. Keep the failed unit out of the signature.
        if repeat.is_some() && matches!(place, Place::Field | Place::Variant) {
            let mut params =
                seen.iter().enumerate().filter(|(_, a)| a.name.span.text_in(self.text) == crate::attrs::PARAM);
            if let (Some((i, first)), Some((j, _))) = (params.next(), params.next()) {
                repeat = Some((i, j));
                self.events[first.finish] = Event::Finish { complete: false };
                for (_, a) in params {
                    self.events[a.finish] = Event::Finish { complete: false };
                }
            }
        }
        for (k, a) in seen.iter().enumerate() {
            // A repeat whose value is wrong too (`@fp(relaxed) @fp(fast) fn h`) is the E0005 of the
            // repeat, with no candidate (S-988): the names are compared before the table.
            if let Some((before, _)) = repeat.filter(|&(_, r)| r == k) {
                let what = format!("the attribute `@{}`", self.token_text(a.name));
                let d = onsa_diag::repeated(Stage::Syntax, Code::E0005, a.span, seen[before].span, &what);
                self.report(d.with_found(self.src(a.span)));
                self.events[a.finish] = Event::Finish { complete: false };
                continue;
            }
            let own = self.read_form(a.at, Some(place), declaration) || {
                match crate::attrs::check(self.file, self.text, &self.written(a), place) {
                    Some(mut d) => {
                        let c = self.cursor(a.at, Want::Other);
                        d.fixes = std::mem::take(&mut d.fixes).into_iter().map(|f| foreign::with_mark(&c, f)).collect();
                        self.report(d);
                        true
                    }
                    None => false,
                }
            };
            if own || self.read_form(a.at, None, None) {
                self.events[a.finish] = Event::Finish { complete: false };
            }
        }
    }

    /// The attribute `a` as written, for the table ([`crate::attrs`]).
    pub(super) fn written(&self, a: &SeenAttr) -> crate::attrs::Written<'a> {
        crate::attrs::Written {
            span: a.span,
            name: self.token_text(a.name),
            args: a.args,
            value: a.value.map(|v| (v.span, self.token_text(v))),
            arguments: a.arguments.iter().map(|t| (t.span, self.token_text(*t))).collect(),
        }
    }

    /// The visibility word `pub` or `priv` (§15.1), if one is next: the
    /// index of the word. A `(` after `pub` on its line, blanks or none
    /// between (`pub(crate)`, `pub (pkg)`, `pub(super)`, S-36, S-412, S-417,
    /// S-420), is no visibility of Onsa: the parser fails at it, and the
    /// table names the form from `pub` to its `)` (`visibility_form`); one
    /// that is not closed on the line is the general E0002, with the three
    /// levels as its note. A form closed on its line with code after it there
    /// is read on after (§18.1, S-435): the `Vis` node holds it, incomplete.
    /// `what` is what was expected after the word.
    pub(super) fn parse_vis(&mut self, what: &str) -> PResult<VisRead> {
        if !matches!(self.peek_kind(), TokenKind::KwPub | TokenKind::KwPriv) {
            return Ok(VisRead::Absent);
        }
        let m = self.start(NodeKind::Vis)?;
        let word = self.peek_index();
        let t = self.bump();
        let next = self.peek_index();
        if t.kind == TokenKind::KwPub && self.tokens[next].kind == TokenKind::LParen && self.gap(next) != Gap::Newline {
            let resume = self.fail_at(Want::Other, what, Some((self.tokens[next], VISIBILITY_RULE)), None);
            let Some(resume) = resume.filter(|&r| self.on_line_after(r - 1).is_some()) else { return Err(ParseError) };
            self.read_on(resume);
            self.finish(None, false);
            return Ok(VisRead::ReadOn);
        }
        self.complete(m, NodeKind::Vis);
        Ok(VisRead::Word(word))
    }

    /// The item whose node `m` is open (doc comments, attributes, visibility, declaration).
    pub(super) fn parse_item(&mut self, ctx: ItemCtx, m: Marker) -> PResult<Completed> {
        let Heading { attrs, vis, keyword: t, declaration, place } = self.parse_heading(ctx)?;
        let Declaration { node, parse, places, .. } = *declaration;
        let next = self.peek2();
        let (places, kind) = places.of(next.kind);
        if !places.contains(&ctx) {
            let e = self.not_a_member(t, kind.map(|k| (next, k.instead)), ctx);
            // It is a declaration, a unit of its own (§18.1, R-44): its node
            // holds its keyword, so that the declarations out of place after
            // it are units of their own too, not one run of tokens.
            self.enter_unit(node, t.span.start);
            self.bump();
            return Err(e);
        }
        // S-1378: a constant of a trait takes `@mem(hot)` when it has an initializer (§6.5).
        let trait_const = ctx == ItemCtx::Trait && t.kind == TokenKind::KwConst;
        if !trait_const {
            self.check_attrs(&attrs, place, Some(self.peek_index()));
        }
        if let Some(word) = vis {
            self.judge_word(word, t.kind, ctx);
        }
        if trait_const {
            self.parse_const(ctx, &attrs)?;
        } else {
            parse(self, ctx)?;
        }
        Ok(self.complete(m, NodeKind::Item))
    }

    /// The visibility word `word` of the head of the declaration of keyword
    /// `keyword` in the list of `ctx` (§15.1, S-491): it is written on the
    /// declarations that another module names. On a block whose members have
    /// their own (an `extern` block, an `impl` of a type), on a declaration
    /// with none of its own (a `test`, an `impl` of a trait) and on a member
    /// that takes its owner's, the row is reported and the declaration is
    /// read on; `priv use` is redundant (a `use` is within its module). The
    /// members of an `impl` are the names stage's (`impl_member_pub`, S-904).
    fn judge_word(&mut self, word: usize, keyword: TokenKind, ctx: ItemCtx) {
        use foreign::WordOn::{Container, Inheriting};
        match keyword {
            TokenKind::KwUse => {
                self.read_form(word, None, None);
                self.head_word = Some(word);
            }
            // Of a type or of a trait: known after its `for` ([`Parser::parse_impl`]).
            TokenKind::KwImpl => self.head_word = Some(word),
            TokenKind::KwExtern => self.read_word(word, Container),
            TokenKind::KwTest => self.read_word(word, Inheriting),
            _ if matches!(ctx, ItemCtx::Trait | ItemCtx::Effect | ItemCtx::Handler | ItemCtx::InlineHandler) => {
                self.read_word(word, Inheriting)
            }
            _ => {}
        }
    }

    /// E0002 for the declaration at `t` (of the kind the word `kind` after
    /// it names, `target type`, with what to write instead of a form that is
    /// no declaration, `target const`) in the list of declarations of
    /// `ctx`, where it is not a member: the members are a closed list
    /// (§18.1: methods and associated constants; the operations of an
    /// `effect`, the functions of a `handler` and of an `extern`, and the
    /// opaque types of an `extern`, §14.1). A declaration with a list of its
    /// own is never a member, so declarations do not nest without bound
    /// (they count no level, spec §2.5).
    // S-263: the list of the members is closed (the ones above, by §18.1, §8.1 and §14.1); any other declaration is an E0002 with a note.
    fn not_a_member(&mut self, t: Token, kind: Option<(Token, Option<&str>)>, ctx: ItemCtx) -> ParseError {
        let (owner, members) = match ctx {
            ItemCtx::Trait => ("a `trait`", "functions and `const`s"),
            ItemCtx::Impl => ("an `impl`", "functions and `const`s"),
            ItemCtx::Effect => ("an `effect`", "its operations, declared as functions"),
            ItemCtx::Handler | ItemCtx::InlineHandler => ("a handler", "functions"),
            ItemCtx::Extern => ("an `extern` block", "functions and opaque `type`s"),
            ItemCtx::Top => onsa_diag::internal::bug(Some(t.span), "a declaration of the top level is refused there"),
        };
        let word = self.token_text(t).to_string();
        let what = kind.map_or_else(|| word.clone(), |(k, _)| format!("{word} {}", self.token_text(k)));
        let message = match kind.and_then(|(_, instead)| instead) {
            Some(instead) => format!("there is no `{what}`; {instead}"),
            None => format!("`{what}` cannot be declared in {owner}; declare it at the top level of the module"),
        };
        let d = Diagnostic::new(Stage::Syntax, Code::E0002, t.span, message)
            .with_found(word)
            .with_rule(format!("the members of {owner} are {members} (§18.1)"));
        self.report(d);
        ParseError
    }

    pub(super) fn parse_flow(&mut self, _: ItemCtx) -> PResult<()> {
        let m = self.start(NodeKind::Flow)?;
        self.bump();
        self.parse_name(Declared::Flow, "flow name")?;
        self.parse_params(true, NodeKind::Flow)?;
        self.expect(TokenKind::Arrow)?;
        self.parse_port()?;
        self.parse_body()?;
        self.complete(m, NodeKind::Flow);
        Ok(())
    }

    /// `[rt] fn name[generics](params) [-> T] [uses {..}] [body]`
    pub(super) fn parse_fn(&mut self, ctx: ItemCtx) -> PResult<()> {
        let body = match ctx {
            ItemCtx::Effect | ItemCtx::Extern => FnBody::Signature,
            ItemCtx::Trait => FnBody::Optional,
            _ => FnBody::Required,
        };
        self.parse_fn_with(body)
    }

    /// [`Parser::parse_fn`], whose body is as `body` says.
    fn parse_fn_with(&mut self, body: FnBody) -> PResult<()> {
        let m = self.start(NodeKind::Fn)?;
        self.eat(TokenKind::KwRt);
        self.expect(TokenKind::KwFn)?;
        self.parse_name(Declared::Function, "function name")?;
        self.parse_generics_opt()?;
        self.parse_params(true, NodeKind::Fn)?;
        if self.at_line_end(TokenKind::Arrow) {
            self.bump();
            self.parse_type()?;
        }
        self.parse_effect_row_opt()?;
        match body {
            FnBody::Signature | FnBody::Else => {
                if self.at(TokenKind::LBrace) {
                    let t = self.peek();
                    return Err(self.error(Code::E0002, t.span, "this declaration is a signature and takes no body"));
                }
                // The `else` on the line of the heading's last token, and its body (§15.2, S-669).
                if body == FnBody::Else
                    && self.e0003_unless_on_the_line_as(TokenKind::KwElse, |word| {
                        format!("`{word}` must be on the line of the declaration's heading")
                    })
                {
                    self.bump();
                    self.parse_body()?;
                }
            }
            FnBody::Optional => {
                if self.e0003_unless_on_the_line(TokenKind::LBrace) {
                    self.parse_block_expr()?;
                }
            }
            FnBody::Required => {
                if !self.e0003_unless_on_the_line(TokenKind::LBrace) {
                    return Err(self.unexpected("`{` (a function body)"));
                }
                self.parse_block_expr()?;
            }
        }
        self.complete(m, NodeKind::Fn);
        Ok(())
    }

    pub(super) fn parse_struct(&mut self, _: ItemCtx) -> PResult<()> {
        let m = self.start(NodeKind::Struct)?;
        self.expect(TokenKind::KwStruct)?;
        self.parse_name(Declared::Type, "struct name")?;
        self.parse_generics_opt()?;
        self.parse_derives_opt()?;
        // A tuple struct (`struct Hz(F32)`, S-39) is no struct of Onsa: the
        // parser fails at its `(` whatever the blank before it, and the table
        // names the form (`tuple_struct`).
        let l = self.start(NodeKind::FieldList)?;
        self.e0003_unless_on_the_line(TokenKind::LBrace);
        self.expect(TokenKind::LBrace)?;
        self.with_nl(false, |p| {
            while !p.at(TokenKind::RBrace) {
                if p.unit_ends_unclosed() {
                    return Err(ParseError);
                }
                let docs = p.element_docs();
                let f = p.start(NodeKind::Field)?;
                p.attach_docs(docs);
                let attrs = p.parse_attrs(false)?;
                p.check_attrs(&attrs, Place::Field, None);
                // A field inherits the visibility of its struct (§15.1):
                // `pub` on it is redundant (`field_pub`); `priv` is written
                // in any struct (S-672).
                if let VisRead::Word(word) = p.parse_vis("a field name")? {
                    if !p.late_attribute(true)? {
                        p.read_form(word, None, None);
                    }
                }
                p.parse_name(Declared::Field, "field name")?;
                p.expect(TokenKind::Colon)?;
                p.parse_type()?;
                // A `=` at the head of a line is the table's (§2.5).
                if p.at(TokenKind::Eq) && p.peek_gap() != Gap::Newline {
                    let d = p.start(NodeKind::FieldDefault)?;
                    p.bump();
                    p.parse_expr()?;
                    p.complete(d, NodeKind::FieldDefault);
                }
                p.complete(f, NodeKind::Field);
                if p.eat(TokenKind::Comma).is_none() {
                    break;
                }
            }
            p.close_list(NodeKind::FieldList, TokenKind::RBrace)?;
            Ok(())
        })?;
        self.complete(l, NodeKind::FieldList);
        self.complete(m, NodeKind::Struct);
        Ok(())
    }

    /// `: Trait + Trait` after the name and the type parameters of a struct
    /// or an enum (§6.4, S-34): the traits derived from its structure; of a
    /// trait (§6.3): its supertraits. A line break after a `+` goes on with
    /// the head (§2.5).
    fn parse_derives_opt(&mut self) -> PResult<()> {
        if !self.at(TokenKind::Colon) {
            return Ok(());
        }
        let m = self.start(NodeKind::Derives)?;
        self.bump();
        loop {
            let b = self.start(NodeKind::Bound)?;
            self.parse_path("a trait name")?;
            self.complete(b, NodeKind::Bound);
            if self.eat(TokenKind::Plus).is_none() {
                break;
            }
        }
        self.complete(m, NodeKind::Derives);
        Ok(())
    }

    pub(super) fn parse_enum(&mut self, _: ItemCtx) -> PResult<()> {
        let m = self.start(NodeKind::Enum)?;
        self.expect(TokenKind::KwEnum)?;
        let name = self.parse_name(Declared::Type, "enum name")?;
        self.parse_generics_opt()?;
        self.parse_derives_opt()?;
        let l = self.start(NodeKind::VariantList)?;
        self.e0003_unless_on_the_line(TokenKind::LBrace);
        self.expect(TokenKind::LBrace)?;
        self.with_nl(false, |p| {
            if p.at(TokenKind::RBrace) {
                return Err(p.error(Code::E0002, name.span, "an enum has at least one variant (§4.4)"));
            }
            while !p.at(TokenKind::RBrace) {
                if p.unit_ends_unclosed() {
                    return Err(ParseError);
                }
                let docs = p.element_docs();
                let v = p.start(NodeKind::Variant)?;
                p.attach_docs(docs);
                let attrs = p.parse_attrs(false)?;
                p.check_attrs(&attrs, Place::Variant, None);
                p.variant_word()?;
                p.parse_name(Declared::Variant, "variant name")?;
                // S-412: the `(` of the fields of a variant follows the
                // rule of the postfix `(` (a blank before it is E0020).
                if p.touches_bare(TokenKind::LParen)? {
                    let f = p.start(NodeKind::VariantFields)?;
                    p.bump();
                    while !p.at(TokenKind::RParen) {
                        p.parse_type()?;
                        if p.eat(TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    p.close_list(NodeKind::VariantFields, TokenKind::RParen)?;
                    p.complete(f, NodeKind::VariantFields);
                } else if p.at(TokenKind::LBrace) {
                    let t = p.peek();
                    return Err(p.error(
                        Code::E0002,
                        t.span,
                        "enum variants are tuple-like or unit; wrap named fields in a struct (§4.4)",
                    ));
                }
                p.complete(v, NodeKind::Variant);
                if p.eat(TokenKind::Comma).is_none() {
                    break;
                }
            }
            p.close_list(NodeKind::VariantList, TokenKind::RBrace)?;
            Ok(())
        })?;
        self.complete(l, NodeKind::VariantList);
        self.complete(m, NodeKind::Enum);
        Ok(())
    }

    /// A visibility word before the name of a variant (`pub A`): the variant
    /// takes the visibility of its enum (§15.1, S-491), so the word is read
    /// (the `Vis` node) and its row reported, and the name is read on. A
    /// word before no name (`pub(crate) A`) is the general E0002 at the name.
    fn variant_word(&mut self) -> PResult<()> {
        if matches!(self.peek_kind(), TokenKind::KwPub | TokenKind::KwPriv)
            && matches!(self.peek2().kind, TokenKind::Ident | TokenKind::At)
            && let VisRead::Word(word) = self.parse_vis("variant name")?
            && !self.late_attribute(true)?
        {
            self.read_word(word, foreign::WordOn::Inheriting);
        }
        Ok(())
    }

    /// `type Name = T` (alias) or `type Name` (opaque, in `extern` / `target`).
    pub(super) fn parse_type_item(&mut self, ctx: ItemCtx) -> PResult<()> {
        let m = self.start(NodeKind::TypeAlias)?;
        self.expect(TokenKind::KwType)?;
        let name = self.parse_name(Declared::Type, "type name")?;
        if self.eat(TokenKind::Eq).is_some() {
            if ctx == ItemCtx::Extern {
                return Err(self.error(Code::E0002, name.span, "an opaque type in `extern` has no definition"));
            }
            self.parse_type()?;
            self.complete(m, NodeKind::TypeAlias);
            Ok(())
        } else if ctx == ItemCtx::Extern {
            self.complete(m, NodeKind::OpaqueType);
            Ok(())
        } else if self.at(TokenKind::LBracket) {
            let rule = "a type alias has no type parameters (§4.4); a generic alias is not in this version (§19.1)";
            Err(self.fail_noting(Want::Other, "`=` (a type alias needs a definition)", self.peek(), rule))
        } else {
            Err(self.unexpected("`=` (a type alias needs a definition)"))
        }
    }

    pub(super) fn parse_trait(&mut self, _: ItemCtx) -> PResult<()> {
        let m = self.start(NodeKind::Trait)?;
        self.expect(TokenKind::KwTrait)?;
        self.parse_name(Declared::Trait, "trait name")?;
        self.parse_generics_opt()?;
        // The supertraits (§6.3, R-373): read, and not lowered (a trait is E0200 in this version).
        self.parse_derives_opt()?;
        self.parse_members(NodeKind::Trait)?;
        self.complete(m, NodeKind::Trait);
        Ok(())
    }

    /// The `impl` of a type or of a trait; the visibility word of its head
    /// (`head_word`) is judged after its `for`, and not when the head fails
    /// before it (S-491, [`Parser::judge_word`]).
    pub(super) fn parse_impl(&mut self, _: ItemCtx) -> PResult<()> {
        let word = self.head_word.take();
        let m = self.start(NodeKind::Impl)?;
        self.expect(TokenKind::KwImpl)?;
        self.parse_generics_opt()?;
        // The type parameters of `impl` after a blank (`impl [T] P[T]`, S-412)
        // are not read as an array type: a `[` with no `;` in it is the
        // list `touches` did not read.
        let at = self.peek_index();
        if self.detached.is_some_and(|d| d.at == at)
            && crate::scan::Brackets::of(&self.brackets, &self.tokens).contents(at).is_some_and(|(_, _, semi)| !semi)
        {
            return Err(self.unexpected("a type"));
        }
        let (first, _) = self.parse_type_with(ClockAfter::Read)?;
        let of_trait = self.eat(TokenKind::KwFor).is_some();
        if let Some(word) = word {
            self.read_word(word, if of_trait { foreign::WordOn::Inheriting } else { foreign::WordOn::Container });
        }
        if of_trait {
            if first.kind != NodeKind::PathType {
                return Err(self.error(Code::E0002, first.span, "expected a trait name before `for`"));
            }
            self.parse_type()?;
        }
        self.parse_members(NodeKind::Impl)?;
        self.complete(m, NodeKind::Impl);
        Ok(())
    }

    pub(super) fn parse_effect(&mut self, _: ItemCtx) -> PResult<()> {
        let m = self.start(NodeKind::Effect)?;
        self.eat(TokenKind::KwBlocking);
        self.expect(TokenKind::KwEffect)?;
        self.parse_name(Declared::Effect, "effect name")?;
        self.parse_members(NodeKind::Effect)?;
        self.complete(m, NodeKind::Effect);
        Ok(())
    }

    pub(super) fn parse_handler(&mut self, _: ItemCtx) -> PResult<()> {
        let m = self.start(NodeKind::Handler)?;
        self.expect(TokenKind::KwHandler)?;
        self.parse_name(Declared::Handler, "handler name")?;
        if self.at(TokenKind::LParen) {
            self.refuse_empty(TokenKind::LParen)?;
            self.parse_params(true, NodeKind::Handler)?;
        }
        self.expect(TokenKind::Colon)?;
        self.parse_path("effect name")?;
        self.parse_members(NodeKind::Handler)?;
        self.complete(m, NodeKind::Handler);
        Ok(())
    }

    pub(super) fn parse_const(&mut self, ctx: ItemCtx, attrs: &[SeenAttr]) -> PResult<()> {
        let keyword = self.peek_index();
        let m = self.start(NodeKind::Const)?;
        self.expect(TokenKind::KwConst)?;
        self.parse_name(Declared::Constant, "constant name")?;
        self.expect(TokenKind::Colon)?;
        self.parse_type()?;
        if ctx == ItemCtx::Trait {
            let place = if self.at(TokenKind::Eq) { Place::Const } else { Place::Other("a constant without a value") };
            self.check_attrs(attrs, place, Some(keyword));
        }
        if self.eat(TokenKind::Eq).is_some() {
            self.parse_expr()?;
        } else if ctx != ItemCtx::Trait {
            return Err(self.unexpected("`=` (a constant needs a value)"));
        }
        self.complete(m, NodeKind::Const);
        Ok(())
    }

    pub(super) fn parse_use(&mut self, _: ItemCtx) -> PResult<()> {
        let word = self.head_word.take();
        let m = self.start(NodeKind::Use)?;
        let start = word.unwrap_or(self.peek_index());
        let unit_start = self.tokens[start].span.start;
        self.expect(TokenKind::KwUse)?;
        let tree = self.start(NodeKind::UseTree)?;
        // The head of the path of a `use` reads a keyword and a reserved word
        // as a module name, as after a `.` (S-20, S-37, S-371, S-443:
        // `use test.{Gen}` in std, `use clock.{x}`); the name it takes is
        // read as a declaration's ([`Parser::check_taken`], S-594).
        let mut path = vec![self.parse_name_after_dot("module path")?];
        let mut listed = false;
        loop {
            if self.dot_apart() {
                return Err(self.fail(Want::Postfix, "a member `.` without spaces around it"));
            }
            if self.eat(TokenKind::Dot).is_none() {
                break;
            }
            if self.at(TokenKind::LBrace) {
                // An empty list is read whole after its E0002: the `use` takes no name (S-515, R-180).
                // The candidate takes out the whole `use` from `start` (its visibility word or
                // `use`), as the braces alone would make another program.
                if let Some(close) = crate::scan::empty_brackets(&self.tokens, self.peek_index()) {
                    let what = ("a `use` list with no name", EMPTY_USE_LIST_RULE, "remove the `use`");
                    self.report_empty((self.peek_index(), close), start, what);
                }
                let n = self.start(NodeKind::UseNames)?;
                self.bump();
                // Whether an element was no name, and whether a `,` was missing.
                let (mut cut, mut missing) = (false, false);
                self.with_nl(false, |p| {
                    while !p.at(TokenKind::RBrace) {
                        // The `{` is never closed and an item starts the line:
                        // the top-level recovery reports the `{` (§18.1), before
                        // a keyword is read as a name.
                        if p.unit_ends_unclosed() {
                            return Err(ParseError);
                        }
                        if p.use_element_named() {
                            let t = p.bump();
                            p.check_taken(t, &path);
                        } else {
                            p.skip_use_element(unit_start)?;
                            cut = true;
                        }
                        if p.eat(TokenKind::Comma).is_some() {
                            continue;
                        }
                        if !crate::starts::starts_element(NodeKind::UseNames, p.peek_kind()) {
                            break;
                        }
                        // Two elements with no `,` (§2.5): the next is read (R-416).
                        let _ = p.close_list(NodeKind::UseNames, TokenKind::RBrace);
                        missing = true;
                    }
                    p.close_list(NodeKind::UseNames, TokenKind::RBrace)?;
                    // A list with an element that is no name is not read whole
                    // (§15.1, §18.1, S-696): the list stays open.
                    if cut { Err(ParseError) } else { Ok(()) }
                })?;
                self.complete(n, NodeKind::UseNames);
                // Its names read whole, of a `use` that failed (R-416).
                if missing {
                    return Err(ParseError);
                }
                listed = true;
                break;
            }
            if self.at(TokenKind::Star) {
                let t = self.peek();
                return Err(self.error(
                    Code::E0002,
                    t.span,
                    "there is no glob import; list the names in `{ }` (§15.1)",
                ));
            }
            path.push(self.parse_name_after_dot("module path")?);
        }
        if let (false, Some((&last, before))) = (listed, path.split_last()) {
            self.check_taken(last, before);
        }
        self.complete(tree, NodeKind::UseTree);
        self.complete(m, NodeKind::Use);
        Ok(())
    }

    /// Whether the element of a `use` list at the cursor is a name (§15.1):
    /// a name or a keyword (whose error is [`Parser::check_taken`]) that no
    /// token makes longer, a `.`, an `as`, or a `(` or `[` that goes with it
    /// (a line break between parts them, §2.5). What follows it is read as
    /// after a name: a `,`, the `}`, the next element with no `,` (§2.5, S-696).
    fn use_element_named(&self) -> bool {
        let next = self.peek2_index();
        let kind = self.tokens[next].kind;
        let goes_with = matches!(kind, TokenKind::LParen | TokenKind::LBracket) && self.gap(next) != Gap::Newline;
        let longer = goes_with || matches!(kind, TokenKind::Dot | TokenKind::KwAs);
        crate::starts::names_a_member(self.peek_kind()) && !longer
    }

    /// An element of a `use` list that is no name (`3`, `"s"`, `a.b`, `g as
    /// h`, `{h}`, `_`): its E0002, and an `Error` node to the next `,` or `}`
    /// of the list, read on from there (§15.1, S-696). One pass forward. The
    /// `}` closes the list over a `(` or `[` open in the element, as brackets
    /// pair ([`crate::scan::pair`]); the unit ends in it where its skip ends
    /// it ([`Parser::unit_ends_here`], §18.1), from the `use` at `unit_start`.
    fn skip_use_element(&mut self, unit_start: u32) -> PResult<()> {
        if crate::starts::names_a_member(self.peek_kind()) {
            // The name an element starts with (`g` of `g as h`) is taken by no `use`;
            // the table reads the failure after it in the list.
            let e = self.start(NodeKind::Error)?;
            self.bump();
            self.complete(e, NodeKind::Error);
            let _ = self.close_list(NodeKind::UseNames, TokenKind::RBrace);
        } else {
            let _ = self.parse_name_after_dot("imported name");
        }
        if self.at(TokenKind::Comma) {
            return Ok(());
        }
        let e = self.start(NodeKind::Error)?;
        let base = self.braces.len();
        let ends = |p: &Self| match p.peek_kind() {
            TokenKind::Comma => p.braces.len() <= base,
            TokenKind::RBrace => !p.braces.iter().skip(base).any(|&b| p.tokens[b].kind == TokenKind::LBrace),
            _ => false,
        };
        while !ends(self) {
            if self.at(TokenKind::Eof) || self.unit_ends_here(self.peek_index(), unit_start) {
                return Err(ParseError);
            }
            self.bump();
        }
        self.complete(e, NodeKind::Error);
        Ok(())
    }

    /// A name a `use` takes (`t`, after the path `before`), read as the name
    /// of a declaration (§15.1, §2.2, R-266, R-275): a keyword is E0002 and a
    /// reserved word its E0200, and the `use` is read on (R-272).
    fn check_taken(&mut self, t: Token, before: &[Token]) {
        let word = self.token_text(t).to_string();
        let d = match crate::token::not_a_name(&word) {
            None => return,
            Some(NotAName::Reserved(feature)) => feature.diagnostic(Stage::Syntax, t.span, &[]),
            Some(NotAName::Keyword) => {
                let path: Vec<&str> = before.iter().map(|&s| self.token_text(s)).collect();
                let (path, n) = (path.join("."), &word);
                let rule = match before.last() {
                    Some(&parent) => format!(
                        "`{n}` is a keyword, which a `use` does not bind: take names from it with a list \
                         (`use {path}.{n}.{{…}}`), or take `{p}` and write the path from it (`use {path}`, then `{p}.{n}.…`)",
                        p = self.token_text(parent)
                    ),
                    None => format!(
                        "`{n}` is a keyword, which a `use` does not bind: take names from it with a list (`use {n}.{{…}}`)"
                    ),
                };
                Diagnostic::new(Stage::Syntax, Code::E0002, t.span, format!("expected imported name, found `{n}`"))
                    .with_rule(rule)
            }
        };
        self.report(d.with_found(word));
    }

    pub(super) fn parse_extern(&mut self, _: ItemCtx) -> PResult<()> {
        let m = self.start(NodeKind::Extern)?;
        if !self.extern_head_read_on() {
            self.expect(TokenKind::KwExtern)?;
            for (k, part) in EXTERN_HEAD.iter().enumerate() {
                if !self.extern_part(k, self.peek_index()) {
                    return Err(
                        self.unexpected(&part.map_or(TokenKind::Str.describe().to_string(), |w| format!("`{w}`")))
                    );
                }
                self.bump();
            }
        }
        self.parse_members(NodeKind::Extern)?;
        self.complete(m, NodeKind::Extern);
        Ok(())
    }

    /// `target type Name`, and `target [rt] fn …` with no body or one after
    /// `else` (§15.2, S-661, S-669); where each is written is the table's
    /// (`TARGET_PLACES` of [`DECLARATIONS`](super::declarations::DECLARATIONS)).
    /// The files of every package are read by this one rule; the names stage
    /// refuses the declarations out of `std` (S-670).
    pub(super) fn parse_target(&mut self, _: ItemCtx) -> PResult<()> {
        let m = self.start(NodeKind::Target)?;
        self.expect(TokenKind::KwTarget)?;
        match self.peek_kind() {
            TokenKind::KwType => {
                let o = self.start(NodeKind::OpaqueType)?;
                self.bump();
                self.parse_name(Declared::Type, "type name")?;
                self.complete(o, NodeKind::OpaqueType);
            }
            TokenKind::KwFn | TokenKind::KwRt => self.parse_fn_with(FnBody::Else)?,
            _ => return Err(self.unexpected("`fn` or `type` after `target`")),
        }
        self.complete(m, NodeKind::Target);
        Ok(())
    }

    pub(super) fn parse_test(&mut self, _: ItemCtx) -> PResult<()> {
        let m = self.start(NodeKind::Test)?;
        self.expect(TokenKind::KwTest)?;
        let name = self.expect(TokenKind::Str)?;
        self.check_test_name(name);
        self.parse_body()?;
        self.complete(m, NodeKind::Test);
        Ok(())
    }

    /// The name of a `test` (spec §11.8, S-244): a string literal with no
    /// interpolation, not empty, and with no control character, line
    /// separator or bidirectional control in its value
    /// ([`crate::test_name::problem`]). A name that breaks the rule is E0002
    /// of the syntax stage at the literal, with the rule as a note and no fix.
    /// The error does not stop the unit: the body is read, and the item is a
    /// failed one whose body is not checked (S-59).
    ///
    /// A hole is an interpolation whatever its form: the lexer's E0001 on the
    /// form of a hole (`{X}`, which is about the interpolation of an
    /// expression) gives way to the name's E0002. Any other error of the
    /// lexer in the literal (an escape, a hole without its `}`) makes the
    /// literal itself wrong, and the name is not checked further.
    fn check_test_name(&mut self, t: Token) {
        // The holes of this literal, found by a binary search.
        let holes: Vec<Span> = self.literals.holes_in(t.span).iter().map(|h| h.span).collect();
        // The places of the lexer's reports of a reserved word at the head of
        // a hole ([`crate::literal::Hole::reserved_head`]).
        let reserved: Vec<Span> = self.literals.holes_in(t.span).iter().filter_map(|h| h.reserved_head).collect();
        let problem = if holes.is_empty() {
            if !self.literals.ok(t.span) {
                return;
            }
            let lit = crate::literal::str_lit(self.text, t.span, &[]);
            let Some(value) = crate::test_name::value(&lit) else {
                onsa_diag::internal::bug(Some(t.span), "a literal without holes read as one with an interpolation")
            };
            match crate::test_name::problem(&value) {
                Some(p) => p,
                None => return,
            }
        } else {
            let before = self.diagnostics.len();
            let mut i = 0;
            self.diagnostics.retain(|d| {
                let lexer = i < self.lexed;
                i += 1;
                // The E0001 of the form of a hole (its span is the hole's),
                // and the report of a reserved word at its head.
                let of_hole = (d.code == Code::E0001 && holes.contains(&d.span)) || reserved.contains(&d.span);
                !(lexer && of_hole)
            });
            self.lexed -= before - self.diagnostics.len();
            // `literals` keeps their spans: they lie in this literal, which
            // no other name shares.
            "the name of a test cannot hold an interpolation".to_string()
        };
        let d = Diagnostic::new(Stage::Syntax, Code::E0002, t.span, problem)
            .with_found(self.src(t.span).to_string())
            .with_rule(crate::test_name::RULE);
        self.report(d);
    }

    /// The members of a declaration of `kind`, in the list of
    /// [`ItemCtx::of_members`].
    fn parse_members(&mut self, kind: NodeKind) -> PResult<()> {
        let Some(ctx) = ItemCtx::of_members(kind) else {
            onsa_diag::internal::bug(Some(self.peek().span), format!("a {kind:?} has no members"));
        };
        self.parse_item_body(ctx)
    }

    /// `{ item NL item NL ... }` for trait / impl / effect / handler / extern bodies.
    pub(super) fn parse_item_body(&mut self, ctx: ItemCtx) -> PResult<()> {
        let m = self.start(NodeKind::ItemList)?;
        self.e0003_unless_on_the_line(TokenKind::LBrace);
        self.expect(TokenKind::LBrace)?;
        let base = self.braces.len();
        self.with_nl(true, |p| {
            loop {
                let doc = p.collect_docs();
                if p.at(TokenKind::RBrace) {
                    break;
                }
                if p.at(TokenKind::Eof) {
                    return Err(p.unexpected("`}`"));
                }
                // The `{` of the list is never closed, and an item starts on a
                // line indented as much as or less than the line of the `{`:
                // the list ends there, and the item is the next of the file
                // (§18.1). The top-level recovery reports the `{`. A correct
                // program closes every `{`, so its reading does not change.
                if ctx != ItemCtx::InlineHandler && p.unit_ends_unclosed() {
                    return Err(ParseError);
                }
                let start = p.peek().span.start;
                let (depth, reported) = (p.open.len(), p.diagnostics.len());
                let item = p.start_item(doc);
                let around = p.unit_brackets;
                if ctx != ItemCtx::InlineHandler {
                    p.unit_brackets = base;
                }
                let read = p.parse_item(ctx, item);
                p.unit_brackets = around;
                if let Err(e) = read {
                    // A member is a unit of its own (spec §18.1, S-59): the
                    // list goes on after it. The handler written inside an
                    // expression is part of the unit around it.
                    if ctx == ItemCtx::InlineHandler {
                        return Err(e);
                    }
                    p.close_open(depth + 1);
                    p.skip_unit(start, base, true, false);
                    p.close_open(depth);
                    p.failed_unit_reported(start, reported);
                    continue;
                }
                match p.peek_kind() {
                    TokenKind::Newline | TokenKind::RBrace => {}
                    _ if ctx == ItemCtx::InlineHandler => return Err(p.unexpected("newline or `}`")),
                    _ => {
                        // The tokens after the member on its line are of its
                        // unit (`crate::units`, S-274).
                        let _ = p.unexpected("newline or `}`");
                        p.skip_unit(start, base, true, true);
                    }
                }
            }
            p.expect(TokenKind::RBrace)?;
            Ok(())
        })?;
        self.complete(m, NodeKind::ItemList);
        Ok(())
    }
}

/// An attribute as the parser read it ([`Parser::parse_attrs`]), for the
/// check of its place ([`Parser::check_attrs`]).
pub(super) struct SeenAttr {
    /// The index of its `@`.
    at: usize,
    /// The index of the `Finish` event of its node.
    finish: usize,
    /// Its node (a `let` that it is before wraps it, `Parser::parse_stmt`).
    pub(super) node: Completed,
    span: Span,
    name: Token,
    /// The span of its parentheses with what is in them.
    args: Option<Span>,
    /// Its sole argument, when that is one name.
    value: Option<Token>,
    /// The tokens of code in its parentheses.
    arguments: Vec<Token>,
}

/// The visibility before a declaration or a field, as [`Parser::parse_vis`] read it.
pub(super) enum VisRead {
    Absent,
    /// The word `pub` or `priv` (its index).
    Word(usize),
    /// A visibility of another language, reported; the reading goes on after it.
    ReadOn,
}

/// The note of a visibility of another language (§15.1).
const VISIBILITY_RULE: &str = "the visibility is `pub` (out of the package), no word (within the package) or `priv` (within the module); there is no other form (§15.1)";
const EMPTY_USE_LIST_RULE: &str = "a `use` list is one or more names; a `use` that brings in nothing is not written, and without its braces it would be another `use`, which brings in the module (`use std.math` brings in `math`, §15.1)";
