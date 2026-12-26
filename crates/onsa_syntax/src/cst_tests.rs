//! Tests of the CST (R-86, W3-01): the round trip, the invariants, where the
//! trivia go, the positions, the levels the parser counts (spec §2.5).

use std::path::{Path as FsPath, PathBuf};

use onsa_diag::{FileId, Span};

use crate::ast::*;
use crate::cst::{Cst, Elem, NodeId, NodeKind};
use crate::token::TokenKind;

fn parse(src: &str) -> crate::Parsed {
    crate::parse(FileId(0), src)
}

pub(crate) fn root_dir() -> PathBuf {
    FsPath::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// Every `.onsa` file under `dir`, sorted, with its path from `root`.
pub(crate) fn onsa_files(dir: &FsPath, root: &FsPath, out: &mut Vec<(String, String)>) {
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    let mut paths: Vec<PathBuf> = entries.map(|e| e.unwrap().path()).collect();
    paths.sort();
    for p in paths {
        if p.is_dir() {
            onsa_files(&p, root, out);
        } else if p.extension().is_some_and(|x| x == "onsa") {
            let rel = p.strip_prefix(root).unwrap().to_string_lossy().replace('\\', "/");
            if let Ok(text) = std::fs::read_to_string(&p) {
                out.push((rel, text));
            }
        }
    }
}

/// Every `.onsa` file under `tests/`, `std/` and `examples/`, sorted.
pub(crate) fn repo_files() -> Vec<(String, String)> {
    let root = root_dir();
    let mut out = Vec::new();
    for d in ["tests", "std", "examples"] {
        onsa_files(&root.join(d), &root, &mut out);
    }
    out
}

fn try_parse(src: &str) -> Option<crate::Parsed> {
    std::panic::catch_unwind(|| parse(src)).ok()
}

/// The text of the tree is the source, and the tree is valid.
fn assert_round_trip(src: &str) {
    let p = parse(src);
    assert_eq!(p.cst.text(src), src, "the CST does not give the source back");
    p.cst.validate(src).unwrap();
}

// ---------------------------------------------------------------- the round trip

#[test]
fn round_trip_of_every_repository_file() {
    let run = || {
        let files = repo_files();
        assert!(files.len() > 400, "only {} files found", files.len());
        let mut ran = 0;
        for (name, text) in &files {
            match try_parse(text) {
                Some(p) => {
                    assert_eq!(p.cst.text(text), *text, "{name}: the CST does not give the source back");
                    p.cst.validate(text).unwrap_or_else(|e| panic!("{name}: {e:?}"));
                    check_spans(&p, name);
                    check_goes_on(&p, name);
                    ran += 1;
                }
                // No file makes the lexer or the parser panic (R-01, W3-04).
                None => panic!("{name}: the parser panics"),
            }
        }
        assert!(ran > 400);
    };
    // The stack of a command (`onsa_diag::stack`): every file is at most 256
    // levels deep or stops there with E0006 (spec §2.5, W3-14).
    onsa_diag::stack::run(run);
}

#[test]
fn round_trip_of_trivia_at_the_edges_of_a_file() {
    // The inputs of W3-01/t that a case file cannot start with.
    for src in [
        "",
        "\nconst LIMIT: U32 = 16\n",
        "\n\n\n// comment\nconst LIMIT: U32 = 16\n",
        "   const LIMIT: U32 = 16\n",
        "\tconst LIMIT: U32 = 16\n",
        " \n\t\n  \t \nconst LIMIT: U32 = 16\n",
        "\r\n\r\nconst LIMIT: U32 = 16\r\n",
        "  // c\nconst LIMIT: U32 = 16\n",
        "const A: U32 = 1\r\nfn f() -> U32 {\r\n  A\r\n}\r\n",
        "\n",
        " \t  \n",
        "\r\n",
        " ",
        "\t",
        "// only a comment",
        "/// only a doc comment",
        "\rconst LIMIT: U32 = 16\n",
        "\r",
        "const A: U32 = 1",
        "fn f() {\n  let a = 1 +\n\n    // c\n    2\n}\n",
        "fn f() {   }   \n   \n",
        "/* block */ const A: U32 = 1 /* x */\n",
    ] {
        assert_round_trip(src);
    }
}

#[test]
fn round_trip_of_sources_with_errors() {
    for src in [
        "fn f(",
        "fn f() {\n  let = 1\n  let x = 2\n}\nfn g() {}\n",
        "fn f() {}\n)\n",
        "fn f() {} junk here\nfn g() {}\n",
        "struct A { x: }\nenum B { C { x: U32 } }\n",
        "$ fn f() {}\n",
        "fn f() {\n  let s = \"abc\n}\n",
        "impl A for B[T] {}\n",
        "fn f() { par i in 3 { } }\n",
        "fn f() { g(&mut x, &y) }\n",
        "fn f() {\n  x.\n}\n",
        "@a\n@b(\nfn f() {}\n",
        "/// d\n;\nfn f() {}\n",
        "fn f() {\n  if a { 1 }\n  else { 2 }\n}\n",
        "use a::b.{c, d}\nuse a.*\n",
        "trait T {\n  fn f()\n  fn g() {\n}\n",
        "fn f() { let x = 99999999999999999999 }\n",
        "fn f() { t.99999999999 }\n",
        "fn f() {\n  match x { Point { .. } => 1 }\n}\n",
        "}}}\n{{{\n",
    ] {
        assert_round_trip(src);
    }
}

// ---------------------------------------------------------------- the shape of the tree

fn kinds_of(cst: &Cst, n: NodeId) -> Vec<String> {
    cst.children(n)
        .iter()
        .map(|e| match *e {
            Elem::Node(c) => format!("{}{}", cst.kind(c).name(), if cst.is_complete(c) { "" } else { "!" }),
            Elem::Token(t) => format!("{:?}", cst.token(t).kind),
        })
        .collect()
}

fn find(cst: &Cst, kind: NodeKind) -> Vec<NodeId> {
    let mut out = Vec::new();
    let mut stack = vec![cst.root()];
    while let Some(n) = stack.pop() {
        if cst.kind(n) == kind {
            out.push(n);
        }
        stack.extend(cst.child_nodes(n));
    }
    out.sort();
    out
}

#[test]
fn trivia_between_items_belong_to_the_file_and_doc_comments_to_the_item() {
    let src = "// c\n\n/// a\n\n// b\n/// d\nfn f() {}\n\nconst A: U32 = 1\n";
    let p = parse(src);
    let root = p.cst.root();
    assert_eq!(
        kinds_of(&p.cst, root),
        ["Comment", "Newline", "Newline", "Item", "Newline", "Newline", "Item", "Newline", "Eof"]
    );
    let item = find(&p.cst, NodeKind::Item)[0];
    assert_eq!(kinds_of(&p.cst, item), ["Docs", "Newline", "Fn"]);
    let docs = find(&p.cst, NodeKind::Docs)[0];
    assert_eq!(kinds_of(&p.cst, docs), ["DocComment", "Newline", "Newline", "Comment", "Newline", "DocComment"]);
    // The AST span of the item starts at `fn`; its doc comments (on the CST, D-02) are the two `///`.
    let ast_item = p.ast.item(p.ast.root[0]);
    assert_eq!(&src[ast_item.span.start as usize..ast_item.span.end as usize], "fn f() {}");
    assert_eq!(crate::docs::doc_comments(&p.cst, item).len(), 2);
}

#[test]
fn statement_newlines_are_children_of_the_block_and_continuations_are_inside() {
    let src = "fn f() {\n  let a = x +\n    y\n  a\n}\n";
    let p = parse(src);
    let block = find(&p.cst, NodeKind::Block)[0];
    assert_eq!(
        kinds_of(&p.cst, block),
        ["LBrace", "Newline", "Whitespace", "LetStmt", "Newline", "Whitespace", "ExprStmt", "Newline", "RBrace"]
    );
    let bin = find(&p.cst, NodeKind::BinaryExpr)[0];
    assert_eq!(kinds_of(&p.cst, bin), ["PathExpr", "Whitespace", "Plus", "Newline", "Whitespace", "PathExpr"]);
}

#[test]
fn trailing_trivia_leave_the_node() {
    let src = "fn f() {\n  g(1, // one\n    2)\n}\n";
    let p = parse(src);
    let args = find(&p.cst, NodeKind::ArgList)[0];
    assert_eq!(
        kinds_of(&p.cst, args),
        ["LParen", "Arg", "Comma", "Whitespace", "Comment", "Newline", "Whitespace", "Arg", "RParen"]
    );
}

#[test]
fn an_error_leaves_incomplete_nodes_and_an_error_node() {
    let src = "fn a() {\n  let = 1\n  x\n}\nfn b() {}\n";
    let p = parse(src);
    let root = p.cst.root();
    assert_eq!(kinds_of(&p.cst, root), ["Item!", "Newline", "Item", "Newline", "Eof"]);
    // The nodes the parser was in are closed as incomplete; the tokens from
    // the error to the next item are the `Error` node, the last child of the item.
    let item = p.cst.child_nodes(root).next().unwrap();
    assert_eq!(kinds_of(&p.cst, item), ["Fn!", "Whitespace", "Error"]);
    let f = p.cst.child_nodes(item).next().unwrap();
    assert_eq!(kinds_of(&p.cst, f), ["KwFn", "Whitespace", "Name", "ParamList", "Whitespace", "Block!"]);
    let block = find(&p.cst, NodeKind::Block)[0];
    assert_eq!(kinds_of(&p.cst, block), ["LBrace", "Newline", "Whitespace", "LetStmt!"]);
    let err = find(&p.cst, NodeKind::Error)[0];
    let s = p.cst.span(err);
    assert_eq!(&src[s.start as usize..s.end as usize], "= 1\n  x\n}");
    // `a` stays in the AST by its name, its body unread (S-59, R-71), and `b`.
    assert_eq!(p.ast.root.len(), 2);
    assert_eq!(p.ast.items.len(), 2);
    assert_eq!(p.ast.item(p.ast.root[0]).failed, Some(crate::ast::Failed::Body));
    assert!(matches!(p.ast.exprs[0].kind, crate::ast::ExprKind::Error));
    assert_eq!(p.ast.exprs.len(), 2);
}

/// An `impl` cut before its `{` was read has no item, and the AST tells it
/// (§18.1, S-850, S-897); one cut after its `{` is an item, read to the cut.
#[test]
fn an_impl_cut_in_its_heading_is_marked_and_one_cut_in_its_body_is_an_item() {
    for src in [
        "impl S[ {\n}\nfn f() {}\n",
        "impl [ {\n}\nfn f() {}\n",
        "impl\nfn f() {}\n",
        "impl",
        "impl[T\nfn f() {}\n",
        "impl S\nfn f() {}\n",
        "impl Show for S[ {\n}\nfn f() {}\n",
        "impl Show for S\nfn f() {}\n",
    ] {
        let p = parse(src);
        assert!(p.ast.unread_impl && crate::dump(&p.ast).contains("failed:heading impl"), "{src:?}");
        assert!(!p.ast.root.iter().any(|&i| matches!(p.ast.item(i).kind, ItemKind::Impl(_))), "{src:?}");
    }
    for src in ["impl S {", "impl S {\n  fn f(\n}\n", "impl S {\n}\n"] {
        let p = parse(src);
        assert!(!p.ast.unread_impl, "{src:?}");
        assert!(matches!(p.ast.item(p.ast.root[0]).kind, ItemKind::Impl(_)), "{src:?}");
    }
}

#[test]
fn junk_after_an_item_is_an_error_node_of_the_file() {
    let src = "fn f() {} junk\nfn g() {}\n";
    let p = parse(src);
    assert_eq!(kinds_of(&p.cst, p.cst.root()), ["Item", "Whitespace", "Error", "Newline", "Item", "Newline", "Eof"]);
    assert_eq!(p.ast.root.len(), 2);
}

#[test]
fn the_tree_view_shows_every_token() {
    let src = "fn f() {}\n";
    let tree = parse(src).cst.tree(src);
    assert_eq!(
        tree,
        "SourceFile@0..10\n  Item@0..9\n    Fn@0..9\n      KwFn@0..2 \"fn\"\n      Whitespace@2..3 \" \"\n      \
         Name@3..4\n        Ident@3..4 \"f\"\n      ParamList@4..6\n        LParen@4..5 \"(\"\n        RParen@5..6 \")\"\n      \
         Whitespace@6..7 \" \"\n      Block@7..9\n        LBrace@7..8 \"{\"\n        RBrace@8..9 \"}\"\n  \
         Newline@9..10 \"\\n\"\n  Eof@10..10 \"\"\n"
    );
}

#[test]
fn validate_finds_a_broken_tree() {
    let src = "fn f() {}\n";
    let p = parse(src);
    // A source longer than the tokens.
    assert!(p.cst.validate("fn f() {}\nx").is_err());
    assert!(p.cst.validate(src).is_ok());
}

/// The newlines that go on with their line, as the tree keeps them
/// ([`Cst::goes_on`]), are those of the line facts of its tokens
/// ([`crate::layout::code_tokens`]), and no other token goes on.
fn check_goes_on(p: &crate::Parsed, name: &str) {
    let (_, full, lines) = crate::layout::code_tokens(p.cst.tokens());
    let mut want = vec![false; p.cst.tokens().len()];
    for (k, &f) in full.iter().enumerate() {
        want[f as usize] = lines.goes_on(k);
    }
    for (i, &w) in want.iter().enumerate() {
        assert_eq!(p.cst.goes_on(crate::cst::TokenIdx(i as u32)), w, "{name}: token {i}");
    }
}

#[test]
fn the_tree_keeps_the_newlines_that_go_on() {
    let src = "fn f() {\n  let a = x +\n    y\n  a\n    .b\n}\n";
    let p = parse(src);
    let on: Vec<u32> = (0..p.cst.tokens().len() as u32)
        .map(crate::cst::TokenIdx)
        .filter(|&t| p.cst.goes_on(t))
        .map(|t| p.cst.token(t).span.start)
        .collect();
    // After `+`, and before `.b`.
    assert_eq!(on, [src.find("+\n").unwrap() as u32 + 1, src.find("a\n").unwrap() as u32 + 1]);
    check_goes_on(&p, "src");
}

// ---------------------------------------------------------------- positions

/// Every AST node has the span of the CST node it was made from with the
/// parentheses written around it (§18.1, S-1317), but an operator inside a
/// chain, which spans its operands inside the chain; the inside of the
/// parentheses of an expression is the span of that node.
fn check_spans(p: &crate::Parsed, name: &str) {
    let cst = &p.cst;
    let (ast, map) = (&p.ast, &p.map);
    let paren = |n| matches!(cst.kind(n), NodeKind::ParenExpr | NodeKind::ParenType | NodeKind::ParenPat);
    let written = |mut n| {
        while let Some(up) = cst.parent(n).filter(|&up| paren(up)) {
            n = up;
        }
        cst.span(n)
    };
    assert_eq!(map.items.len(), ast.items.len());
    assert_eq!(map.exprs.len(), ast.exprs.len());
    assert_eq!(map.stmts.len(), ast.stmts.len());
    assert_eq!(map.types.len(), ast.types.len());
    assert_eq!(map.pats.len(), ast.pats.len());
    for (i, item) in ast.items.iter().enumerate() {
        assert_eq!(cst.span(map.items[i]), item.span, "{name}: item {i}");
    }
    for (i, e) in ast.exprs.iter().enumerate() {
        let n = map.exprs[i];
        let s = written(n);
        if cst.kind(n) == NodeKind::BinaryExpr && matches!(e.kind, crate::ast::ExprKind::Binary { .. }) {
            assert!(s.start <= e.span.start && e.span.end <= s.end, "{name}: expr {i} inside its chain");
            continue;
        }
        assert_eq!(s, e.span, "{name}: expr {i} ({:?})", cst.kind(n));
        assert_eq!(cst.span(n), ast.inside(ExprId(i as u32)), "{name}: the inside of expr {i}");
    }
    for (i, s) in ast.stmts.iter().enumerate() {
        assert_eq!(cst.span(map.stmts[i]), s.span, "{name}: stmt {i}");
    }
    for (i, t) in ast.types.iter().enumerate() {
        assert_eq!(written(map.types[i]), t.span, "{name}: type {i}");
    }
    for (i, q) in ast.pats.iter().enumerate() {
        assert_eq!(written(map.pats[i]), q.span, "{name}: pat {i}");
    }
}

/// A list of type arguments over several lines is read (§2.5, §4.5); its
/// fmt normal form waits for S-328, so the file is an input of mode "none".
#[test]
fn a_list_of_type_arguments_over_several_lines_is_read() {
    let text = std::fs::read_to_string(root_dir().join("tests/cst/trivia_type_args_lines.onsa")).unwrap();
    let p = parse(&text);
    assert!(p.diagnostics.is_empty(), "{:?}", p.diagnostics);
}

#[test]
fn spans_come_from_the_cst() {
    for src in [
        "fn f(r: Ring[F32, -4]) {}\n",
        "@derive(PartialEq)\nstruct A { }\n",
        "fn f() { g(&mut x) + &y }\n",
        "fn f(x: &mut I32) -> I32 { x }\n",
    ] {
        check_spans(&parse(src), src);
    }
}

#[test]
fn covering_node_and_tokens_in() {
    let src = "fn f(x: F32) -> F32 {\n  g(x, 1)\n}\n";
    let p = parse(src);
    let cst = &p.cst;
    // The parameter `x: F32` (an AST `Param`, not an arena node).
    let ItemKind::Fn(f) = &p.ast.item(p.ast.root[0]).kind else { unreachable!() };
    let param_span = f.params[0].span;
    assert_eq!(cst.kind(cst.covering_node(param_span)), NodeKind::Param);
    // A name inside the parameter: the innermost node holding it is its
    // `Name`; outward come the `Param`, the `ParamList`, the `Fn`, ...
    let x = Span::new(FileId(0), 5, 6);
    let kinds: Vec<NodeKind> = cst.covering_nodes(x).map(|n| cst.kind(n)).collect();
    use NodeKind as K;
    assert_eq!(kinds, [K::Name, K::Param, K::ParamList, K::Fn, K::Item, K::SourceFile]);
    assert_eq!(cst.kind(cst.covering_node(x)), NodeKind::Name);
    assert_eq!(cst.covering_node_of(x, NodeKind::Param).map(|n| cst.kind(n)), Some(NodeKind::Param));
    // The argument `1` and the whole call.
    let one = Span::new(FileId(0), src.find("1)").unwrap() as u32, src.find("1)").unwrap() as u32 + 1);
    assert_eq!(cst.kind(cst.covering_node(one)), NodeKind::Literal);
    let call_at = src.find("g(").unwrap() as u32;
    let call = Span::new(FileId(0), call_at, call_at + 7);
    assert_eq!(cst.kind(cst.covering_node(call)), NodeKind::CallExpr);
    // Tokens: `g(x, 1)` holds 7 tokens with the space.
    let r = cst.tokens_in(call);
    let kinds: Vec<TokenKind> = r.map(|i| cst.tokens()[i].kind).collect();
    use TokenKind::*;
    assert_eq!(kinds, [Ident, LParen, Ident, Comma, Whitespace, Int, RParen]);
    // An empty span between two tokens holds none.
    let empty = Span::new(FileId(0), call_at + 2, call_at + 2);
    assert!(cst.tokens_in(empty).is_empty());
    // The AST map points at the node of the call expression.
    let call_expr = p.ast.exprs.iter().position(|e| matches!(e.kind, ExprKind::Call { .. })).unwrap();
    assert_eq!(cst.kind(p.map.exprs[call_expr]), NodeKind::CallExpr);
}

/// The doc comments of an item that follows a syntax error (W3-01/b M-1:
/// the parser takes them for the next item; they stay in its `Docs`).
const DOCS_AFTER_ERRORS: &[(&str, &[&[&str]])] = &[
    ("fn f(\n/// doc for g\nfn g() -> I32 { 1 }\n", &[&["/// doc for g"]]),
    ("fn pre(\n/// d\nfn f() {}\nfn post", &[&["/// d"]]),
    ("fn pre() {}\n/// d\nfn f(\n/// I32) {}\nfn post() {}\n", &[&[], &["/// I32) {}"]]),
    (
        "fn broken(\n/// doc for next\nfn ok() {}\n\nfn g() {\n  let x = (1,\n  l}t x = (1,\n/// stray doc\nfn h() {}\n",
        &[&["/// doc for next"], &["/// stray doc"]],
    ),
    ("struct A { x:\n}\n/// a\n\n// c\n/// b\nconst X: U32 = 1\n", &[&["/// a", "/// b"]]),
    // The member `f` is a unit of its own (S-59): `impl A` parses, without doc comments.
    // An attribute of the table (§6.5): `fn g` has no error of its own.
    ("impl A {\n  fn f(\n}\n/// d\n@fp(relaxed)\nfn g() {}\n", &[&[], &["/// d"]]),
];

#[test]
fn doc_comments_after_a_failed_item_belong_to_the_next_item() {
    for (src, want) in DOCS_AFTER_ERRORS {
        let p = parse(src);
        // The items that parsed (a failed item stays in the AST too, S-59).
        let got: Vec<Vec<&str>> = p
            .ast
            .root
            .iter()
            .filter(|&&i| p.ast.item(i).failed.is_none())
            .map(|&i| crate::docs::doc_comments(&p.cst, p.map.items[i.index()]))
            .map(|ds| ds.iter().map(|&d| p.cst.token(d).span).map(|d| &src[d.start as usize..d.end as usize]).collect())
            .collect();
        let want: Vec<Vec<&str>> = want.iter().map(|d| d.to_vec()).collect();
        assert_eq!(got, want, "{src:?}");
        // Every doc comment is in the `Docs` node of a complete item.
        for docs in find(&p.cst, NodeKind::Docs) {
            let item = p.cst.parent(docs).unwrap();
            assert_eq!(p.cst.kind(item), NodeKind::Item);
        }
        assert_round_trip(src);
    }
}

/// The levels of the subtree of `n` (spec §2.5), counted again on the
/// finished tree with the parser's one function (`Parser::height`) and its
/// reading of a binary chain (`ChainHeight`): what the parser counted while it read.
fn levels(cst: &Cst, src: &str, n: NodeId) -> u32 {
    use crate::parser::{ChainHeight, Parser};
    let kind = cst.kind(n);
    if kind == NodeKind::BinaryExpr {
        let mut chain: Option<ChainHeight> = None;
        for e in cst.children(n) {
            match *e {
                Elem::Node(c) => {
                    let h = levels(cst, src, c);
                    match &mut chain {
                        Some(ch) => ch.operand(h),
                        None => chain = Some(ChainHeight::new(h)),
                    }
                }
                Elem::Token(t) => {
                    if let Some(op) = cst.token(t).kind.binop() {
                        chain.as_mut().expect("an operand first").operator(op.group());
                    }
                }
            }
        }
        return chain.expect("a chain has operands").height();
    }
    // `for s in move xs` and `f(move x)`: the form `move` has no node of its own.
    let mut children = 0;
    let mut after_move = false;
    for e in cst.children(n) {
        match *e {
            Elem::Token(t) if cst.token(t).kind.is_trivia() => {}
            Elem::Token(t) => {
                after_move = cst.token(t).kind == TokenKind::KwMove && matches!(kind, NodeKind::ForStmt | NodeKind::Arg)
            }
            Elem::Node(c) => {
                let h = levels(cst, src, c);
                children = children.max(if after_move { Parser::height(NodeKind::MoveExpr, h) } else { h });
                after_move = false;
            }
        }
    }
    if kind == NodeKind::Literal {
        for e in cst.children(n) {
            if let Elem::Token(t) = *e
                && cst.token(t).kind == TokenKind::Str
            {
                let tok = cst.token(t);
                let lexed = crate::lex(FileId(0), src);
                let lit = crate::literal::str_lit(src, tok.span, lexed.literals.holes_in(tok.span));
                for seg in &lit.segments {
                    if let StrSeg::Interp(p) = seg {
                        children = children.max(p.segments.len() as u32 - 1);
                    }
                }
            }
        }
    }
    Parser::height(kind, children)
}

/// The levels the parser counts while it reads (the deepest unit) and the
/// levels counted again on the tree.
fn counted(src: &str) -> (u32, u32) {
    let lexed = crate::lex(FileId(0), src);
    let counted = crate::parser::Parser::new(FileId(0), src, lexed).parse_file().height;
    let p = parse(src);
    (counted, levels(&p.cst, src, p.cst.root()))
}

#[test]
fn the_parser_counts_the_levels_of_spec_2_5() {
    // Each case and its depth in levels: a function body is level 1, a form
    // of an expression, a type or a pattern and a block one level each.
    let body = |e: &str| format!("fn f() {{\n  {e}\n}}\n");
    let cases: Vec<(String, u32)> = vec![
        (body("1"), 1),
        (body("(1)"), 2),
        (body("a + b + c"), 3),
        (body("a + b * c"), 3),
        (body("a * b + c"), 3),
        (body("a + b * c * d"), 4),
        (body("lo <= x && x < hi"), 3),
        (body("a.f(x)"), 3),
        (body("f(g(x))"), 3),
        (body("-(-x)"), 4),
        (body("x as I32 as F32"), 3),
        (body("if c { 1 } else if d { 2 } else { 3 }"), 4),
        (body("match x { Some((a, b)) | None => 1 }"), 5),
        (body("match x { S { v: T { w: _ } } => 1 }"), 4),
        (body("\"{a.b.c} {d}\""), 3),
        (body("for s in move xs.a { }"), 4),
        (body("for s in xs.a { }"), 3),
        (body("f(move x.a)"), 4),
        (body("f(inout x.a)"), 3),
        (body("S { x: 1 }"), 2),
        (body("let t: Option[Option[I32]] = 1"), 3),
        (body("f(fn(x: I32) -> I32 { x })"), 4),
        ("fn f(t: (I32, (I32, I32))) {}\n".to_string(), 2),
        ("fn f(t: Option[I32]) {}\n".to_string(), 1),
        ("const C: I32 = (1)\n".to_string(), 1),
        ("impl A {\n  fn m() { (1) }\n}\n".to_string(), 2),
        ("test \"t\" {\n  assert (true)\n}\n".to_string(), 2),
        // units do not add up
        ("fn f() { (1) }\nfn g() { ((1)) }\nfn h() { 1 }\n".to_string(), 3),
    ];
    onsa_diag::stack::run(|| {
        for (k, (src, want)) in cases.iter().enumerate() {
            assert_eq!(counted(src), (*want, *want), "case {k}: {src}");
        }
        // Deep inputs under the limit: the parser and the tree agree.
        let n = 200;
        let deep = [
            body(&format!("{}1{}", "(".repeat(n), ")".repeat(n))),
            body(&format!("a{}", ".b".repeat(n))),
            // A call of a call's result is `.(` (§6.1, S-191).
            body(&format!("f(){}", ".()".repeat(n - 1))),
            body(&format!("a{}", "[0]".repeat(n))),
            body(&format!("x{}", " as A".repeat(n))),
            body(&format!("1{}", " + 1".repeat(n))),
            body(&format!("1{}", " + 1 * 1".repeat(n / 2))),
            body(&format!("if a {{ 1 }}{} else {{ 2 }}", " else if a { 1 }".repeat(n - 1))),
            body(&format!("{}x", "- ".repeat(n))),
            "fn f(\n".to_string(),
            "fn f() { a.b.c(d[0] as I32 + 1) }\nstruct S { x: Ring[F32, -4] }\n".to_string(),
        ];
        for (k, src) in deep.iter().enumerate() {
            let (counted, tree) = counted(src);
            assert_eq!(counted, tree, "deep case {k}");
            if k < 9 {
                assert!(counted > n as u32 / 2, "deep case {k}: {counted} levels");
            }
        }
    });
}

/// Over the limit: E0006 at the token that makes level 257, the unit is not
/// read further (no other diagnostic), and the units after it are read.
#[test]
fn over_the_limit_is_e0006_at_its_token() {
    let limit = crate::parser::NESTING_LIMIT as usize;
    let head = "fn f() { ";
    // (body, the byte offset of the token in the body, the token)
    let cases: Vec<(String, usize, &str)> = vec![
        (format!("{}1{}", "(".repeat(limit), ")".repeat(limit)), limit - 1, "("),
        ("(".repeat(10_000), limit - 1, "("),
        (format!("1{}", " + 1".repeat(limit)), 1 + 4 * (limit - 1) + 1, "+"),
        (format!("1{}", " + 1".repeat(10_000)), 1 + 4 * (limit - 1) + 1, "+"),
        (format!("a{}", ".b".repeat(limit)), 1 + 2 * (limit - 1), "."),
        (format!("{}x", "-(".repeat(limit)), 2 * (limit / 2 - 1) + 1, "("),
        (format!("\"{{a{}}}\"", ".b".repeat(limit)), 2 + 1 + 2 * (limit - 1), "."),
    ];
    onsa_diag::stack::run(|| {
        for (k, (b, at, token)) in cases.iter().enumerate() {
            let src = format!("{head}{b} }}\nfn g() {{ zz.( }}\n");
            let p = parse(&src);
            let got: Vec<_> =
                p.diagnostics.iter().map(|d| (d.code, d.span.start as usize, d.span.end as usize)).collect();
            let start = head.len() + at;
            assert_eq!(&src[start..start + token.len()], *token, "case {k}: the arithmetic");
            assert_eq!(got[0], (onsa_diag::Code::E0006, start, start + token.len()), "case {k}: {got:?}");
            // the second unit is read on its own: its own error
            assert_eq!(got.len(), 2, "case {k}: {got:?}");
            assert_eq!(got[1].0, onsa_diag::Code::E0002, "case {k}: {got:?}");
        }
    });
}

/// For each binary chain of `p`, the height of its tree in the AST
/// (`crate::lower`) and the height the parser counts from the CST
/// (`ChainHeight`), each operand given its place from the left as its height
/// (so that a different tree gives a different height). Returns the number of
/// chains.
fn chain_heights(p: &crate::Parsed, name: &str) -> usize {
    use crate::parser::ChainHeight;
    let ast = &p.ast;
    let binary = |e: ExprId| matches!(ast.expr(e).kind, ExprKind::Binary { .. });
    // An operand in parentheses is a leaf of the chain (§3.1).
    let operator = |e: ExprId| binary(e) && !ast.parenthesized(e);
    let mut under = vec![false; ast.exprs.len()];
    for e in &ast.exprs {
        if let ExprKind::Binary { lhs, rhs, .. } = e.kind {
            for c in [lhs, rhs].into_iter().filter(|&c| operator(c)) {
                under[c.0 as usize] = true;
            }
        }
    }
    let roots: Vec<ExprId> =
        (0..ast.exprs.len() as u32).map(ExprId).filter(|&e| binary(e) && !under[e.0 as usize]).collect();
    for &root in &roots {
        let node = p.map.exprs[root.0 as usize];
        let mut parser: Option<ChainHeight> = None;
        let mut operands = 0;
        for e in p.cst.children(node) {
            match *e {
                Elem::Node(_) => {
                    match &mut parser {
                        Some(ch) => ch.operand(operands),
                        None => parser = Some(ChainHeight::new(operands)),
                    }
                    operands += 1;
                }
                Elem::Token(t) => {
                    if let Some(op) = p.cst.token(t).kind.binop() {
                        parser.as_mut().expect("an operand first").operator(op.group());
                    }
                }
            }
        }
        // The AST's tree after its operands, without recursion.
        let (mut heights, mut leaves) = (Vec::new(), 0);
        let mut todo = vec![(root, false)];
        while let Some((e, after)) = todo.pop() {
            match ast.expr(e).kind {
                ExprKind::Binary { .. } if e != root && !operator(e) => {
                    heights.push(leaves);
                    leaves += 1;
                }
                ExprKind::Binary { lhs, rhs, .. } if !after => todo.extend([(e, true), (rhs, false), (lhs, false)]),
                ExprKind::Binary { .. } => {
                    let (r, l): (u32, u32) = (heights.pop().unwrap(), heights.pop().unwrap());
                    heights.push(l.max(r) + 1);
                }
                _ => {
                    heights.push(leaves);
                    leaves += 1;
                }
            }
        }
        let span = ast.expr(root).span;
        assert_eq!(leaves, operands, "{name}: the operands of the chain at {span:?}");
        assert_eq!(heights, [parser.expect("a chain").height()], "{name}: the chain at {span:?}");
    }
    roots.len()
}

/// The parser's height of a chain (spec §2.5) is the height of its tree in
/// the AST, which the checks of the groups read (E0010, `crate::groups`):
/// one reading of §3.1 ([`crate::ast::Chain`]).
#[test]
fn the_parser_and_the_ast_read_a_chain_alike() {
    let body = |e: &str| format!("fn f() {{\n  let v = {e}\n}}\n");
    // Each case and its number of chains.
    let cases = [
        ("a + b * c - d / e % f", 1),
        ("a * b + c * d == e && f || g", 1),
        ("lo <= x && x < hi || a == b", 1),
        ("a & b | c ^ d << e >> f", 1),
        ("a == b == c", 1),
        ("a % b + c", 1),
        ("a + b % c", 1),
        ("a && b || c && d", 1),
        ("a +% b *| c - d", 1),
        ("(a + b) * c - -d", 2),
    ];
    onsa_diag::stack::run(|| {
        for (src, n) in cases {
            assert_eq!(chain_heights(&parse(&body(src)), src), n, "{src}");
        }
        let mut chains = 0;
        for (name, text) in &repo_files() {
            chains += chain_heights(&parse(text), name);
        }
        assert!(chains > 1000, "only {chains} chains in the repository");
    });
}

#[test]
fn foreign_forms_have_no_shape_of_their_own_and_fail_their_unit() {
    // R-87 (4): the parser reads a form of another language as nothing; the
    // unit fails at it, and its tokens are in the item's `Error` node.
    let src = "impl A {\n  fn f(mut self, _: I32) { }\n}\nproc g(x: Sig[F32]) -> Sig[F32] { x }\n\
               fn h() {\n  let mut v = 1\n}\n#[derive(Eq)]\nstruct S { }\n";
    let p = parse(src);
    let codes: Vec<_> = p.diagnostics.iter().map(|d| d.code).collect();
    assert_eq!(codes, [onsa_diag::Code::E0020; 4], "{:?}", p.diagnostics);
    // `f` keeps its name and is a failed item; `h` too; `proc g` and `#[derive]` have no name read.
    let ItemKind::Impl(i) = &p.ast.item(p.ast.root[0]).kind else { unreachable!() };
    assert!(p.ast.item(i.items[0]).failed.is_some());
    let ItemKind::Fn(h) = &p.ast.item(p.ast.root[1]).kind else { unreachable!() };
    assert_eq!(h.name.name, "h");
    assert!(p.ast.item(p.ast.root[1]).failed.is_some());
    // `struct S` is read on after `#[derive(Eq)]`, which closes on its line
    // (§18.1, S-435): the attribute is an incomplete `Attr` node of its head,
    // and its derives are unknown (S-460).
    assert_eq!(p.ast.root.len(), 3, "{}", crate::dump(&p.ast));
    let ItemKind::Struct(s) = &p.ast.item(p.ast.root[2]).kind else { unreachable!() };
    assert!(matches!(s.derives, crate::ast::Derives::Unknown));
    assert!(find(&p.cst, NodeKind::Attr).iter().any(|&a| !p.cst.is_complete(a)));
    assert!(find(&p.cst, NodeKind::Error).len() >= 3);
}

#[test]
fn tokens_in_the_span_of_the_root_reach_eof() {
    let src = "\n// c\nfn f() {}\n";
    let p = parse(src);
    let r = p.cst.tokens_in(p.cst.span(p.cst.root()));
    assert_eq!(p.cst.tokens()[r.start].kind, TokenKind::KwFn);
    assert_eq!(r.end, p.cst.tokens().len());
    assert_eq!(p.cst.tokens()[r.end - 1].kind, TokenKind::Eof);
}

#[test]
fn a_broken_tree_names_where() {
    let p = parse("fn f() {}\n");
    let e = p.cst.validate("fn f() {}\nxyz").unwrap_err();
    assert_eq!((e.span.start, e.span.end), (10, 13), "{e:?}");
}

/// The kinds whose keyword takes a `~` (§2.6, §11.5) are `if` and `match`,
/// with their keywords (`par` takes none, S-1551), and every `~` the parser reads after a keyword
/// is in a node of one of them (and is the `~` of its keyword): the one list
/// ([`NodeKind::branch_keyword`]) that fmt and the rows read.
#[test]
fn the_tilde_after_a_keyword_is_in_a_node_whose_keyword_takes_it() {
    let src = "flow g(x: F32 at sample) -> F32 at sample { x }\nflow f(c: Bool at sample, x: F32 at sample) -> F32 at sample {\n  \
               let a = if~ c { g~(x) } else { x }\n  let b = match~ c {\n    true => g~(x),\n    false => x,\n  }\n  \
               par i in 0..<2 {\n    g~(x)\n  }\n  a + b\n}\n";
    let p = parse(src);
    assert!(!p.syntax_errors(), "{:?}", p.diagnostics);
    let mut seen = Vec::new();
    for (i, t) in p.cst.tokens().iter().enumerate().filter(|(_, t)| t.kind == TokenKind::Tilde) {
        let node = p.cst.kind(p.cst.token_parent(crate::cst::TokenIdx(i as u32)));
        let before = p.cst.tokens()[..i].iter().rev().find(|t| t.kind.is_code()).unwrap().kind;
        assert_eq!(node.branch_keyword(), before.is_keyword().then_some(before), "{node:?} at {:?}", t.span);
        seen.push(node);
    }
    use NodeKind::*;
    assert_eq!(seen, [IfExpr, CallExpr, MatchExpr, CallExpr, CallExpr]);
    let kinds = [(IfExpr, TokenKind::KwIf), (MatchExpr, TokenKind::KwMatch)];
    for (kind, kw) in kinds {
        assert!(kind.branch_keyword() == Some(kw) && kind.block_like(), "{kind:?}");
    }
    assert_eq!((CallExpr.branch_keyword(), ParExpr.branch_keyword()), (None, None));
}

/// The parentheses of an expression are no node (§3.1, S-1316): the tree has
/// the expression inside, of the span with its parentheses (§18.1, S-1317),
/// and the table their number and the span inside them, which the dump writes
/// back.
#[test]
fn the_parentheses_of_an_expression_are_a_count_and_an_inner_span() {
    let src = "fn f(a: I32, b: I32) -> I32 {\n  let x = (( a )) + (b * 2)\n  x\n}\n";
    let p = parse(src);
    assert!(p.diagnostics.is_empty(), "{:?}", p.diagnostics);
    let ast = &p.ast;
    let text = |s: Span| &src[s.start as usize..s.end as usize];
    let ExprKind::Binary { lhs, rhs, .. } =
        ast.exprs.iter().find(|e| matches!(e.kind, ExprKind::Binary { op: BinOp::Add, .. })).expect("a `+`").kind
    else {
        unreachable!()
    };
    assert!(matches!(ast.expr(lhs).kind, ExprKind::Path(_)) && matches!(ast.expr(rhs).kind, ExprKind::Binary { .. }));
    assert_eq!((text(ast.expr(lhs).span), text(ast.inside(lhs))), ("(( a ))", "a"));
    assert_eq!((text(ast.expr(rhs).span), text(ast.inside(rhs))), ("(b * 2)", "b * 2"));
    assert!(ast.parenthesized(lhs) && ast.parenthesized(rhs));
    assert_eq!((ast.parens[&lhs].count, ast.parens[&rhs].count), (2, 1));
    // The operator spans its operands with their parentheses.
    let plus = ast.exprs.iter().find(|e| matches!(e.kind, ExprKind::Binary { op: BinOp::Add, .. })).expect("a `+`");
    assert_eq!(text(plus.span), "(( a )) + (b * 2)");
    // No other expression is in parentheses, and the dump writes them as written.
    assert_eq!(ast.parens.len(), 2);
    let root = ast.exprs.iter().position(|e| std::ptr::eq(e, plus)).map(|i| ExprId(i as u32)).expect("the `+`");
    assert_eq!(crate::dump::dump_expr(ast, root), "(+ ((a)) ((* b 2)))");
}

/// The parentheses `lower` gives the choice of a unit's diagnostic ([`Ast::bare`]) are each pair's outer span to the
/// span inside it (§18.1, S-1317): a range at `((a) + b)` is chosen as `a + b`, through the pair of `a`, and one in
/// the parentheses or with none at its ends is chosen as it is.
#[test]
fn the_choice_of_a_diagnostic_reads_the_parentheses_of_the_ast_from_outside_in() {
    let src = "fn f(a: I32, b: I32) -> I32 {\n  ((a) + b) * 2\n}\n";
    let p = parse(src);
    assert!(p.diagnostics.is_empty(), "{:?}", p.diagnostics);
    let at = |s: &str| src.find(s).expect("in the text") as u32;
    let order = |start: u32, end: u32| {
        use onsa_diag::{Code, Diagnostic, Stage};
        let d = Diagnostic::new(Stage::Types, Code::E0401, Span::new(FileId(0), start, end), "m");
        let (s, e, ..) = d.choice_order(p.ast.bare());
        (s, e)
    };
    let (outer, sum, a) = (at("((a) + b)"), at("(a) + b"), at("a) + b"));
    let (sum_end, b_end) = (at(") * 2"), at("b) * 2") + 1);
    assert_eq!(order(outer, sum_end + 1), (a, b_end), "the pair of the sum and the pair of `a`");
    assert_eq!(order(sum, a + 2), (a, a + 1), "the pair of `a`");
    assert_eq!(order(a, b_end), (a, b_end), "in the parentheses");
    assert_eq!(order(outer, at("2\n") + 1), (a, at("2\n") + 1), "the `*`: its end is no `)`");
}

/// The token of the form of an expression ([`Ast::token`]) is the one `lower`
/// read, the same with parentheses around the expression; [`Ast::inside`] is
/// the expression in them, of every form.
#[test]
fn the_token_of_a_form_is_the_same_in_parentheses() {
    let forms = [
        ("-x", "-"),
        ("!b", "!"),
        ("if b { x } else { x }", "if"),
        ("match b { _ => x }", "match"),
        ("fn(y: I32) -> I32 { y }", "fn"),
        ("par i in 0..<2 { x }", "par"),
        ("^x", "^"),
        ("g( x, x )", "( x, x )"),
        ("g~(x)", "(x)"),
        ("a.m!()", "()"),
        ("a[0]", "[0]"),
        ("a[0][ 1 ]", "[ 1 ]"),
    ];
    for (form, token) in forms {
        let src = format!("fn f() {{\n  let p = {form}\n  let q = ({form})\n  let r = (( {form} ))\n}}\n");
        let p = parse(&src);
        assert!(!p.syntax_errors(), "{form}: {:?}", p.diagnostics);
        let (ast, text) = (&p.ast, |s: Span| &src[s.start as usize..s.end as usize]);
        let inits: Vec<ExprId> = ast
            .stmts
            .iter()
            .filter_map(|s| match s.kind {
                StmtKind::Let { init, .. } => Some(init),
                _ => None,
            })
            .collect();
        assert_eq!(inits.len(), 3, "{form}");
        for (k, &e) in inits.iter().enumerate() {
            assert_eq!(ast.parenthesized(e), k > 0, "{form}");
            assert_eq!((text(ast.token(e)), text(ast.inside(e))), (token, form), "{form} in {k} parentheses");
        }
    }
}
