//! Statement recovery for position queries (§2.5, §18.1, S-59).

use onsa_diag::FileId;

use crate::ast::*;
use crate::dump::{dump_expr, dump_stmt};
use crate::{parse, parse_recovering};

const FILE: FileId = FileId(0);

#[test]
fn whole_readings_agree() {
    for src in [
        "fn f() { let x = 1 +\n\n // comment\n 2\nx\n .abs() }",
        "flow f(x: F32) -> F32 { let y = x\ny }",
        "test \"ok\" { let y = f::[Box[I32]](1)\nassert y }",
    ] {
        let normal = parse(FILE, src);
        let recovered = parse_recovering(FILE, src);
        assert!(normal.diagnostics.is_empty(), "{src}: {:?}", normal.diagnostics);
        assert!(recovered.diagnostics.is_empty(), "{src}: {:?}", recovered.diagnostics);
        assert_eq!(format!("{:?}", normal.ast), format!("{:?}", recovered.ast));
    }
}

fn body(ast: &Ast) -> ExprId {
    match &ast.item(ast.root[0]).kind {
        ItemKind::Fn(f) => f.body.unwrap(),
        ItemKind::Flow(f) => f.body,
        ItemKind::Test { body, .. } => *body,
        _ => panic!("no body"),
    }
}

// Compare the trees independently of arena numbers. Remove only Error statements
// and broken bindings from the recovered blocks. Keep every other node's span.
fn compare(src: &str, broken: &[&str]) -> Ast {
    let mut blank = src.to_owned();
    for part in broken {
        let at = blank.find(part).unwrap();
        blank.replace_range(at..at + part.len(), &" ".repeat(part.len()));
    }
    let normal = parse(FILE, &blank);
    assert!(!normal.syntax_errors(), "{blank}: {:?}", normal.diagnostics);
    let read = parse_recovering(FILE, src);
    assert!(read.syntax_errors() && read.ast.items[0].failed.is_some(), "{src}");
    assert_eq!(read.cst.text(src), src);
    let mut rest = read.ast.clone();
    let mut removed = Vec::new();
    for e in &mut rest.exprs {
        if let ExprKind::Block(b) = &mut e.kind {
            b.stmts.retain(|&s| {
                let stmt = read.ast.stmt(s);
                let id = match stmt.kind {
                    StmtKind::Let { init, .. } | StmtKind::Var { init, .. } | StmtKind::Expr(init) => init,
                    _ => return true,
                };
                if matches!(read.ast.expr(id).kind, ExprKind::Error) {
                    removed.push(stmt.span);
                    return false;
                }
                true
            });
        }
    }
    removed.sort_by_key(|s| s.start);
    let skipped: Vec<_> = removed.iter().map(|s| &src[s.start as usize..s.end as usize]).collect();
    assert_eq!(skipped, broken, "{src}");
    let tree = |a: &Ast| {
        let mut spans = Vec::new();
        for s in &a.stmts {
            spans.push(s.span);
        }
        spans.extend(a.exprs.iter().map(|e| e.span));
        spans.extend(a.pats.iter().map(|p| p.span));
        spans.extend(a.types.iter().map(|t| t.span));
        spans.retain(|s| !removed.iter().any(|r| r.start <= s.start && s.end <= r.end));
        (dump_expr(a, body(a)), spans)
    };
    assert_eq!(tree(&rest), tree(&normal.ast), "{src}");
    read.ast
}

#[test]
fn statement_boundaries() {
    for broken in ["x +", "h(a,", "xs[", "f(1, *\n 2)", "a b +\n // comment\n\n 2\n .foo()"] {
        compare(&format!("fn f() {{ let x = 1\n{broken}\nlet y = x\ny }}"), &[broken]);
    }
    compare("test \"bad\" { a b\nf(1)\nassert true }", &["a b"]);
    compare("fn f() { x +\n@mem(bulk)\nlet y = 1\ny }", &["x +"]);
}

#[test]
fn keep_bindings_through_equals() {
    for broken in
        ["let y = x +", "let y = a b", "let y = x;", "let (x, y) = h(", "var y: I32 =", "@mem(bulk)\nlet y: I32 = x +"]
    {
        let ast = compare(&format!("fn f() {{ {broken}\nlet z = y\nz }}"), &[broken]);
        let s = StmtId(0);
        let init = match ast.stmt(s).kind {
            StmtKind::Let { init, .. } if broken.starts_with("let") => init,
            StmtKind::Let { init, ty: Some(_), ref attrs, .. } if attrs.len() == 1 => init,
            StmtKind::Var { ref name, ty: Some(_), init, .. } if name.name == "y" => init,
            _ => panic!("{}", dump_stmt(&ast, s)),
        };
        assert!(matches!(ast.expr(init).kind, ExprKind::Error));
        assert!(dump_stmt(&ast, s).contains('y'));
    }
}

#[test]
fn lost_binding_stops_just_its_block() {
    for bad in ["let (x, = 1", "a b let x = 1", "let z = x var x = 1", "var x"] {
        let skipped = format!("{bad}\nlet y = x\ny");
        compare(&format!("fn f(x: I32) {{ if true {{ let a = 0\n{skipped} }}\nlet b = x\nb }}"), &[&skipped]);
    }
    compare("fn f() { a b {\nlet x = 1 }\nlet y = 2\ny }", &["a b {\nlet x = 1 }"]);
}

#[test]
fn nested_and_repeated() {
    compare("flow f(x: F32) -> F32 { a b\nlet z = x\nlet y = x *\nlet t = z\nt }", &["a b", "let y = x *"]);
    for inner in ["if c { x + }", "match c { _ => { x + } }", "fn() { x + }"] {
        compare(&format!("fn f() {{ let y = {inner}\nlet z = 2\nz }}"), &["x +"]);
    }
}

#[test]
fn error_statement_is_not_a_value() {
    let ast = compare("fn f() { let x = 1\nx + }", &["x +"]);
    let ExprKind::Block(b) = &ast.expr(body(&ast)).kind else { panic!() };
    assert!(b.tail.is_none());
    assert_eq!(b.stmts.len(), 2);
}

#[test]
fn type_argument_trial_cannot_recover() {
    // The trial as a type opens Box's argument list. Failure in the block
    // must fail the statement, even though a recovered block would fit.
    compare("fn f() { g::[Box[{ x + }]]()\nlet z = 2\nz }", &["g::[Box[{ x + }]]()"]);
}

#[test]
fn end_of_unit_keeps_the_prefix() {
    let normal = parse(FILE, "fn f() { let x = 1 }");
    for stop in ["", "\nlet y = g(", "\nlet y = g(\nfn other() {}", "\nif c { x +\nfn other() {}"] {
        let src = format!("fn f() {{ let x = 1{stop}");
        let p = parse_recovering(FILE, &src);
        assert_eq!(p.ast.root.len(), if stop.contains("fn other") { 2 } else { 1 });
        assert_eq!(dump_expr(&p.ast, body(&p.ast)), dump_expr(&normal.ast, body(&normal.ast)));
    }
}

#[test]
fn outside_a_body_is_unchanged() {
    for src in ["const X: I32 = { a b\n1 }", "fn f(x: [I32; { a b\n1 }]) {}", "impl S { x y }"] {
        let normal = parse(FILE, src);
        assert!(normal.syntax_errors());
        assert_eq!(format!("{:?}", normal.ast), format!("{:?}", parse_recovering(FILE, src).ast));
    }
}
