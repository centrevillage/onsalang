//! Computed lengths and const arguments (§4.5), cycles and failed reads (§6.6, §18.1).

use crate::test_support::sweep::{Rng, Texts, check_file, check_input, input_of};

#[test]
fn computed_and_literal_const_arguments_agree() {
    let helpers = "fn mk[const K: U32]() -> [F32; K] { [0.0; K] }\n\
                   fn sz[const K: U32](x: [F32; K]) -> U32 { K }\n\
                   struct W[const K: U32] { a: [F32; K] }\n\
                   fn wrap[const K: U32]() -> W[K] { W { a: [0.0; K] } }\n";
    let roots = [
        "const A: U32 = mk::[N]().len()",
        "const A: U32 = sz(mk::[N]())",
        "fn f() -> U32 {\n  let z = mk::[N]()\n  z.len()\n}\nconst A: U32 = f()",
        "fn f() -> [F32; N] { mk::[N]() }\nconst A: U32 = f().len()",
        "const A: U32 = wrap::[N]().a.len()",
        "fn f() -> U32 { mk::[N]().len() }\nconst A: U32 = f()",
    ];
    let mut sites = [
        ("fn g(y: [F32; A]) -> U32 { y.len() }", 0),
        ("fn g() -> U32 {\n  let y: [F32; A] = [0.0; 4]\n  y.len()\n}", 0),
        ("type V = W[A]", 0),
        ("impl[const K: U32] W[K] { const SIZE: U32 = mk::[A]().len() }", 0),
        ("struct S { data: [F32; A] }", 0),
        ("fn g() -> [F32; 3] { mk::[A]() }", 1),
    ];
    let mut rng = Rng::new(912);
    let check = |src: &str| {
        let c = check_file("main.onsa", src);
        assert!(matches!(c.code, 0 | 1), "{src}\n{}", c.stderr);
        (c.code, c.diags.into_iter().map(|d| (d.code, d.line, d.col)).collect::<Vec<_>>())
    };
    for root in roots {
        rng.shuffle(&mut sites);
        for &(site, exit) in &sites[..4] {
            let src = format!("{helpers}{root}\n{site}\nconst N: U32 = 2 + 2\n");
            let literal = check(&src.replace("2 + 2", "4"));
            assert_eq!(literal.0, exit, "{src}\n{literal:?}");
            assert_eq!(check(&src), literal, "{src}");
        }
    }
    for root in [roots[0], roots[5]] {
        let src = format!("{helpers}{root}\nconst N: U32 = A + 1\ntype V = W[A]\n");
        let (exit, ds) = check(&src);
        assert_eq!(exit, 1);
        assert!(matches!(&ds[..], [(c, _, _)] if c == "E0312"), "{src}\n{ds:?}");
    }
    for (value, code) in [("1 / 0", "E0419"), ("Nope", "E0302")] {
        for reader in [roots[0], roots[1], roots[2]] {
            let src = format!("const N: U32 = {value}\n{helpers}{reader}\ntype V = W[A]\n");
            let (exit, ds) = check(&src);
            assert_eq!(exit, 1);
            assert!(matches!(&ds[..], [(c, 1, _)] if c == code), "{src}\n{ds:?}");
        }
    }
}

#[test]
fn import_cycles_hold_constant_dependencies() {
    let mut rng = Rng::new(310);
    for (edge, helper) in [
        ("a.A + 1", ""),
        ("2 + 2", ""),
        ("f()", "fn f() -> U32 { a.A + 1 }\n"),
        ("mk::[a.A]().len()", "fn mk[const K: U32]() -> [F32; K] { [0.0; K] }\n"),
    ] {
        for reader in ["type V = [F32; a.A]", "fn g(x: [F32; a.A]) -> U32 { x.len() }", "struct S { x: [F32; a.A] }"] {
            let mut files = Texts::new();
            files.insert("main.onsa".into(), format!("use a\n{reader}\n"));
            files.insert("a.onsa".into(), "use b\npub const A: U32 = b.B + 1\n".into());
            let (file, name) = if rng.chance(50) {
                files.insert("b.onsa".into(), "use c\npub const B: U32 = c.C + 1\n".into());
                ("c.onsa", "C")
            } else {
                ("b.onsa", "B")
            };
            files.insert(file.into(), format!("use a\n{helper}pub const {name}: U32 = {edge}\n"));
            let c = check_input(&input_of("reads", &files));
            assert_eq!(c.code, 1, "{files:?}\n{}", c.stderr);
            assert!(matches!(&c.diags[..], [d] if d.code == "E0310"), "{files:?}\n{:?}", c.diags);
        }
    }
}
