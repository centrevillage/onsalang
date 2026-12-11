//! W8-04 U6-2b: a path of fields taken out of a value made (sema's
//! `TempRest` point, S-85, §12.2). The lowering names the value, drops the
//! rest of it there (each sibling of each step of a kind of drop at the
//! instance) and takes the path (its `Move`, of a Copy one its read), with
//! nothing between; a head of such a path is a value made, whose bindings
//! move its parts. V-11 reads the `Move` as a path moved.

const SRC: &str = "pub struct H {\n  b: Buf[F32],\n  n: U32,\n}\n\
pub struct W {\n  h: H,\n  o: Option[Buf[F32]],\n  xs: [Buf[F32]; 2],\n  b: Buf[F32],\n  k: U32,\n}\n\
pub struct P {\n  b: Buf[F32],\n  n: U32,\n}\n\
pub struct G[T: ?Dup] {\n  t: T,\n  b: Buf[F32],\n}\n\
fn mk(n: U32) -> Buf[F32] uses {Alloc} {\n  Buf.zeroed(n)\n}\n\
fn mkh(n: U32) -> H uses {Alloc} {\n  H { b: mk(n), n: n }\n}\n\
fn mkw(n: U32) -> W uses {Alloc} {\n  W { h: mkh(n), o: Some(mk(n)), xs: [mk(1), mk(2)], b: mk(n), k: n }\n}\n\
fn mkp(n: U32) -> P uses {Alloc} {\n  P { b: mk(n), n: n }\n}\n\
fn mkg[T: ?Dup](move t: T) -> G[T] uses {Alloc} {\n  G { t: move t, b: mk(1) }\n}\n\
fn take(move h: H) -> U32 uses {Alloc} {\n  h.n\n}\n\
fn takeb(move b: Buf[F32]) -> U32 uses {Alloc} {\n  b.len()\n}\n\
fn take_x(move h: H, x: U32) -> U32 uses {Alloc} {\n  h.n + x\n}\n\
fn ok(n: U32) -> Option[U32] {\n  if n == 0 { None } else { Some(n) }\n}\n\
fn one(n: U32) -> U32 uses {Alloc} {\n  take(mkw(n).h)\n}\n\
fn deep(n: U32) -> U32 uses {Alloc} {\n  takeb(mkw(n).h.b)\n}\n\
fn copy_rest(n: U32) -> U32 uses {Alloc} {\n  takeb(mkp(n).b)\n}\n\
fn gen[T: ?Dup](move t: T) -> T uses {Alloc} {\n  mkg(move t).t\n}\n\
fn uses_gen(n: U32) -> U32 uses {Alloc} {\n  gen(n) + takeb(gen(mk(n)))\n}\n\
fn exits(n: U32, k: U32) -> Option[U32] uses {Alloc} {\n  Some(take_x(mkw(n).h, ok(k)?))\n}\n\
fn heads(n: U32) -> U32 uses {Alloc} {\n  let r = match mkw(n).o {\n    Some(b) => b.len(),\n    None => 0,\n  }\n  \
var s: U32 = r\n  for b in mkw(n).xs {\n    s = s + b.len()\n  }\n  let H { b: c, n: _ } = mkw(n).h\n  s + c.len()\n}\n";

fn module() -> &'static crate::ir::Module {
    use std::sync::OnceLock;
    static M: OnceLock<crate::ir::Module> = OnceLock::new();
    M.get_or_init(|| super::core(SRC))
}

/// The Core of the function `name`, its lines trimmed and joined by `; `.
fn body(name: &str) -> String {
    let d = crate::dump::dump_item(module(), name);
    assert!(!d.is_empty(), "no function {name}:\n{}", crate::dump::dump(module()));
    d.lines().skip(1).map(str::trim).filter(|l| !l.is_empty() && *l != "}").collect::<Vec<_>>().join("; ")
}

/// The value is named, the rest of it dropped there, surely, then the
/// path moved: the siblings of each step of a kind of drop (a field of no
/// kind of drop, none: `H.n`, `P.n`, `W.k`), the deepest last.
#[test]
fn the_rest_is_dropped_where_the_path_is_moved() {
    assert_eq!(
        body("t.one"),
        "let __tmp: t.W = t.mkw(n); drop __tmp.1 via __drop.N24_std.core.Option__Buf_F32; \
         drop __tmp.2 via __drop.A2_Buf_F32; drop __tmp.3; t.take(move move __tmp.0)"
    );
    let deep = body("t.deep");
    assert!(deep.ends_with("drop __tmp.3; t.takeb(move move __tmp.0.0)"), "{deep}");
    assert!(!deep.contains("__tmp.0.1") && deep.matches("; drop ").count() == 3, "{deep}");
    assert_eq!(body("t.copy_rest"), "let __tmp: t.P = t.mkp(n); t.takeb(move move __tmp.0)");
}

/// Of an instance of a generic, the type of the path at the instance: a
/// Copy one read, another moved; the rest dropped alike.
#[test]
fn an_instance_takes_the_path_by_its_type() {
    assert_eq!(body("t.gen__U32"), "let __tmp: t.G__U32 = t.mkg__U32(move t); drop __tmp.1; __tmp.0");
    assert_eq!(
        body("t.gen__Buf_F32"),
        "let __tmp: t.G__Buf_F32 = t.mkg__Buf_F32(move move t); drop __tmp.1; move __tmp.0"
    );
}

/// A path a call takes that waits for a later argument that exits (`?`):
/// the rest is dropped before the later argument (not with the `Move` at
/// the call), the field taken is not named but held, and the exit drops
/// it; the call takes it (R-576).
#[test]
fn an_exit_after_the_path_drops_the_field_taken() {
    let e = body("t.exits");
    let made = "let __tmp: t.W = t.mkw(n); drop __tmp.1 via __drop.N24_std.core.Option__Buf_F32; \
                drop __tmp.2 via __drop.A2_Buf_F32; drop __tmp.3; let __try";
    assert!(e.starts_with(made), "{e}");
    assert!(e.contains("None => {; drop __tmp.0 via __drop.N3_t.H; return std.core.Option__U32.None"), "{e}");
    assert!(e.ends_with("t.take_x(move move __tmp.0, __w))"), "{e}");
    assert_eq!(e.matches("drop __tmp").count(), 4, "{e}");
}

/// A head of a path taken out (a `match`, a `for`, a `let` that takes a
/// value apart) is a value made: named by a `let` that owns it, its parts
/// moved by the bindings.
#[test]
fn a_head_of_a_path_taken_out_is_a_value_made() {
    let h = body("t.heads");
    for want in [
        "drop __tmp@6.3; let __match: std.core.Option__Buf_F32 = move __tmp@6.1; let r: U32 = switch __match {; \
         Some => {; let b@1: Buf[F32] = move payload(__match, Some, 0)",
        "drop __tmp@9.3; let __seq: [Buf[F32]; 2] = move __tmp@9.2",
        "let b@4: Buf[F32] = move __seq[known __i]",
        "drop __tmp@12.3; let __struct: t.H = move __tmp@12.0; let c: Buf[F32] = move __struct.0",
    ] {
        assert!(h.contains(want), "{want}\n{h}");
    }
}

/// V-11 reads the `Move` of the path as a path moved: the Core lowered
/// passes with no read of a path of a temporary made opaque (U6-2's rule
/// `owned_taken`, which U6-2b removed), and the form before U6-2b (the path read, no rest
/// dropped) leaves the root live where the function returns; so does each
/// change alone, as a path moved or dropped leaves its root of a tree of
/// its parts (U6-3, decided 1), of a leaf live.
#[test]
fn v11_reads_the_path_moved_and_rejects_the_form_before() {
    use crate::ir::{Expr, ExprKind, Place, StmtKind};
    let m = module();
    assert_eq!(crate::verify::verify_form(m, m.form), Ok(()));
    for (read, dropped) in [(true, false), (true, true), (false, false)] {
        let mut m = m.clone();
        let f = m.fns.iter_mut().find(|f| f.name == "t.one").expect("t.one");
        let root_ty = f.locals.iter().find(|l| l.name == "__tmp").expect("__tmp").ty;
        let b = f.body.as_mut().expect("a body");
        b.stmts.retain(|s| dropped || !matches!(s.kind, StmtKind::Drop { .. }));
        let Some(ExprKind::Call { args, .. }) = b.value.as_deref_mut().map(|v| &mut v.kind) else { panic!("a call") };
        let x = &mut args[0].expr;
        let ExprKind::Move(Place::Field(root, i)) = &x.kind else { panic!("a path moved") };
        let Place::Local(l) = **root else { panic!("of a local") };
        let base = Box::new(Expr::new(root_ty, x.span, ExprKind::Local(l)));
        if read {
            x.kind = ExprKind::Field { base, index: *i };
        }
        let e = crate::verify::verify_form(&m, m.form).expect_err("rejected");
        assert!(
            e.message.contains("`__tmp` left where the function returns while it is live"),
            "{read} {dropped}: {e}"
        );
    }
}
