//! W8-09 U1b-1: the function values of Core (`FnRef`, `Closure`,
//! `AsClosure`, of the types `FnPtr` and `Closure`) in a Core made by hand,
//! as the readers read them before any lowering makes one: the children and
//! their roles, the captures read as places, what a closure views (H1, H2,
//! H3), what the functions it names reach, the facts of its type and the
//! text of the dump.

use onsa_diag::{FileId, Span};

use crate::alias::with_views;
use crate::effects::{Own, own};
use crate::ir::*;
use crate::paths::Path;
use crate::walk::{Child, Eval, Of, Role, Shape, chain, expr_children, read_as_place, shape};

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

fn x(ty: CTy, kind: ExprKind) -> Expr {
    Expr::new(ty, sp(), kind)
}

fn local(ty: CTy, l: u32) -> Expr {
    x(ty, ExprKind::Local(LocalId(l)))
}

fn lit(n: i128) -> Expr {
    x(Types::U32, ExprKind::Lit(Lit::Int(n)))
}

fn borrow(expr: Expr) -> Arg {
    Arg { mode: Mode::Borrow, expr }
}

fn let_(l: u32, e: Expr) -> Stmt {
    Stmt { span: sp(), kind: StmtKind::Let(LocalId(l), e) }
}

fn def(name: &str, params: &[(&str, CTy)], locals: &[(&str, CTy)], ret: CTy, body: Option<Block>) -> FnDef {
    let all: Vec<Local> = params.iter().chain(locals).map(|&(n, ty)| Local::value(n, ty)).collect();
    let ps = (0..params.len()).map(|i| Param { local: LocalId(i as u32), mode: Mode::Borrow, ty: all[i].ty });
    FnDef {
        name: name.into(),
        params: ps.collect(),
        ret,
        sret: false,
        ret_local: None,
        reuse: None,
        homes: Vec::new(),
        no_fill: Vec::new(),
        rt: false,
        locals: all,
        body,
        span: sp(),
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: Vec::new(),
        env: 0,
        wrapper: false,
    }
}

/// The types of the module made by hand.
struct Tys {
    arr: CTy,
    ptr: CTy,
    clo: CTy,
    /// `fn!(U32) -> [U32; 4]`.
    made: CTy,
}

const G: FnId = FnId(0);
const INC: FnId = FnId(1);
const MK: FnId = FnId(3);
const UNUSED: FnId = FnId(4);
/// The locals of `f`.
const YS: u32 = 0;
const K: u32 = 1;
const P: u32 = 2;
const C: u32 = 3;
const D: u32 = 4;
const Q: u32 = 5;
const E: u32 = 6;

/// `g(i, xs: [U32; 4], k: U32) -> U32 env 2 { i }`, `inc(i) -> U32 { i }`,
/// `f(ys: [U32; 4], k: U32, p: fn(U32) -> U32) -> U32 { let c = closure g
/// [ys, k]; let d = as_closure(p); let q = fn inc; let e = closure g [ys];
/// 0 }` (`e` of the type `fn!(U32) -> [U32; 4]`), `mk(c: fn!(U32) -> U32) ->
/// [U32; 4]` with no body and `unused() -> U32 { 0 }`.
fn hand() -> (Module, Tys) {
    let mut m = Module::default();
    let arr = m.tys.intern(TyKind::Array(Types::U32, 4));
    let sig = |ret| Box::new(FnSig { params: vec![(Mode::Borrow, Types::U32)], ret });
    let ptr = m.tys.intern(TyKind::FnPtr(sig(Types::U32)));
    let clo = m.tys.intern(TyKind::Closure(sig(Types::U32)));
    let made = m.tys.intern(TyKind::Closure(sig(arr)));
    let i = || Some(Block { stmts: Vec::new(), value: Some(Box::new(local(Types::U32, 0))) });
    let g = def("g", &[("i", Types::U32), ("xs", arr), ("k", Types::U32)], &[], Types::U32, i());
    m.fns.push(FnDef { env: 2, wrapper: false, ..g });
    m.fns.push(def("inc", &[("i", Types::U32)], &[], Types::U32, i()));
    let stmts = vec![
        let_(C, closure(clo, &[(arr, YS), (Types::U32, K)])),
        let_(D, x(clo, ExprKind::AsClosure(Box::new(local(ptr, P))))),
        let_(Q, x(ptr, ExprKind::FnRef(INC))),
        let_(E, closure(made, &[(arr, YS)])),
    ];
    let params = [("ys", arr), ("k", Types::U32), ("p", ptr)];
    let locals = [("c", clo), ("d", clo), ("q", ptr), ("e", made)];
    let body = Block { stmts, value: Some(Box::new(lit(0))) };
    m.fns.push(def("f", &params, &locals, Types::U32, Some(body)));
    m.fns.push(def("mk", &[("c", clo)], &[], arr, None));
    m.fns.push(def("unused", &[], &[], Types::U32, Some(Block { stmts: Vec::new(), value: Some(Box::new(lit(0))) })));
    m.fill_all_facts();
    (m, Tys { arr, ptr, clo, made })
}

/// `closure g [caps]` of type `ty`, each capture a local of its type.
fn closure(ty: CTy, caps: &[(CTy, u32)]) -> Expr {
    x(ty, ExprKind::Closure { fn_: G, caps: caps.iter().map(|&(t, l)| local(t, l)).collect() })
}

/// The children of `e` with their roles, and whether each is read as a place.
fn children(e: &Expr, tys: &Types) -> Vec<(Role, bool)> {
    let mut out = Vec::new();
    expr_children(e, &mut |c| match c {
        Child::Expr(_, Eval::Always, role) => out.push((role, read_as_place(Of::Expr(e), &c, tys))),
        _ => panic!("a child of an expression evaluated always"),
    });
    out
}

#[test]
fn the_captures_are_read_children_and_an_aggregate_one_is_read_as_a_place() {
    let (m, t) = hand();
    let c = closure(t.clo, &[(t.arr, YS), (Types::U32, K), (t.ptr, P)]);
    assert_eq!(children(&c, &m.tys), [(Role::Read, true), (Role::Read, false), (Role::Read, false)]);
    let d = x(t.clo, ExprKind::AsClosure(Box::new(local(t.ptr, P))));
    assert_eq!(children(&d, &m.tys), [(Role::Read, false)]);
    let g = x(t.ptr, ExprKind::FnRef(G));
    assert_eq!(children(&g, &m.tys), []);
    for e in [&c, &d, &g] {
        assert_eq!(shape(e), Shape::Other);
        assert!(!chain(e));
        assert_eq!(own(e, &m.tys), Own::Pure);
        assert_eq!(crate::paths::link(e), None);
    }
}

#[test]
fn a_closure_is_two_words_copy_dropped_by_nothing_no_aggregate_and_a_view() {
    let (mut m, t) = hand();
    crate::target::place_module(&mut m, &Default::default());
    let (f, of_ptr) = (m.facts(t.clo), m.facts(t.ptr));
    let (size, align) = crate::size_align(&m, t.ptr);
    assert_eq!(crate::size_align(&m, t.clo), (2 * size, align));
    assert!(f.views && f.copy && f.drop == crate::layout::DropKind::None);
    assert!(!of_ptr.views);
    assert!(!m.tys.is_aggregate(t.clo) && !Mode::Borrow.by_address(&m.tys, t.clo));
    assert_eq!(m.tys.kind(t.made).parts().collect::<Vec<_>>(), [Types::U32, t.arr]);
}

/// What a local of a closure views (`Table::views`, of `paths::tails`): the
/// places it captures by address; of a function pointer as a closure, the
/// pointer.
#[test]
fn a_closure_views_what_it_captures_by_address() {
    let (m, _) = hand();
    let t = with_views(&m.fns[2], &m.tys, &|ty| m.facts(ty).views);
    let path = |l| Some(Path { root: LocalId(l), steps: Vec::new() });
    assert_eq!(t.views(LocalId(C)), Some(&[path(YS)][..]));
    assert_eq!(t.views(LocalId(D)), Some(&[path(P)][..]));
    assert_eq!(t.views(LocalId(E)), Some(&[path(YS)][..]));
    assert_eq!(t.views(LocalId(Q)), None);
}

/// `paths::built_reads` of a value made in place (§12.7): a closure given
/// as an argument or called reads, while the value is made, the places it
/// captures by address (H2, H3), and a `Build` all its body reads (H1); a
/// scalar captured is a copy.
#[test]
fn a_value_made_in_place_reads_what_a_closure_captures_by_address() {
    let (m, t) = hand();
    let table = with_views(&m.fns[2], &m.tys, &|ty| m.facts(ty).views);
    let reads = |e: &Expr| {
        let mut got = Vec::new();
        crate::paths::built_reads(&table, e, &m.tys, &|ty| m.facts(ty).views, &mut |p| got.push(p));
        got
    };
    let ys = [Some(Path { root: LocalId(YS), steps: Vec::new() })];
    let mk = |caps: &[(CTy, u32)]| {
        x(t.arr, ExprKind::Call { callee: Callee::Fn(MK), args: vec![borrow(closure(t.clo, caps))] })
    };
    assert_eq!(reads(&mk(&[(t.arr, YS), (Types::U32, K)])), ys.clone());
    assert_eq!(reads(&mk(&[(Types::U32, K)])), []);
    let called =
        |callee: Expr| x(t.arr, ExprKind::Call { callee: Callee::Value(Box::new(callee)), args: vec![borrow(lit(1))] });
    assert_eq!(reads(&called(closure(t.made, &[(t.arr, YS)]))), ys.clone());
    assert_eq!(reads(&called(local(t.made, E))), ys.clone());
    let elem = x(
        Types::U32,
        ExprKind::Index { base: Box::new(mk(&[(t.arr, YS)])), index: Box::new(lit(0)), bounds: Bounds::Checked },
    );
    let body = Block { stmts: Vec::new(), value: Some(Box::new(elem)) };
    let build = x(t.arr, ExprKind::Build { var: LocalId(K), n: 4, body, call: false });
    assert!(reads(&build).contains(&ys[0]), "{:?}", reads(&build));
}

#[test]
fn the_functions_a_value_names_are_reached() {
    let (m, _) = hand();
    let r = crate::reach(&m, &[FnId(2)]);
    assert_eq!(r.fns.into_iter().collect::<Vec<_>>(), [G, INC, FnId(2)]);
    assert!(!crate::reach(&m, &[FnId(2), MK]).fns.contains(&UNUSED));
}

#[test]
fn the_function_values_are_dumped() {
    let (m, _) = hand();
    let d = crate::dump(&m);
    for want in [
        "fn g(i: U32, xs: [U32; 4], k: U32) -> U32 env 2 {",
        "let c: fn!(U32) -> U32 = closure g [ys, k]",
        "let d: fn!(U32) -> U32 = as_closure(p)",
        "let q: fn(U32) -> U32 = fn inc",
        "let e: fn!(U32) -> [U32; 4] = closure g [ys]",
        "fn inc(i: U32) -> U32 {",
    ] {
        assert!(d.contains(want), "{want}\n{d}");
    }
}
