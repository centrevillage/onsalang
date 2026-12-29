//! §12.4. A child returns a state pointing into its caller's bank of two replicas.
use onsa_core::lower::flow::StateField;
use onsa_core::verify::{Form, verify_form};
use onsa_core::*;
use onsa_diag::{FileId, Span};
use onsa_interp::{Interp, Value, slot, zero};
use onsa_sema::flow::FieldInit;

const S: Span = Span { file: FileId(0), start: 1, end: 2 };
const U: CTy = Types::U32;
fn module(bad: Option<Rule>) -> Module {
    let st = |kind| Stmt { span: S, kind };
    let mut m = Module::default();
    let (b, s) = (TypeId(0), TypeId(1));
    let array = m.tys.intern(TyKind::Array(U, 2));
    let bulk = m.tys.intern(TyKind::Struct(b));
    let ptr = m.tys.intern(TyKind::Ref(b));
    let state = m.tys.intern(TyKind::Struct(s));
    let bank = m.tys.intern(TyKind::Array(bulk, 2));
    for (name, ty) in [("Bulk", array), ("State", ptr)] {
        let kind = TypeDefKind::Struct { fields: vec![("x".into(), ty)] };
        m.types.push(TypeDef { name: name.into(), kind });
    }
    m.facts.declare(s, false);
    m.fill_all_facts();
    #[rustfmt::skip]
    let fns = FlowFns {
        flow: onsa_sema::FlowId::decl(DefId(0)), state: s, config: None, params: None, out: s, init: FnId(0),
        reset: FnId(1), ctl: FnId(1), tick: FnId(1), stages: vec![], events: vec![], constructors: vec![], ranges: vec![],
        process: None, process_body: None, c_output: None, process_inplace: None, render: None, params_default: None, reset_kept: None,
    };
    let set = StateField { fixed: None, bulk: false, below: None, inferred: None, init: FieldInit::Set };
    #[rustfmt::skip]
    let flow = FlowMeta {
        fp_relaxed: false,
        name: "child".into(), fns, inputs: vec![], init: vec![], process_views: None, out_per_frame: None,
        params: vec![], latency: None, sig_inputs: vec![], outputs: vec![], name_span: S,
        probes: vec![], states: vec![(s, vec![set]), (b, vec![set])], free: vec![], fallen: vec![], never: vec![],
    };
    m.flows.push(flow);
    let (p, r, i) = (LocalId(0), LocalId(1), LocalId(2));
    let local = |ty, l| Expr::new(ty, S, ExprKind::Local(l));
    let n = |v| Expr::new(U, S, ExprKind::Lit(Lit::Int(v)));
    let field = |ty, base| Expr::new(ty, S, ExprKind::Field { base: Box::new(base), index: 0 });
    let index = |ty, base, x| {
        Expr::new(ty, S, ExprKind::Index { base: Box::new(base), index: Box::new(x), bounds: Bounds::Known })
    };
    let handle = field(ptr, local(state, r));
    let data = field(array, handle.clone());
    let addr = Expr::new(ptr, S, ExprKind::RefOf(Place::Local(if bad == Some(Rule::V01) { r } else { p })));
    let mut init = vec![st(StmtKind::Assign(handle.as_place().unwrap(), addr))];
    let first = if bad == Some(Rule::V13) { index(U, data.clone(), n(0)) } else { n(7) };
    if bad != Some(Rule::V17) {
        let values = Expr::new(array, S, ExprKind::Array(vec![first, n(9)]));
        init.push(st(StmtKind::Assign(data.as_place().unwrap(), values)));
    }
    let take = || Expr::new(state, S, ExprKind::Move(Place::Local(r)));
    #[rustfmt::skip]
    let make = |name: &str, ty, stmts, value: Expr| FnDef {
        name: name.into(), params: vec![Param { local: p, ty, mode: Mode::Inout }],
        ret: value.ty, sret: value.ty == state, span: S, decl: None, env: 0, wrapper: false, rt: false,
        locals: vec![Local::value("p", ty), Local::value("s", state), Local::value("i", U)],
        body: Some(Block { stmts, value: Some(Box::new(value)) }),
        fp_relaxed: false, test: None, hoisted: vec![], ret_local: None,
        homes: Vec::new(),
        reuse: None,
        no_fill: Vec::new(),
    };
    let mut child = make("init", bulk, init, take());
    child.ret_local = Some(ResultLocal { local: r, by: ResultBy::Fields });
    let arg = Arg { mode: Mode::Inout, expr: index(bulk, local(bank, p), local(U, i)) };
    let call = Expr::new(state, S, ExprKind::Call { callee: Callee::Fn(FnId(0)), args: vec![arg] });
    let mut stmts = vec![st(StmtKind::Let(r, call))];
    let dst = index(U, data.clone(), local(U, i)).as_place().unwrap();
    if bad == Some(Rule::V11) {
        stmts.push(st(StmtKind::Expr(take())));
    }
    let value = if bad == Some(Rule::V11) { n(0) } else { index(U, data, n(1)) };
    stmts.push(st(StmtKind::Assign(dst, value)));
    let run = st(StmtKind::for_excluded(i, n(0), n(2), Block { stmts, value: None }));
    m.fns = vec![child, make("run", bank, vec![run], n(0))];
    m.writes = writes::module(&m);
    m
}

fn run(k: usize) -> Vec<[u32; 2]> {
    let m = module(None);
    verify_form(&m, Form::Normal).unwrap();
    assert_eq!(m.writes.of(FnId(0), 0), &[vec![]]);
    let b = slot(zero(&m, m.fns[k].params[0].ty, None));
    Interp::new(&m).call_inout(FnId(k as u32), &b, vec![]).unwrap();
    let pair = |v: &Value| {
        let Some([Value::Array(xs)]) = v.struct_fields() else { panic!("expected Bulk") };
        assert_eq!(xs.len(), 2);
        [0, 1].map(|i| match xs.get(i) {
            Value::U32(n) => n,
            _ => panic!("expected U32"),
        })
    };
    match &*b.borrow() {
        Value::Array(xs) => (0..xs.len()).map(|i| pair(&xs.get(i))).collect(),
        v => vec![pair(v)],
    }
}
#[test]
fn replicas() {
    assert_eq!(run(1), [[9, 9], [7, 9]]);
}
#[test]
fn child() {
    assert_eq!(run(0), [[7, 9]]);
}
#[test]
fn unset() {
    let mut m = module(None);
    m.fns[0].body.as_mut().unwrap().stmts.remove(0);
    let run = || Interp::new(&m).call(FnId(0), vec![zero(&m, m.fns[0].params[0].ty, None)]);
    let e = std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)).unwrap_err();
    assert!(e.downcast::<onsa_diag::internal::InternalBug>().unwrap().message.contains("not yet written"));
}

#[test]
fn wrong_target_or_missing_array() {
    for rule in [Rule::V01, Rule::V17] {
        assert_eq!(verify_form(&module(Some(rule)), Form::Normal).unwrap_err().rule, rule);
    }
}
#[test]
fn through_moved_state_or_overlapping() {
    for rule in [Rule::V11, Rule::V13] {
        assert_eq!(verify_form(&module(Some(rule)), Form::Normal).unwrap_err().rule, rule);
    }
}

mod split_tests;
