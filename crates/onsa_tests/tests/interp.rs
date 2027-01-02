//! End-to-end interpreter tests over Onsa source (T3-7 to T3-9): aliasing
//! through `inout`, `const` evaluation through function calls, and flows run
//! through their generated API.

use onsa_diag::SourceMap;
use onsa_interp::{Interp, Value};
use onsa_tests::normalized::Compared;

#[path = "interp/arg_tail_grid.rs"]
mod arg_tail_grid;
#[path = "interp/constant_model.rs"]
mod constant_model;
#[path = "interp/fn_values.rs"]
mod fn_values;
#[path = "interp/r709.rs"]
mod r709;

/// A one-module package `t` (no manifest, spec §15.1), as the CLI loads one.
fn load(src: &str) -> (onsa_driver::Loaded, onsa_driver::Analyzed) {
    let mut loaded = onsa_driver::Loaded::from_input(onsa_driver::PackageInput::single_file("t.onsa", src)).unwrap();
    let analyzed = onsa_driver::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
    (loaded, analyzed)
}

/// Check, lower and run every `test` of a one-module package; returns the
/// outcomes as `(name, failure message)`.
fn run(src: &str) -> (Vec<(String, Option<String>)>, SourceMap) {
    let (loaded, analyzed) = load(src);
    let sources = loaded.sources;
    assert!(analyzed.diagnostics.is_empty(), "{}", onsa_diag::to_text(&sources, &analyzed.diagnostics));
    let module = onsa_driver::lower_evaluated(&analyzed, onsa_driver::Purpose::Test)
        .unwrap_or_else(|e| panic!("{}", e.render(&sources)));
    let report = match onsa_driver::run_tests(&sources, &module, &onsa_driver::TestOptions::default()) {
        Ok(onsa_driver::TestRun::Ran(r)) => r,
        Ok(onsa_driver::TestRun::Unsupported(d)) => panic!("{}", onsa_diag::to_text(&sources, &d)),
        Ok(onsa_driver::TestRun::EnvironmentError(_)) => unreachable!("C comparison disabled"),
        Ok(onsa_driver::TestRun::NoMatch) => panic!("no test selected without `--filter`"),
        Err(e) => panic!("{}", e.render(&sources)),
    };
    (report.tests.into_iter().map(|t| (t.name.clone(), t.message().map(str::to_string))).collect(), sources)
}

fn all_pass(src: &str) {
    let (tests, _) = run(src);
    assert!(!tests.is_empty());
    for (name, msg) in tests {
        assert!(msg.is_none(), "test {name:?} failed: {}", msg.unwrap());
    }
}

#[test]
fn inout_aliases_fields_and_elements() {
    all_pass(
        r#"
pub struct P {
  xs: [I32; 3],
  n: I32,
}

fn bump(inout x: I32) {
  x = x + 1
}

fn bump_all(inout p: P) {
  bump(inout p.n)
  bump(inout p.xs[1])
}

test "writes through inout land in the caller" {
  var p = P { xs: [0, 0, 0], n: 10 }
  bump_all(inout p)
  bump(inout p.xs[2])
  let i: U32 = 1
  let j: U32 = 2
  assert p.n == 11
  assert p.xs[i] == 1
  assert p.xs[j] == 1
}

test "value semantics copy arrays" {
  let a: [I32; 2] = [1, 2]
  var b = a
  bump(inout b[0])
  let z: U32 = 0
  assert a[z] == 1
  assert b[z] == 2
}
"#,
    );
}

#[test]
fn spans_write_through_and_builtins_work() {
    all_pass(
        r#"
fn zero_first(inout xs: Span[F32]) {
  xs[0] = 0.0
}

test "span writes reach the array" {
  var a: [F32; 3] = [1.0, 2.0, 3.0]
  zero_first(inout a)
  let z: U32 = 0
  assert a[z] == 0.0
  a.fill!(5.0)
  let one: U32 = 1
  assert a[one] == 5.0
  let b: [F32; 3] = [1.0, 1.0, 1.0]
  a.add_from!(b)
  assert a[one] == 6.0
  assert a.len() == 3
  assert a.slice(1, 3).len() == 2
  match a.get(7) {
    Some(_) => { assert false },
    None => { assert true },
  }
}
"#,
    );
}

/// S-1116 (§5.3): the tails of an `if` at a view, of other kinds and lengths, each converted on its
/// own (an array, a partial view, a `Buf`, the whole of a longer array; a planar literal, an array
/// of arrays and of `Buf`s, a `const`, a call and a repetition bound to a temporary, a binding of
/// the arm), and a planar argument that is no place written at the argument itself.
#[test]
fn view_tails_of_other_kinds_run() {
    all_pass(
        r#"
pub fn take(s: Span[F32]) -> F32 { s[0] + F32.from(s.len()) }
pub fn two(xs: [Span[F32]; 2]) -> F32 { xs[0][0] + xs[1][0] + F32.from(xs[0].len() + xs[1].len()) }
const PS: [[F32; 4]; 2] = [[1.0; 4], [2.0; 4]]
fn mk2(v: F32) -> [[F32; 4]; 2] { [[v; 4], [v + 1.0; 4]] }
pub fn span_mixed(k: U32, x: [F32; 4], y: [F32; 8], b: Buf[F32]) -> F32 {
  take(if k == 0 { x } else if k == 1 { y.slice(2, 4) } else if k == 2 { b } else { y })
}
pub fn planar_mixed(k: U32, x: [F32; 4], y: [F32; 8], ps: [[F32; 4]; 2], bs: [Buf[F32]; 2]) -> F32 {
  two(if k == 0 { [x, y.slice(1, 3)] } else if k == 1 { ps } else if k == 2 { bs } else if k == 3 { PS } else if k == 4 { mk2(5.0) } else if k == 5 { [x; 2] } else {
    let t = mk2(7.0)
    t
  })
}
pub fn planar_temp(v: F32) -> F32 { two(mk2(v)) + two(PS) + two([[v; 2]; 2]) }
test "each tail is passed as the view" {
  let x = [1.0; 4]
  var y = [0.0; 8]
  for i in 0..<8 { y[i] = F32.from(i) }
  let b = Buf.zeroed(3)
  assert span_mixed(0, x, y, b) == 5.0
  assert span_mixed(1, x, y, b) == 4.0
  assert span_mixed(2, x, y, b) == 3.0
  assert span_mixed(3, x, y, b) == 8.0
  let ps = [[3.0; 4], [4.0; 4]]
  let bs = [Buf.zeroed(1), Buf.zeroed(2)]
  assert planar_mixed(0, x, y, ps, bs) == 8.0
  assert planar_mixed(1, x, y, ps, bs) == 15.0
  assert planar_mixed(2, x, y, ps, bs) == 3.0
  assert planar_mixed(3, x, y, ps, bs) == 11.0
  assert planar_mixed(4, x, y, ps, bs) == 19.0
  assert planar_mixed(5, x, y, ps, bs) == 10.0
  assert planar_mixed(6, x, y, ps, bs) == 23.0
  assert planar_temp(5.0) == 44.0
}
"#,
    );
}

#[test]
fn const_initializers_run_through_the_interpreter() {
    all_pass(
        r#"
const N: U32 = 4
const TABLE: [F32; 4] = make_table()
const HALF: F32 = half_of(3.0)

fn make_table() -> [F32; 4] {
  var t: [F32; 4] = [0.0; 4]
  for i in 0..<N {
    t[i] = F32.from(i) * 2.0
  }
  t
}

fn half_of(x: F32) -> F32 {
  x / 2.0
}

test "consts computed by functions" {
  let three: U32 = 3
  assert TABLE[three] == 6.0
  assert HALF == 1.5
}
"#,
    );
}

#[test]
fn panics_report_their_position() {
    let (tests, sources) = run(r#"
test "boom" {
  let xs: [I32; 1] = [0]
  let i: U32 = 3
  assert xs[i] == 0
}
"#);
    assert_eq!(tests.len(), 1);
    let msg = tests[0].1.as_deref().unwrap();
    assert!(msg.contains("out of range"), "{msg}");
    let _ = sources;
}

#[test]
fn flows_render_through_the_generated_api() {
    all_pass(
        r#"
use std.math.{exp, cos}
use std.math.{sum}
use std.dsp.test.{impulse, energy}

const UNISON: U32 = 4

pub flow saw(f0: F32 at param) -> F32 at sample {
  let phase = wrap01(prev~(^phase) + (f0 / sample_rate()))
  (2.0 * phase) - 1.0
}

pub rt fn wrap01(x: F32) -> F32 {
  x - (F32.from(I32.trunc_sat(x)))
}

pub rt fn spread(i: U32, n: U32) -> F32 {
  (F32.from(i) / F32.from(n - 1)) - 0.5
}

pub flow unison(f0: F32 at param, detune: F32 at param) -> F32 at sample {
  let saws = par i in 0..<UNISON {
    saw~(f0 * (1.0 + (detune * spread(i, UNISON))))
  }
  sum(saws) * 0.25
}

pub flow resonator(x: F32 at sample, fc: F32 at param, bw: F32 at param) -> F32 at sample {
  let r  = exp(-(F32.PI * bw) / sample_rate())
  let w  = (2.0 * F32.PI * fc) / sample_rate()
  let b1 = 2.0 * r * cos(w)
  let b2 = r * r
  let y1 = prev~(^y)
  let y2 = prev~(y1)
  let y  = ((1.0 - r) * x) + (b1 * y1) - (b2 * y2)
  y
}

test "unison produces a signal in range" {
  let o = unison.render(unison.Params { f0: 110.0, detune: 0.01 }, 4800, 48000.0)
  let e = energy(o.out, 0, 4800)
  assert e > 0.0
  assert e < 4800.0
}

test "resonator rings then decays" {
  let o = resonator.render(resonator.Params { fc: 500.0, bw: 100.0 }, impulse(48000), 48000.0)
  assert energy(o.out, 0, 1000) > 0.0
  assert energy(o.out, 47000, 48000) < 1.0e-12
}

test "process runs block by block with reset" {
  var st = resonator.init(48000.0)
  var input: [F32; 8] = [0.0; 8]
  input[0] = 1.0
  var out: [F32; 8] = [0.0; 8]
  let p = resonator.Params { fc: 500.0, bw: 100.0 }
  resonator.process(inout st, p, input, inout out)
  let z: U32 = 0
  let one: U32 = 1
  assert out[z] > 0.0
  assert out[one] > 0.0
  resonator.reset(inout st)
  var silence: [F32; 8] = [0.0; 8]
  resonator.process(inout st, p, silence, inout out)
  assert out[z] == 0.0
}
"#,
    );
}

/// §11.4: read the two samples from the input history, independent of ring positions.
#[test]
fn vdelay_read_three_turns() {
    onsa_diag::stack::run(|| {
        for max in [1u32, 2, 3, 15, 16, 17] {
            let (loaded, a) = load(&format!(
                "pub flow f(x: F32 at sample, d: F32 at sample) -> F32 at sample {{ vdelay~(x, d, {max}, -1.0) }}"
            ));
            let m = onsa_driver::lower_evaluated(&a, onsa_driver::Purpose::Test)
                .unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
            let it = Interp::new(&m);
            let init = it.fn_by_name("t.f.init").unwrap();
            let tick = it.fn_by_name("t.f.__tick").unwrap();
            let limit = max as f32;
            for d in [f32::NAN, 0.5, limit + 1.0, 1.25, limit - 0.5, 1.0, 2.0, limit] {
                let state = onsa_interp::new_slot(it.call(init, vec![Value::F32(48000.0)]).unwrap());
                let dc = d.max(1.0).min(limit);
                let k = dc as u32;
                let f = dc - k as f32;
                for t in 1..=3 * (max + 1) {
                    let sample = |lag| if t > lag { (t - lag) as f32 } else { -1.0 };
                    let expected = (1.0 - f) * sample(k) + f * sample(k + 1);
                    let y = it.call_inout(tick, &state, vec![Value::F32(sample(0)), Value::F32(d)]).unwrap();
                    assert_eq!(y.as_f32().unwrap().to_bits(), expected.to_bits(), "MAX={max} d={d} tick {t}");
                }
            }
        }
    });
}

/// §11.4: three turns with distinct inputs. A one-tick delay is `prev~`
/// (E0807) and has only the saved value, no write position.
#[test]
fn delay_write_position_and_output() {
    onsa_diag::stack::run(|| {
        for n in 1u32..=17 {
            let fixed = if n == 1 { "prev~(x)".into() } else { format!("delay~(x, {n})") };
            check_delay(&fixed, n, n);
            if n > 1 {
                let max = n - 1;
                check_delay(&format!("vdelay~(x, {max}.0, {max})"), n, max);
            }
        }
    });
}

fn check_delay(expr: &str, n: u32, lag: u32) {
    use onsa_driver::Purpose;
    let (loaded, a) = load(&format!("pub flow f(x: F32 at sample) -> F32 at sample {{\n  let y = {expr}\n  y\n}}"));
    assert!(a.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &a.diagnostics));
    for purpose in [Purpose::Test, Purpose::TestUnnormalized] {
        let m = onsa_driver::lower_evaluated(&a, purpose).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
        let it = Interp::new(&m);
        let init = it.fn_by_name("t.f.init").unwrap();
        let tick = it.fn_by_name("t.f.__tick").unwrap();
        let state = onsa_interp::new_slot(it.call(init, vec![Value::F32(48000.0)]).unwrap());
        let onsa_core::TypeDefKind::Struct { fields } = &m.ty(m.flows[0].states[0].0).kind else { panic!() };
        let w = fields.iter().position(|(name, _)| name == "y.w");
        assert_eq!(w.is_some(), n > 1, "{expr}");
        if n > 1 {
            let body = onsa_core::dump_item(&m, "t.f.__tick");
            assert_eq!(body.contains("+% 1:U32) %"), n.is_power_of_two(), "{body}");
        }
        for t in 1..=3 * n {
            let y = it.call_inout(tick, &state, vec![Value::F32(t as f32)]).unwrap();
            assert_eq!(y.as_f32(), Some(t.saturating_sub(lag) as f32), "{expr} tick {t}");
            if let Some(i) = w {
                let Value::Struct(values) = &*state.borrow() else { panic!() };
                assert_eq!(values[i].to_i128(), Some((t % n).into()), "{expr} tick {t}");
            }
        }
    }
}

#[test]
fn interp_api_calls_functions_directly() {
    let (_, analyzed) = load("pub fn twice(x: I32) -> I32 { x * 2 }\n");
    let module = onsa_driver::lower_core(&analyzed).unwrap();
    // The interpreter runs on the stack of a command (R-05).
    onsa_diag::stack::run(|| {
        let interp = Interp::new(&module);
        let f = interp.fn_by_name("t.twice").expect("fn");
        let v = interp.call(f, vec![Value::I32(21)]).unwrap();
        assert_eq!(v.to_i128(), Some(42));
    });
}

/// §15.5: exp(-90) is positive and subnormal in F32. Only the interpreter
/// promises to flush the result of a transcendental call (S-1347).
#[test]
fn ftz_flushes_transcendental_result() {
    use onsa_interp::{FpMode, Tiny};

    onsa_diag::stack::run(|| {
        let (_, analyzed) =
            load("use std.math.exp\nfn f(x: F32) -> F32 { exp(x) }\ntest \"bind exp\" { let _ = f(-90.0) }\n");
        let module = onsa_driver::lower_evaluated(&analyzed, onsa_driver::Purpose::Test).unwrap();
        let interp = Interp::with_fp(&module, FpMode::Ftz(Tiny::Before));
        let f = interp.fn_by_name("t.f").unwrap();
        let result = interp.call(f, vec![Value::F32(-90.0)]).unwrap();
        assert_eq!(result.as_f32().unwrap().to_bits(), 0);
    });
}

/// W8-07 U6: the local of the result made field by field
/// (`ResultBy::Fields`) is, at the entry, a state of fields not written: a
/// read of a field not written is an internal error at the node that reads
/// it; of one written, its value; the `init` of a flow is made so.
#[test]
fn the_result_made_by_field_is_unset_at_the_entry() {
    use onsa_core::*;
    let (_, analyzed) = load("pub flow acc(x: F32 at sample) -> F32 at sample {\n  let y = x + prev~(^y)\n  y\n}\n");
    let mut module = onsa_driver::lower_core(&analyzed).unwrap();
    let init = module.fns[module.flows[0].fns.init.0 as usize].clone();
    assert_eq!(init.ret_local.map(|r| r.by), Some(ResultBy::Fields));
    let state = module.flows[0].fns.state;
    let TypeDefKind::Struct { fields } = &module.ty(state).kind else { panic!("a state of fields") };
    let st = module.tys.ids().find(|&t| *module.tys.kind(t) == TyKind::Struct(state)).expect("the type of the state");
    let (f0, at) = (fields[0].1, onsa_diag::Span::new(onsa_diag::FileId(0), 7, 9));
    let s0 = || Place::Field(Box::new(Place::Local(LocalId(0))), 0);
    let read =
        Expr::new(f0, at, ExprKind::Field { base: Box::new(Expr::new(st, at, ExprKind::Local(LocalId(0)))), index: 0 });
    let zero = module.fns.iter().find_map(|f| {
        f.body.as_ref()?.stmts.iter().find_map(|x| match &x.kind {
            StmtKind::Assign(Place::Field(_, 0), v) if v.ty == f0 && matches!(v.kind, ExprKind::Lit(_)) => {
                Some(v.clone())
            }
            _ => None,
        })
    });
    let zero = zero.expect("a literal of the first field");
    let (write, let_y) = (
        Stmt { span: at, kind: StmtKind::Assign(s0(), zero) },
        Stmt { span: at, kind: StmtKind::Let(LocalId(1), read) },
    );
    for stmts in [vec![let_y.clone()], vec![write, let_y]] {
        let written = stmts.len() == 2;
        let mut g = init.clone();
        (g.name, g.params, g.ret, g.sret, g.locals, g.hoisted) =
            ("g".into(), vec![], st, true, vec![Local::value("s", st), Local::value("y", f0)], vec![]);
        g.ret_local = Some(ResultLocal { local: LocalId(0), by: ResultBy::Fields });
        g.body =
            Some(Block { stmts, value: Some(Box::new(Expr::new(st, at, ExprKind::Move(Place::Local(LocalId(0)))))) });
        module.fns.push(g);
        let id = FnId(module.fns.len() as u32 - 1);
        onsa_diag::stack::run(|| {
            let run = || Interp::new(&module).call(id, Vec::new());
            match std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)) {
                Ok(v) => assert!(written && v.is_ok(), "{v:?}"),
                Err(p) => {
                    let b = p
                        .downcast::<onsa_diag::internal::InternalBug>()
                        .unwrap_or_else(|p| std::panic::resume_unwind(p));
                    assert_eq!(
                        (written, b.span, b.message.as_str()),
                        (false, Some(at), "a read of a place not yet written")
                    );
                }
            }
        });
    }
}

/// W8-07 U5: an `Unset` of the type of the state of a flow is unset by
/// field (`FlowMeta::states`): a read of a field not written, of the place
/// or of the value moved out of it, is an internal error at the node that
/// reads it; of one written, its value.
#[test]
fn an_unset_state_is_unset_by_field() {
    use onsa_core::*;
    let (_, analyzed) = load("pub flow acc(x: F32 at sample) -> F32 at sample {\n  let y = x + prev~(^y)\n  y\n}\n");
    let mut module = onsa_driver::lower_core(&analyzed).unwrap();
    let state = module.flows[0].fns.state;
    let TypeDefKind::Struct { fields } = &module.ty(state).kind else { panic!("a state of fields") };
    let st = module.tys.ids().find(|&t| *module.tys.kind(t) == TyKind::Struct(state)).expect("the type of the state");
    let (f0, at) = (fields[0].1, onsa_diag::Span::new(onsa_diag::FileId(0), 7, 9));
    let unset = onsa_interp::value::unset(&module, &onsa_interp::value::state_types(&module), st);
    let parts = unset.struct_fields().expect("unset by field");
    assert!(parts.len() == fields.len() && parts.iter().all(|v| !matches!(v, Value::Struct(_))), "{unset:?}");
    // `s.0`, or of `moved`, `(move s).0` (a field of a value, not of a place).
    let read = |moved: bool| {
        let s = match moved {
            true => ExprKind::Move(Place::Local(LocalId(0))),
            false => ExprKind::Local(LocalId(0)),
        };
        Expr::new(f0, at, ExprKind::Field { base: Box::new(Expr::new(st, at, s)), index: 0 })
    };
    let let_s = Stmt { span: at, kind: StmtKind::Let(LocalId(0), Expr::new(st, at, ExprKind::Unset)) };
    let zero = module.fns.iter().find_map(|f| {
        f.body.as_ref()?.stmts.iter().find_map(|x| match &x.kind {
            StmtKind::Assign(Place::Field(_, 0), v) if v.ty == f0 && matches!(v.kind, ExprKind::Lit(_)) => {
                Some(v.clone())
            }
            _ => None,
        })
    });
    let write = Stmt {
        span: at,
        kind: StmtKind::Assign(
            Place::Field(Box::new(Place::Local(LocalId(0))), 0),
            zero.expect("a literal of the first field"),
        ),
    };
    for (stmts, moved) in [(vec![let_s.clone()], false), (vec![let_s.clone()], true), (vec![let_s, write], true)] {
        let written = stmts.len() == 2;
        let mut g = module.fns[module.flows[0].fns.tick.0 as usize].clone();
        (g.name, g.params, g.ret, g.locals, g.hoisted, g.ret_local) =
            ("g".into(), vec![], f0, vec![Local::value("s", st)], vec![], None);
        g.body = Some(Block { stmts, value: Some(Box::new(read(moved))) });
        module.fns.push(g);
        let id = FnId(module.fns.len() as u32 - 1);
        onsa_diag::stack::run(|| {
            let run = || Interp::new(&module).call(id, Vec::new());
            match std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)) {
                Ok(v) => assert!(written, "{v:?}"),
                Err(p) => {
                    let b = p
                        .downcast::<onsa_diag::internal::InternalBug>()
                        .unwrap_or_else(|p| std::panic::resume_unwind(p));
                    assert_eq!(
                        (written, b.span, b.message.as_str()),
                        (false, Some(at), "a read of a place not yet written")
                    );
                }
            }
        });
    }
}

/// W8-07 U6f: the state of a flow not yet written, its delay lines long,
/// is opened by field and by replica of a `par` (V-27), each ring of no
/// element written held by its length alone (`ArrayData::Unset`): a value
/// of a few parts, not of a part by element.
#[test]
fn an_unset_state_holds_its_rings_by_their_length() {
    use onsa_core::{TyKind, TypeId};
    use onsa_interp::ArrayData;
    let src = "use std.math.sum\npub flow d(x: F32 at sample) -> F32 at sample {\n  sum(par i in 0 ..< 2 { delay~(x + F32.from(i), 500000) }) + delay~(x, 1000000)\n}\n";
    let (_, analyzed) = load(src);
    let module = onsa_driver::lower_core(&analyzed).unwrap();
    let state = module.flows[0].fns.state;
    let st = module.tys.ids().find(|&t| *module.tys.kind(t) == TyKind::Struct(state)).expect("the type of the state");
    let states = onsa_interp::value::state_types(&module);
    assert!(module.flows[0].states.iter().all(|(TypeId(id), _)| states[*id as usize]), "{states:?}");
    let unset = onsa_interp::value::unset(&module, &states, st);
    // The parts of `unset` and the lengths of its rings.
    let (mut parts, mut rings, mut todo) = (0, Vec::new(), vec![&unset]);
    while let Some(v) = todo.pop() {
        parts += 1;
        match v {
            Value::Struct(vs) | Value::Array(ArrayData::Any(vs)) => todo.extend(vs),
            Value::Array(ArrayData::Unset(n)) if *n >= 500_000 => rings.push(*n),
            _ => {}
        }
    }
    rings.sort();
    assert!(parts < 100 && rings.len() == 3 && rings[0] >= 500_000 && rings[2] >= 1_000_000, "{parts} {rings:?}");
}

/// The default of a number and of `Bool` is a literal of Core (§6.3, the
/// one place of it, W8-07 5c), and the `default()` of std gives the same
/// value, bit for bit: `T.default()` of a type parameter lowers to the
/// literal, `F32.default()` to the call of std, and the tests compare them.
#[test]
fn the_literal_defaults_of_core_are_the_defaults_of_std() {
    use onsa_core::{ExprKind, Lit};
    let floats = onsa_sema::prim::FLOATS.map(|k| (k.name(), ".to_bits()"));
    let types: Vec<_> =
        onsa_sema::prim::INTS.iter().map(|k| (k.name(), "")).chain(floats).chain([("Bool", "")]).collect();
    let mut src = String::from("fn d[T: Default]() -> T {\n  T.default()\n}\n");
    for (t, bits) in &types {
        src.push_str(&format!("test \"{t}\" {{\n  assert d::[{t}](){bits} == {t}.default(){bits}\n}}\n"));
    }
    let (tests, _) = run(&src);
    assert_eq!(tests.len(), types.len());
    for (name, msg) in tests {
        assert!(msg.is_none(), "test {name:?} failed: {}", msg.unwrap());
    }
    let (_, analyzed) = load(&src);
    let module = onsa_driver::lower_core(&analyzed).unwrap();
    let literal = |f: &onsa_core::FnDef| {
        let value = f.body.as_ref().and_then(|b| b.value.as_deref()).map(|v| &v.kind);
        match value {
            Some(ExprKind::Lit(Lit::Int(0) | Lit::Bool(false))) => true,
            Some(ExprKind::Lit(Lit::F32(v))) => v.to_bits() == 0,
            Some(ExprKind::Lit(Lit::F64(v))) => v.to_bits() == 0,
            _ => false,
        }
    };
    let std_calls = module.fns.iter().filter(|f| f.name.starts_with("std.") && f.name.ends_with(".default")).count();
    assert_eq!(std_calls, types.len());
    let instances: Vec<_> = module.fns.iter().filter(|f| f.name.starts_with("t.d")).collect();
    assert_eq!(instances.len(), types.len(), "{:?}", instances.iter().map(|f| &f.name).collect::<Vec<_>>());
    assert!(instances.iter().all(|f| literal(f)), "{:?}", instances.iter().map(|f| &f.body).collect::<Vec<_>>());
}

// ---- the normalization keeps what the tests record (W8-03, part 1 2.8, C1) ----------------------

/// The records of the tests of `src` (of the file `path`) normalized and
/// not are the same ([`onsa_tests::normalized::compare`]); the tests compared.
fn compare_normalized(path: &str, src: &str) -> usize {
    let name = path.rsplit('/').next().expect("a file name");
    let input = onsa_driver::PackageInput::single_file(name, src);
    match onsa_diag::stack::run(|| onsa_tests::normalized::compare(path, input)) {
        Ok(Compared::Ran(n)) => n,
        Ok(found) => panic!("{path}: {found:?}"),
        Err(e) => panic!("{e}"),
    }
}

/// [`onsa_tests::normalized::cases`].
fn cases() -> Vec<onsa_tests::case::Case> {
    onsa_tests::normalized::cases(&onsa_tests::case::repo_root()).unwrap_or_else(|e| panic!("{e}"))
}

/// Compare the cases `pick` selects of `cases`; the cases and the tests
/// compared, and the cases whose check reports a diagnostic.
fn compare_cases(
    cases: &[onsa_tests::case::Case],
    pick: impl Fn(&onsa_tests::case::Case) -> bool,
) -> (usize, usize, usize) {
    let (mut compared, mut tests, mut checked, mut failures) = (0, 0, 0, Vec::new());
    for c in cases.iter().filter(|c| pick(c)) {
        let input = c.setup.as_ref().expect("read").input.clone();
        match onsa_diag::stack::run(|| onsa_tests::normalized::compare(&c.path, input)) {
            Ok(Compared::Ran(n)) => (compared, tests) = (compared + 1, tests + n),
            Ok(Compared::Checked) => checked += 1,
            Err(e) => failures.push(e),
        }
    }
    assert!(failures.is_empty(), "{} cases differ:\n{}", failures.len(), failures.join("\n"));
    assert!(compared > 0 && tests > 0, "no case compared");
    (compared, tests, checked)
}

/// The Core normalized and the Core lowered without the stage run their
/// tests to the same records (W8-03, part 1 2.8): each test passes or fails
/// in both, with the same message at the same position. Every run: the
/// cases of the order of evaluation and a few others ([`onsa_tests::normalized::sampled`]).
#[test]
fn the_normalization_keeps_the_records_of_the_tests() {
    let cases = cases();
    // Each name of the list is a case still (a renamed one is never dropped silently).
    for n in onsa_tests::normalized::SAMPLED {
        assert_eq!(cases.iter().filter(|c| c.name == *n).count(), 1, "`{n}` of `SAMPLED`: one case of that name");
    }
    let (compared, tests, _) = compare_cases(&cases, onsa_tests::normalized::sampled);
    eprintln!("compared {compared} cases, {tests} tests");
}

/// [`the_normalization_keeps_the_records_of_the_tests`] over every case of
/// `mode = "test"` (C1, the net (a)).
#[test]
#[ignore = "heavy: every case of `mode = \"test\"` lowered and run twice; the gate item `heavy` runs it"]
fn heavy_the_normalization_keeps_the_records_of_every_case() {
    let (compared, tests, checked) = compare_cases(&cases(), |_| true);
    eprintln!("compared {compared} cases, {tests} tests; {checked} cases report a diagnostic at the check");
}

/// The elements of a literal at a destination keep their order (§3.5, the
/// H1 of the review of U7a2a): each of the 343 tuples of three of seven
/// elements (an index of an aggregate or of a scalar out of range, a
/// division by zero, a call, a call that panics, a literal), a test of one
/// source, normalized and not to the same records.
#[test]
fn the_normalization_keeps_the_order_of_the_elements_of_a_tuple() {
    // The text of each element and whether it is an aggregate.
    const KINDS: [(&str, bool); 7] = [
        ("ps[i]", true),
        ("ps[k]", true),
        ("xs[j]", false),
        ("(1 / z)", false),
        ("mkp(xs[l], 0)", true),
        ("pa(7)", false),
        ("5", false),
    ];
    let mut src = String::from(
        "pub struct P {\n  a: U32,\n  b: U32,\n}\n\nfn mkp(a: U32, b: U32) -> P {\n  P { a: a, b: b }\n}\n\nfn pa(v: U32) -> U32 {\n  if v == 7 { panic(\"pa\") }\n  v\n}\n",
    );
    let read = |n: usize, k: usize| if KINDS[k].1 { format!("t.{n}.a") } else { format!("t.{n}") };
    for n in 0..KINDS.len().pow(3) {
        let ks = [n / 49, n / 7 % 7, n % 7];
        let elems = ks.map(|k| KINDS[k].0).join(", ");
        let sum = (0..3).map(|e| read(e, ks[e])).collect::<Vec<_>>().join(" + ");
        src += &format!(
            "\ntest \"tuple {n}\" {{\n  let ps = [P {{ a: 1, b: 2 }}, P {{ a: 3, b: 4 }}]\n  let xs: [U32; 2] = [1, 2]\n  let (i, j, k, l, z): (U32, U32, U32, U32, U32) = (7, 8, 9, 6, 0)\n  let t = ({elems})\n  assert {sum} + ps[0].a + xs[0] + i + j + k + l + z == 0\n}}\n"
        );
    }
    assert_eq!(compare_normalized("tuples.onsa", &src), 343, "the tests");
}

/// The generated order of aggregates (W8-10, §6.3, §6.4): the first pair of
/// parts that is not equal decides, of a struct in the order of its fields
/// declared, of an enum by its variants then their fields; a NaN there makes
/// the four operators false, after a pair that decides it is not read.
#[test]
fn the_order_of_aggregates_is_lexicographic_and_a_nan_that_decides_is_unordered() {
    all_pass(
        "pub struct P: PartialOrd {\n  b: I32,\n  a: [F32; 2],\n}\n\
         pub enum E: Ord {\n  X(U8, (I32, Char)),\n  Y,\n  Z(I32, I32),\n}\n\
         test \"order\" {\n  let z: F32 = 0.0\n  let nan = z / z\n  \
         assert !([nan, 0.0] < [1.0, 0.0]) && !([nan, 0.0] <= [1.0, 0.0])\n  \
         assert !([nan, 0.0] > [1.0, 0.0]) && !([nan, 0.0] >= [1.0, 0.0])\n  \
         assert [1.0, nan] < [2.0, 0.0]\n  assert !([nan] <= [nan]) && !([nan] >= [nan])\n  \
         assert (1, 2, 3) < (1, 3, 0) && (2, 0) > (1, 9) && (1, 2) <= (1, 2) && (1, 2) >= (1, 2)\n  \
         assert !((1, 2) < (1, 2)) && !((1, 2) > (1, 2))\n  \
         assert P { a: [9.0, 9.0], b: 1 } < P { a: [0.0, 0.0], b: 2 }\n  \
         assert P { a: [1.0, 2.0], b: 1 } > P { a: [1.0, 1.0], b: 1 }\n  \
         assert E.X(9, (9, 'z')) < E.Y && E.Y > E.X(0, (0, 'a'))\n  \
         assert E.X(1, (2, 'a')) < E.X(1, (2, 'b')) && E.X(2, (0, 'a')) >= E.X(1, (9, 'z'))\n  \
         assert E.Y < E.Z(0, 0) && E.Z(1, 9) < E.Z(2, 0) && E.Z(2, 1) > E.Z(2, 0) && !(E.Z(3, 0) <= E.Z(2, 9))\n}\n",
    );
}

// ---- the count of the `Buf`s of every test (W8-04 U6-5, decision 7) ----------------------------

const COUNTED: &str = "pub fn mk(n: U32) -> U32 uses {Alloc} {
  let b = Buf::[F32].zeroed(n)
  b.len()
}
const N: U32 = mk(3)
test \"a const made of a Buf is read\" {
  assert N == 3
}
test \"panics holding a Buf\" {
  let b = Buf::[F32].zeroed(4)
  assert b.len() == 5
}
test \"the next makes and drops one\" {
  assert mk(2) == 2
}
";

/// `onsa test` counts the `Buf`s of a test that passes alone, from where it
/// begins: the initializer of a `const` that makes and drops one is not
/// counted, nor a test that panicked holding one, nor so the test after it.
#[test]
fn a_test_that_panics_or_a_const_is_not_counted() {
    let (tests, _) = run(COUNTED);
    let failed: Vec<_> = tests.iter().filter(|t| t.1.is_some()).map(|t| t.0.as_str()).collect();
    assert_eq!((tests.len(), failed), (3, vec!["panics holding a Buf"]));
}

/// A test that passes and leaves a `Buf` not dropped (its `Drop` taken out
/// of the evaluated Core by hand, as `onsa test` runs it) stops `onsa test`
/// with an internal error naming it.
#[test]
fn a_test_that_leaks_a_buf_is_an_internal_error() {
    let (loaded, analyzed) = load(COUNTED);
    let mut module = onsa_driver::lower_evaluated(&analyzed, onsa_driver::Purpose::Test)
        .unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
    let mk = module.fns.iter_mut().find(|f| f.name == "t.mk").expect("t.mk");
    let body = mk.body.as_mut().expect("a body");
    let before = body.stmts.len();
    body.stmts.retain(|s| !matches!(s.kind, onsa_core::StmtKind::Drop { .. }));
    assert_eq!(body.stmts.len() + 1, before, "the one `Drop` of `t.mk`");
    match onsa_driver::run_tests(&loaded.sources, &module, &onsa_driver::TestOptions::default()) {
        Err(e) => {
            let text = e.render(&loaded.sources);
            let named = text.contains("the next makes and drops one") && text.contains("left 1 `Buf`s not dropped");
            assert!(named, "{text}");
        }
        Ok(_) => panic!("a `Buf` leaked, and no internal error"),
    }
}

// ---- the temporaries the lowering drops (W8-04 U4-2) -------------------------------------------

/// Every test of the case of the temporaries (`values/temps_dropped_run.onsa`)
/// passes and leaves no `Buf` it made not dropped (`Interp::bufs`): each
/// value made that a consumer borrows or that is read where it is made is
/// dropped once, on the way it is consumed and on each way an exit leaves.
#[test]
fn temporaries_leave_no_buf() {
    assert_eq!(no_buf_left("values/temps_dropped_run.onsa", &[]), 0);
}

/// Every test of the case of the exits of the anonymous functions
/// (`semantics/closure_exits_run.onsa`, W8-09 U3a) passes and leaves no
/// `Buf` it made not dropped: a `move _` parameter of one is dropped at the
/// end of its body, at a `return` and at a `?` of it (S-192, §5.4).
#[test]
fn the_exits_of_anonymous_functions_leave_no_buf() {
    assert_eq!(no_buf_left("semantics/closure_exits_run.onsa", &[]), 0);
}

/// Every test of the case of the values that wait (`values/waiting_values_run.onsa`,
/// W8-04 U4-3) passes and leaves no `Buf` it made not dropped: an operand a
/// consumer owns that waits for a later one is dropped once, by the consumer
/// or where the later one exits.
#[test]
fn waiting_values_leave_no_buf() {
    assert_eq!(no_buf_left("values/waiting_values_run.onsa", &[]), 0);
}

/// Every test of the case of the overwrites (`values/overwrite_values_run.onsa`,
/// W8-04 U5-1) passes and leaves no `Buf` it made not dropped: the value a
/// place held is dropped once at the write. An exit in the target
/// leaves before the new value is made.
#[test]
fn overwrites_leave_no_buf() {
    assert_eq!(no_buf_left("values/overwrite_values_run.onsa", &[]), 0);
    // The cases of the tests of U5-1, but the tests that panic (`//~ PANIC`:
    // the program stops).
    let panics = [
        "an index out of range panics before the value",
        "the panic of the value is reported when the index is in range",
        "an index out of range is reported when the value is right",
        "an index out of range panics before the value of a field",
        "an index out of range of a field of an element is reported when the value is right",
        "the panic of a whole struct value is reported",
        "an index out of range panics before the literal",
    ];
    assert_eq!(no_buf_left("values/overwrite_run.onsa", &panics), panics.len());
    let panics = [
        "an index out of range panics before the value of an element is made",
        "two exits: an index out of range panics before the value",
    ];
    assert_eq!(no_buf_left("values/overwrite_exit_loops_run.onsa", &panics), panics.len());
    let panics = [
        "the first index out of range is reported before the value",
        "the outer index out of range is reported before the inner one",
        "the inner index out of range is reported when the outer is in range",
    ];
    assert_eq!(no_buf_left("values/overwrite_two_indices_run.onsa", &panics), panics.len());
}

/// Every test of the case of the rests of the owned `for`s
/// (`values/owned_for_rest_run.onsa`, W8-04 U5-2) passes and leaves no
/// `Buf` it made not dropped: the elements an exit leaves and the
/// container of a `Buf` are dropped once, and a head written while it is
/// open is taken first (R-548); so do the case of the changes beside an
/// owned iteration (an Affine head the body assigns) and the cases of
/// U5-2/t, but the test named (a panic).
#[test]
fn the_rests_of_owned_fors_leave_no_buf() {
    assert_eq!(no_buf_left("values/owned_for_rest_run.onsa", &[]), 0);
    assert_eq!(no_buf_left("values/borrow_for_change_ok.onsa", &[]), 0);
    for case in [
        "values/owned_for_nested_run.onsa",
        "semantics/owned_heading_written_run.onsa",
        "semantics/owned_heading_written_r548.onsa",
    ] {
        assert_eq!(no_buf_left(case, &[]), 0);
    }
    // A panic stops the program.
    let skip = ["a panic in the body stops the test and the elements that are left are not dropped"];
    assert_eq!(no_buf_left("values/owned_for_exits_run.onsa", &skip), skip.len());
}

/// Every test of the cases of the net of W8-04 U6 (the arms of an owned
/// `match`, the exits and the parts, the paths of an owned `for`, the
/// loops) passes and leaves no `Buf` it made not dropped.
#[test]
fn the_owned_matches_parts_and_loops_leave_no_buf() {
    for case in [
        "values/owned_match_arms_run.onsa",
        "values/owned_exits_parts_run.onsa",
        "values/owned_for_paths_run.onsa",
        "values/owned_loops_run.onsa",
    ] {
        assert_eq!(no_buf_left(case, &[]), 0);
    }
}

/// A path of fields taken out of a value made (W8-04 U6-2b, §12.2): the
/// rest of the value is dropped there, once, and the path taken; the cases
/// of U6-2b/t (but the tests that panic, `//~ PANIC`, each named) and the
/// forms of the leak U6-2 found (`take(mk_wrap().h)`).
#[test]
fn the_rests_of_paths_taken_out_leave_no_buf() {
    assert_eq!(bufs_left("paths taken out", PATHS_TAKEN_OUT, &[]), 0);
    assert_eq!(no_buf_left("values/temp_takeout_positions_run.onsa", &[]), 0);
    assert_eq!(no_buf_left("values/temp_takeout_headings_run.onsa", &[]), 0);
    let panics = [
        "a panic in the function that takes the field",
        "a panic in a later argument after the path is taken",
        "a panic in an earlier argument before the value is made",
        "a panic in the arm of a later argument",
        "a panic in a call that makes the value",
        "a panic in the second of two paths",
        "a panic in the third iteration after two paths were taken",
    ];
    assert_eq!(no_buf_left("values/temp_takeout_order_exits_run.onsa", &panics), panics.len());
}

/// The forms of the leak U6-2 found (its input `u62_in/temp_takeout_rest.onsa`),
/// a path two fields deep, of a tuple, and of an instance of a generic.
const PATHS_TAKEN_OUT: &str = "\
struct Holder { buf: Buf[F32], m: U32 }
struct Wrap { h: Holder, b: Buf[F32] }
struct G[T: ?Dup] { t: T, b: Buf[F32] }
fn mk_wrap() -> Wrap uses {Alloc} { Wrap { h: Holder { buf: Buf.zeroed(3), m: 7 }, b: Buf.zeroed(2) } }
fn mk_g[T: ?Dup](move t: T) -> G[T] uses {Alloc} { G { t: move t, b: Buf.zeroed(1) } }
fn take(move h: Holder) -> U32 uses {Alloc} { h.m }
fn len(move b: Buf[F32]) -> U32 uses {Alloc} { b.len() }
fn one() -> U32 uses {Alloc} { take(mk_wrap().h) }
fn two(c: Bool) -> U32 uses {Alloc} {
  if c { return take(mk_wrap().h) }
  let r = take(mk_wrap().h)
  r
}
fn deep() -> U32 uses {Alloc} { len(mk_wrap().h.buf) }
fn tuple() -> U32 uses {Alloc} { len((mk_wrap().b, mk_wrap()).1.h.buf) }
fn generic[T: ?Dup](move t: T) -> T uses {Alloc} { mk_g(move t).t }
test \"one\" { assert one() == 7 }
test \"two\" {
  assert two(true) == 7
  assert two(false) == 7
}
test \"deep\" { assert deep() == 3 }
test \"tuple\" { assert tuple() == 3 }
test \"generic\" {
  assert generic(5) == 5
  assert len(generic(Buf.zeroed(6))) == 6
}
";

/// The tests of the cases of the exits of W8-04 U4-1 leave no `Buf` they
/// made not dropped: the locals an exit leaves (`?`, `break`, `continue`,
/// `return`) and the values that wait are dropped there. Not the tests that
/// panic (`//~ PANIC`: the program stops), each named.
#[test]
fn the_exits_leave_no_buf() {
    let pending = [
        "an index out of range before a later argument that exits panics",
        "an index out of range before a later argument that does not exit panics",
        "an argument that does not exit before an index out of range panics",
        "a literal with an index out of range before a later element that exits panics",
        "a literal with an element that does not exit before an index out of range panics",
        "an assignment whose index is out of range panics before its value",
    ];
    assert_eq!(no_buf_left("values/exit_pending_temps_run.onsa", &pending), pending.len());
    for case in [
        "values/exit_loops_guards_run.onsa",
        "values/drop_partly_moved_root.onsa",
        "values/moved_path_both_ways_run.onsa",
    ] {
        assert_eq!(no_buf_left(case, &[]), 0);
    }
}

/// What the patterns and the `move _` parameters bind to no name (W8-04
/// U5-3, §5.4, S-1036) is dropped once, at the end of a `let`, of an arm, of
/// an iteration, of the body, and at an exit: the cases of U5-3/t, but the
/// tests that panic, each named, and the forms of the design of U5.
#[test]
fn the_parts_bound_to_no_name_leave_no_buf() {
    let panics = [
        "a panic after a let of a tuple that leaves a part stops the test",
        "a panic after a let of `_` stops the test",
        "a panic after a let of a struct that leaves fields stops the test",
        "a panic in a function with an argument `move _` stops the test",
        "an unwrap of a `None` after a let that leaves a part stops the test",
    ];
    assert_eq!(no_buf_left("values/wild_let_run.onsa", &panics), panics.len());
    let panics = [
        "a panic in an arm of `Some(_)` stops the test",
        "a panic in the `_` arm that took the whole value stops the test",
        "a panic in a guard stops the test",
        "a panic in an arm of a select stops the test",
        "a panic in an arm of a match of a value that is made stops the test",
        "an unwrap of a `None` in an arm that leaves a part stops the test",
    ];
    assert_eq!(no_buf_left("values/wild_match_run.onsa", &panics), panics.len());
    let panics = [
        "a panic in the body of an owned for that leaves a part stops the test",
        "a panic in the body of `for _` stops the test",
        "a panic in the body of an owned for of a value that is made stops the test",
        "a panic in an inner loop stops the test",
        "an unwrap of a `None` in the body of an owned for stops the test",
    ];
    assert_eq!(no_buf_left("values/wild_for_run.onsa", &panics), panics.len());
    assert_eq!(bufs_left("the forms of the design", PARTS_OF_THE_DESIGN, &[]), 0);
}

/// The forms of the design of W8-04 U5 of what is bound to no name (its
/// inputs `probe/ds.onsa`, `orp.onsa`, `adv_in/a4.onsa`, `advB_in/b1.onsa`,
/// `b2.onsa`, `b3.onsa`, `b5.onsa`), each test one.
const PARTS_OF_THE_DESIGN: &str = "\
fn mk(n: U32) -> Buf[F32] uses {Alloc} { Buf.zeroed(n) }
fn take(move b: Buf[F32]) -> U32 uses {Alloc} { b.len() }
fn k(n: U32) -> Option[U32] { if n > 5 { None } else { Some(n) } }
struct P { a: Buf[F32], b: Buf[F32], c: U32 }
enum E { A(Buf[F32]), B(Buf[F32], U32), C }
fn some_wild(n: U32) -> U32 uses {Alloc} {
  let o = Some(mk(n))
  match move o { Some(_) => 1, None => 0 }
}
fn wild_arm(n: U32) -> U32 uses {Alloc} {
  let o = Some(mk(n))
  match move o { None => 0, _ => 1 }
}
fn guard_wild(n: U32) -> U32 uses {Alloc} {
  let o = Some(mk(n))
  var r: U32 = 0
  match move o { Some(b) if b.len() > 9 => { r = take(move b) }, _ => { r = 1 } }
  r
}
fn tuple_let(n: U32) -> U32 uses {Alloc} {
  let (a, _) = (mk(1), mk(n))
  take(move a)
}
fn let_kw(n: U32) -> U32 uses {Alloc} {
  let p = (n, mk(n))
  let (j, _) = move p
  j
}
fn wild_let(n: U32) -> U32 uses {Alloc} {
  let _ = mk(n)
  n
}
fn ignored(move _: Buf[F32], n: U32) -> U32 uses {Alloc} { n }
fn ignored_exit(move _: Buf[F32], n: U32) -> Option[U32] uses {Alloc} { Some(k(n)?) }
fn arm_exit(n: U32) -> Option[U32] uses {Alloc} {
  let o = Some((mk(n), mk(2)))
  var r: U32 = 0
  match move o { Some((a, _)) => { r = k(take(move a))? }, None => { r = 9 } }
  Some(r)
}
fn struct_rest(n: U32) -> U32 uses {Alloc} {
  let p = P { a: mk(1), b: mk(n), c: 3 }
  let P { a: a, _ } = move p
  take(move a)
}
fn orp(n: U32, a: Bool) -> U32 uses {Alloc} {
  let e = if a { E.A(mk(n)) } else { E.B(mk(n), 3) }
  var r: U32 = 0
  match move e { E.A(_) | E.B(_, 4) => { r = 1 }, E.B(_, 3) => { r = 3 }, _ => { r = 2 } }
  r
}
fn for_kw(n: U32) -> U32 uses {Alloc} {
  var xs = [(n, mk(n)), (n + 1, mk(n + 1))]
  var s: U32 = 0
  for (j, _) in move xs { s = s + j }
  s
}
fn arm_body(n: U32) -> U32 uses {Alloc} {
  var o = Some(mk(n))
  var r: U32 = 0
  match move o {
    Some(_) => { o = None
      r = 1 },
    None => { o = Some(mk(n + 4)) },
  }
  match o { Some(b) => b.len() + r, None => r }
}
fn arm_returns(n: U32, c: Bool) -> U32 uses {Alloc} {
  var o: Option[Buf[F32]] = None
  if c { o = Some(mk(n)) }
  match move o {
    Some(b) => { return take(move b) },
    None => {},
  }
  o = Some(mk(n + 1))
  match o { Some(b) => b.len() + 10, None => 0 }
}
test \"some wild\" { assert some_wild(3) == 1 }
test \"wild arm\" { assert wild_arm(3) == 1 }
test \"guard wild\" { assert guard_wild(3) == 1 }
test \"tuple let\" { assert tuple_let(3) == 1 }
test \"let kw\" { assert let_kw(4) == 4 }
test \"wild let\" { assert wild_let(3) == 3 }
test \"param\" { assert ignored(mk(3), 3) == 3 }
test \"param exit\" { assert ignored_exit(mk(7), 7) == None }
test \"arm exit some\" { assert arm_exit(3) == Some(3) }
test \"arm exit none\" { assert arm_exit(7) == None }
test \"struct rest\" { assert struct_rest(3) == 1 }
test \"choice\" { assert orp(3, true) == 1 }
test \"choice past\" { assert orp(3, false) == 3 }
test \"for kw\" { assert for_kw(1) == 3 }
test \"arm body\" { assert arm_body(1) == 1 }
test \"arm returns\" { assert arm_returns(1, true) == 1 }
test \"arm returns not\" { assert arm_returns(1, false) == 12 }
";

/// Runs each test of the case `case` (under `tests/spec/`) but those of
/// `skip`, which passes and leaves no `Buf` it made not dropped
/// (`Interp::bufs`); returns the number of those of `skip` found.
fn no_buf_left(case: &str, skip: &[&str]) -> usize {
    let path = onsa_tests::case::repo_root().join("tests/spec").join(case);
    let src = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    bufs_left(case, &src, skip)
}

/// [`no_buf_left`] of the source `src`, named `case`.
fn bufs_left(case: &str, src: &str, skip: &[&str]) -> usize {
    let (loaded, analyzed) = load(src);
    assert!(analyzed.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &analyzed.diagnostics));
    let module = onsa_driver::lower_core(&analyzed).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
    let tests: Vec<_> = module.fns.iter().enumerate().filter_map(|(i, f)| Some((i, f.test.as_ref()?))).collect();
    let run: Vec<_> = tests.iter().filter(|(_, t)| !skip.contains(&t.name.as_str())).collect();
    assert!(run.len() >= 4, "{case}: {} tests run", run.len());
    onsa_diag::stack::run(|| {
        for (i, t) in &run {
            let interp = Interp::new(&module);
            let ran = interp.call(onsa_core::FnId(*i as u32), Vec::new());
            assert!(ran.is_ok(), "{case}: {}: {:?}", t.name, ran.err());
            assert_eq!(interp.bufs(), 0, "{case}: {}: the `Buf`s made and not dropped", t.name);
        }
    });
    tests.len() - run.len()
}

#[test]
fn a_field_can_be_written_through_a_root_restored_by_the_value() {
    let src = r#"struct S {
  b: Buf[U32],
  n: U32,
}
fn take(move x: S) -> U32 uses {Alloc} { x.n }
test "field" {
  var p = S { b: Buf.zeroed(2), n: 7 }
  let a = take(move p)
  p.n = {
    p = S { b: Buf.zeroed(1), n: 0 }
    13
  }
  assert p.n == 13
  assert a == 7
}
"#;
    assert_eq!(compare_normalized("field.onsa", src), 1);
}

#[test]
fn inner_let_clock_values_follow_bindings_choices_and_replica_indices() {
    all_pass(
        r#"const ZERO: I32 = 0
flow add(x: I32 at sample, p: I32 at param) -> I32 at sample { x + p }
flow f(x: I32 at sample) -> I32 at sample {
  let ys = par i in 1 ..< 4 {
    let (a, b) = (i, i + 1)
    let c = a + b
    x * I32.narrow(c).unwrap()
  }
  let scale = {
    let a = 2
    let b = a * 3
    b + 1
  }
  let y = {
    let off = false
    if off { add~(x, 1 / ZERO) } else { x * scale }
  }
  ys[0] + ys[1] * 10 + ys[2] * 100 + y
}
test "each index" {
  let xs: [I32; 2] = [1, 2]
  let a = f.render(xs, 8.0)
  assert a.out[0] == 760 && a.out[1] == 1520
}"#,
    );
}

fn expect_later_statement(src: &str) {
    let (_, a) = load(src);
    assert!(
        matches!(&a.diagnostics[..], [d] if d.code == onsa_diag::Code::E0200 && d.span.text_in(src).starts_with("let _")),
        "{src}: {:?}",
        a.diagnostics
    );
}

#[test]
fn inner_let_after_a_constant_operand_waits() {
    expect_later_statement(
        "flow f(x: I32 at sample) -> I32 at sample {
  x * (2 + ({
    let _ = 10 / x
    5
  }))
}",
    );
}

#[test]
fn inner_let_in_a_hoisted_operand() {
    all_pass(
        r#"flow f(x: I32 at sample, p: I32 at param, k: I32 at init) -> I32 at sample {
  let y = x * (p + ({ let a = k * 2
    a }))
  y + (if ({ let c = p * 2
    c > 0 }) { 1 - ({ let t = p * 2
      t * t }) } else { 0 })
}
test "operand" {
  let xs: [I32; 2] = [2, 3]
  var s = f.init(f.Config { k: 4 }, 8.0)
  var ys: [I32; 2] = [0, 0]
  f.process(inout s, f.Params { p: 2 }, xs.slice(0, 1), inout ys.slice(0, 1))
  f.process(inout s, f.Params { p: -2 }, xs.slice(1, 2), inout ys.slice(1, 2))
  assert ys[0] == 5 && ys[1] == 18
}"#,
    );
}

#[test]
fn inner_let_forward_extractions_at_sample_init_and_param() {
    all_pass(
        r#"flow f(x: I32 at sample, n: I32 at init, p: I32 at param) -> I32 at sample {
  { let a = prev~(^u + ^v + ^w)
    let u = x
    let v = n
    let w = p
    a }
}
flow g(x: I32 at sample) -> I32 at sample {
  prev~({ let a = prev~(^b)
          let b = x
          a })
}
test "forward names" {
  let xs: [I32; 3] = [2, 3, 5]
  let r = f.render(f.Config { n: 10 }, f.Params { p: 100 }, xs, 8.0)
  assert r.out[0] == 0 && r.out[1] == 112 && r.out[2] == 113
  let t = g.render(xs, 8.0)
  assert t.out[0] == 0 && t.out[1] == 0 && t.out[2] == 2
}"#,
    );
}

#[test]
fn inner_let_delay_reads_each_replica_at_slow_and_event_ticks_and_both_tuple_names() {
    all_pass(
        r#"flow count() -> U32 at sample {
  let n: U32 = prev~(^n) + 1
  n
}
flow f(x: U32 at sample, m: U32 at event) -> U32 at sample {
  let slow = par i in 1 ..< 3 {
    let t = count~().down~(2) * i
    prev~(t)
  }
  let ev = par i in 1 ..< 3 {
    let t = m * i
    prev~(t) + t
  }
  let pair = par i in 2 ..< 4 {
    let (a, b) = (x + i, x * i)
    prev~(a * 100 + b)
  }
  ((slow[0] + slow[1]) at sample) * 1000000 + ((ev[0] + ev[1]) at sample) * 10000 + pair[0] + pair[1]
}
test "saved names" {
  let es: [f.Event; 3] = [f.Event.m(0, 5), f.Event.m(2, 7), f.Event.m(2, 2)]
  let r = f.render(es, [1, 2, 7, 4, 11], 8.0)
  assert r.out[0] == 150000 && r.out[1] == 150705
  assert r.out[2] == 3270910 && r.out[3] == 3271935 && r.out[4] == 6271320
}"#,
    );
}

#[test]
fn inner_let_read_by_an_event_argument_and_at_sample() {
    all_pass(
        r#"struct Msg { vel: I32 }
impl Default for Msg { rt fn default() -> Msg { Msg { vel: 1 } } }
flow cnt(m: I32 at event) -> I32 at sample {
  let n: I32 = prev~(^n) + (m at sample)
  n
}
flow f(p: I32 at param, m: Msg at event) -> I32 at sample {
  { let c = p * 2
    cnt~(m.vel + c) + c }
}
test "held" {
  let es: [f.Event; 1] = [f.Event.m(0, Msg { vel: 5 })]
  var ys: [I32; 2] = [0, 0]
  var s = f.init(8.0)
  f.process(inout s, f.Params { p: 3 }, es.slice(0, 1), inout ys.slice(0, 2))
  assert ys[0] == 17 && ys[1] == 28
}"#,
    );
}

#[test]
fn inner_let_after_the_argument_in_a_sample_branch_waits() {
    for arg in ["let _ = dv(p)\n 3", "let _ = dv(p)\n p", "let a = dv(p + 1)\n let _ = dv(p)\n a"] {
        let src = "rt fn dv(n: I32) -> I32 { 100 / n }
flow pp(x: I32 at sample, c: I32 at param) -> I32 at sample { x + c }
flow f(x: I32 at sample, p: I32 at param) -> I32 at sample {
  if x > 0 { pp~(x, { ARG }) } else { x }
}"
        .replace("ARG", arg);
        expect_later_statement(&src);
    }
}

#[test]
fn inner_let_after_the_arguments_own_condition_waits() {
    expect_later_statement(
        "flow pp(x: I32 at sample, c: I32 at param) -> I32 at sample { x + c }
flow f(x: I32 at sample, p: I32 at param, q: I32 at param) -> I32 at sample {
  if x > 0 {
    pp~(x, if q == 0 { let _ = 100 / p
      p } else { 3 })
  } else { x }
}",
    );
}

#[test]
fn inner_let_chain_in_a_param_argument_runs_before_the_sample_choice() {
    let (tests, _) = run(r#"flow pp(x: F32 at sample, c: F32 at param) -> F32 at sample { prev~(x) * 0.5 + c }
rt fn dv(p: I32) -> F32 { F32.from(100 / p) }
pub flow f(x: F32 at sample, p: I32 at param) -> F32 at sample {
  if x > 0.0 { pp~(x, { let a = dv(p)
    let b = a + 1.0
    b }) } else { x }
}
test "chain" {
  let xs: [F32; 3] = [4.0, -1.0, 2.0]
  let r = f.render(f.Params { p: 5 }, xs, 8.0)
  assert r.out[0] == 21.0 && r.out[1] == -1.0 && r.out[2] == 23.0
}
test "untaken" {
  let xs: [F32; 1] = [-1.0]
  let _ = f.render(f.Params { p: 0 }, xs, 8.0)
}"#);
    assert!(
        matches!(&tests[..], [(a, None), (b, Some(m))]
        if a == "chain" && b == "untaken" && m.contains("division by zero")),
        "{tests:?}"
    );
}

#[test]
fn lifting_the_whole_call_matches_the_direct_computation() {
    for (thing, body) in [
        ("ok~(prev~(x))", "if x > 0.0 { x > 1.0 && T } else { false }"),
        ("acc~(x).when~(prev~(x) > 0.0)", "if x > 0.0 { x > 1.0 && T > 0.0 } else { false }"),
        ("voice~(m)", "if x > 0.0 { x > 1.0 && T > 0.0 } else { false }"),
        ("ok~(x)", "prev~({ acc~(if x > 0.0 && T { 1.0 } else { 0.0 }) > 0.0 })"),
        ("ok~(x)", "prev~({ if x > 0.0 && T { acc~(x) > 0.0 } else { false } })"),
    ] {
        let src = format!(
            r#"flow ok(x: F32 at sample) -> Bool at sample {{ x > prev~(x) }}
flow acc(x: F32 at sample) -> F32 at sample {{ x + prev~(x) }}
flow voice(m: F32 at event) -> F32 at sample {{ m }}
pub flow f(x: F32 at sample, m: F32 at event) -> Bool at sample {{
  {}
}}
pub flow direct(x: F32 at sample, m: F32 at event) -> Bool at sample {{
  let v = {thing}
  {}
}}
test "whole" {{
  let xs: [F32; 4] = [-1.0, 2.0, -3.0, 4.0]
  let es: [f.Event; 2] = [f.Event.m(0, 2.0), f.Event.m(2, -1.0)]
  let ds: [direct.Event; 2] = [direct.Event.m(0, 2.0), direct.Event.m(2, -1.0)]
  let a = f.render(es, xs, 8.0)
  let b = direct.render(ds, xs, 8.0)
  assert a.out[0] == b.out[0]
  assert a.out[1] == b.out[1]
  assert a.out[2] == b.out[2]
  assert a.out[3] == b.out[3]
}}
"#,
            body.replace('T', thing),
            body.replace('T', "v")
        );
        let (_, a) = load(&src);
        let [d] = &a.diagnostics[..] else { panic!("{:?}", a.diagnostics) };
        assert_eq!(d.code, onsa_diag::Code::E0806);
        let [fix] = &d.fixes[..] else { panic!("{d:?}") };
        let after = onsa_diag::apply_text(&src, &fix.edits().iter().collect::<Vec<_>>()).unwrap();
        assert!(after.contains(&format!("= {thing}\n  {}", body.split_whitespace().next().unwrap())), "{after}");
        all_pass(&after);
    }
}
