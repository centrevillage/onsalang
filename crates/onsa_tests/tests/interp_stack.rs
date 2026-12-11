//! The stack of the interpreter (R-05, R-112, spec §12.5, S-222): the call
//! depth limit over Onsa source, the safety net under it, and the thread every
//! run goes on. The limit counts the calls nested in one evaluation, whose
//! entry (the body of a `test`, a function called from outside, a `const`
//! initializer) is depth 0: `f(n)` called from outside makes `n` nested calls,
//! and from the body of a `test`, `n + 1`.
//!
//! The stack of the stages before, from check to the C backend, which have no
//! net of their own, is measured here too
//! (`heavy_measure_the_stack_of_check_lowering_and_c`).

use onsa_diag::stack::{STACK_SIZE, with_stack_left};
use onsa_interp::{Interp, MAX_CALL_DEPTH, STACK_RESERVE, Value};

/// A one-module package `t`, checked and lowered, on the stack of a command
/// (the front end recurses over the nesting of the source).
fn lower(src: &str) -> onsa_core::Module {
    onsa_diag::stack::run(|| lower_here(src))
}

/// `onsa test`'s report of every test of `module`, which holds nothing the
/// interpreter cannot run.
fn tests_of(module: &onsa_core::Module) -> onsa_driver::TestReport {
    match onsa_driver::run_tests(&onsa_diag::SourceMap::default(), module, &onsa_driver::TestOptions::default()) {
        Ok(onsa_driver::TestRun::Ran(r)) => r,
        other => panic!("the tests did not run: {other:?}"),
    }
}

fn lower_here(src: &str) -> onsa_core::Module {
    let mut loaded = onsa_driver::Loaded::from_input(onsa_driver::PackageInput::single_file("t.onsa", src)).unwrap();
    let analyzed = onsa_driver::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
    assert!(analyzed.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &analyzed.diagnostics));
    onsa_driver::lower_core(&analyzed).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)))
}

/// The recursive shapes of `tests/spec/semantics/recursion_deep.onsa`: each
/// `t.<name>(n)` recurses `n` levels deep.
const SHAPES: &str = "
use std.math

pub fn dive(n: U32) -> U32 {
  if n == 0 {
    0
  } else {
    1 + dive(n - 1)
  }
}

pub fn dive_tail(n: U32) -> U32 {
  if n == 0 {
    0
  } else {
    dive_tail(n - 1)
  }
}

pub fn dive_nested(n: U32) -> U32 {
  if n == 0 {
    0
  } else {
    dive_nested(dive_nested(0) + n - 1)
  }
}

pub fn dive_match(n: U32) -> U32 {
  let o: Option[U32] = if n == 0 {
    None
  } else {
    Some(n - 1)
  }
  match o {
    Some(k) => 1 + dive_match(k),
    None => 0,
  }
}

fn dive_for_go(n: U32) {
  if n > 0 {
    for i in 0..<1 {
      dive_for_go(n - 1 + i)
    }
  }
}

pub fn dive_for(n: U32) -> U32 {
  dive_for_go(n)
  0
}

fn dive_inout_go(inout x: U32, n: U32) {
  if n > 0 {
    x = 1
    dive_inout_go(inout x, n - 1)
  }
}

pub fn dive_inout(n: U32) -> U32 {
  var x: U32 = 0
  dive_inout_go(inout x, n)
  x
}

pub fn is_even(n: U32) -> U32 {
  if n == 0 {
    1
  } else {
    is_odd(n - 1)
  }
}

pub fn is_odd(n: U32) -> U32 {
  if n == 0 {
    0
  } else {
    is_even(n - 1)
  }
}

// The call under a `while`, a `match`, an `if` and a block, as an operand.
pub fn nested(n: U32) -> U32 {
  var r: U32 = 0
  var go = true
  while go {
    go = false
    let o: Option[U32] = Some(n)
    match o {
      Some(k) => {
        if k > 0 {
          let s = {
            let t = 2 * (1 + nested(k - 1))
            t / 2
          }
          r = s
        }
      },
      None => {},
    }
  }
  r
}

pub fn sqrt_chain(n: U32) -> U32 {
  if n == 0 {
    0
  } else {
    let _: F64 = math.sqrt(sqrt_chain(n - 1) as F64)
    1
  }
}
";

const NAMES: [&str; 9] =
    ["dive", "dive_tail", "dive_nested", "dive_match", "dive_for", "dive_inout", "is_even", "sqrt_chain", "nested"];

/// `t.<name>(depth)` called from outside on the stack of a command, with
/// `left` bytes of its stack left when given (`with_stack_left`): the result,
/// or the internal error.
fn run_left(
    module: &onsa_core::Module,
    name: &str,
    depth: u32,
    left: Option<usize>,
) -> Result<Result<Option<i128>, onsa_interp::Failure>, onsa_driver::InternalError> {
    onsa_driver::guard_on_stack(|| {
        let go = || {
            let interp = Interp::new(module);
            let f = interp.fn_by_name(&format!("t.{name}")).unwrap_or_else(|| panic!("no `{name}`"));
            interp.call(f, vec![Value::U32(depth)]).map(|v| v.to_i128())
        };
        match left {
            Some(left) => with_stack_left(left, go),
            None => go(),
        }
    })
}

/// [`run_left`] on the whole stack; an internal error fails the test.
fn run(module: &onsa_core::Module, name: &str, depth: u32) -> Result<Option<i128>, onsa_interp::Panic> {
    match run_left(module, name, depth, None) {
        Ok(Ok(v)) => Ok(v),
        Ok(Err(onsa_interp::Failure::Panic(p))) => Err(p),
        Ok(Err(f)) => panic!("`{name}({depth})`: {f:?}"),
        Err(e) => panic!("`{name}({depth})` is an internal error: {}", e.message),
    }
}

/// The largest `n` for which `t.<name>(n)`, called from outside, stays within
/// the limit: it makes `n` nested calls, and `dive_for` and `dive_inout` one
/// more (the call of their `_go`). In `dive_nested`, the inner
/// `dive_nested(0)` ends before the outer call starts, so it is not nested in
/// it and adds nothing.
fn deepest(name: &str) -> u32 {
    match name {
        "dive_for" | "dive_inout" => MAX_CALL_DEPTH - 1,
        _ => MAX_CALL_DEPTH,
    }
}

/// The rule of [`MAX_CALL_DEPTH`] over source: every shape, as deep as the
/// limit lets it go, fits in half of the stack the safety net leaves (R-05).
#[test]
fn every_shape_fits_at_the_limit_with_half_the_stack_to_spare() {
    let module = lower(SHAPES);
    let half = STACK_RESERVE + (STACK_SIZE - STACK_RESERVE) / 2;
    for name in NAMES {
        let r = run_left(&module, name, deepest(name), Some(half));
        assert!(matches!(r, Ok(Ok(_))), "{name}: {r:?}");
    }
}

/// Spec §12.5: a call beyond the limit is a panic of the program at the call,
/// for every shape, however deep the program asks (the depth in the panic is
/// the limit, not the request); never the safety net.
#[test]
fn beyond_the_limit_is_a_panic_of_the_program() {
    let module = lower(SHAPES);
    let message = format!("the call depth reached its limit of {MAX_CALL_DEPTH}");
    for name in NAMES {
        for depth in [deepest(name) + 1, deepest(name) + 2, 10_000_000] {
            let p = run(&module, name, depth).expect_err(name);
            assert_eq!(p.message, message, "{name}({depth})");
        }
    }
}

/// The boundary, from outside: `dive_tail(n)` makes `n` nested calls, a tail
/// call counted as any other.
#[test]
fn the_limit_is_exact() {
    let module = lower(SHAPES);
    assert_eq!(run(&module, "dive_tail", MAX_CALL_DEPTH).unwrap(), Some(0));
    assert!(run(&module, "dive_tail", MAX_CALL_DEPTH + 1).is_err());
}

/// The panic names the call that went beyond the limit (spec §9.2: a panic
/// names its position), in `onsa test`'s report.
#[test]
fn the_panic_is_at_the_call() {
    let src = "fn dive(n: U32) -> U32 {\n  if n == 0 {\n    0\n  } else {\n    1 + dive(n - 1)\n  }\n}\n\ntest \"deep\" {\n  assert dive(10000000) == 10000000\n}\n";
    let module = lower(src);
    let report = tests_of(&module);
    let t = &report.tests[0];
    assert_eq!(t.message(), Some(format!("the call depth reached its limit of {MAX_CALL_DEPTH}").as_str()));
    let span = t.failure.as_ref().expect("a failure").span;
    assert_eq!(&src[span.start as usize..span.end as usize], "dive(n - 1)");
}

/// A `const` initializer that recurses beyond the limit: a panic of the
/// evaluation (S-222), in `onsa test` (the test that reads it fails) and from
/// outside, as a build reads it (no internal error). E0419 is W9-03's.
#[test]
fn a_const_beyond_the_limit_is_a_panic_of_the_evaluation() {
    let src = "fn dive(n: U32) -> U32 {\n  if n == 0 {\n    0\n  } else {\n    1 + dive(n - 1)\n  }\n}\n\nconst DEEP: U32 = dive(10000000)\n\ntest \"reads it\" {\n  assert DEEP == 10000000\n}\n";
    let module = lower(src);
    let report = tests_of(&module);
    let message = format!("the call depth reached its limit of {MAX_CALL_DEPTH}");
    assert_eq!(report.tests[0].message(), Some(message.as_str()));
    let r = onsa_driver::guard_on_stack(|| {
        let interp = Interp::new(&module);
        interp.const_value(onsa_core::ConstId(0)).map(|_| ())
    })
    .unwrap();
    assert!(matches!(r, Err(onsa_interp::Failure::Panic(p)) if p.message == message));
}

/// R-05's input (`tests/review-phase1/core/deep_*.onsa`): `depth(200)` ended
/// the debug build of `onsa test` by SIGABRT, and no other test reported.
/// Through `onsa test`'s path, with the limit of 128 (S-222): `depth(n)` from
/// the body of a test makes `n + 1` nested calls, so 50, 100 and 127 pass,
/// and 128 and the depths of the inputs beyond it (200 to 5000) fail their
/// test only.
#[test]
fn r05_recursion_below_the_limit_passes_in_onsa_test() {
    let mut src = String::from("fn depth(n: U32) -> U32 {\n  if n == 0 { 0 } else { depth(n - 1) + 1 }\n}\n");
    let below = [50u32, 100, MAX_CALL_DEPTH - 1];
    let beyond = [MAX_CALL_DEPTH, 200, 300, 400, 500, 1000, 2000, 3000, 5000];
    for n in below.iter().chain(&beyond) {
        src.push_str(&format!("\ntest \"recursion {n} deep\" {{\n  assert depth({n}) == {n}\n}}\n"));
    }
    let module = lower(&src);
    let report = tests_of(&module);
    assert_eq!(report.tests.len(), below.len() + beyond.len());
    // The report is ordered by name (§18.1), so each test is found by its name.
    for n in below.iter().chain(&beyond) {
        let name = format!("recursion {n} deep");
        let t = report.tests.iter().find(|t| t.name == name).unwrap_or_else(|| panic!("no test {name:?}"));
        assert_eq!(t.message().is_none(), below.contains(n), "{}: {:?}", t.name, t.message());
    }
}

/// The bytes painted under the measuring frame, of the [`STACK_SIZE`] of the
/// thread, and the room left above them for that frame and the painting.
const PAINT: usize = 32 << 20;
const ROOM: usize = 16 << 10;
const PAINT_BYTE: u8 = 0xA5;
static CLEAN: [u8; 4096] = [PAINT_BYTE; 4096];

/// `f`, and the bytes of stack it used: the stack under this frame is painted
/// first, and after `f` the lowest byte it changed is found (X-31 F9). Check
/// to C have no safety net of the stack, so a bisection with
/// `with_stack_left` would end the process by a signal; painting does not.
/// A use under [`ROOM`] is read as [`ROOM`].
#[inline(never)]
fn painted<T>(f: impl FnOnce() -> T) -> (T, usize) {
    let anchor = 0u8;
    let sp = std::hint::black_box(&anchor) as *const u8 as usize;
    let bottom = ((sp - ROOM) & !4095) - PAINT;
    // SAFETY: the thread has STACK_SIZE bytes of stack (`onsa_diag::stack`),
    // this frame is near its top, and nothing lives under it now.
    unsafe { std::ptr::write_bytes(bottom as *mut u8, PAINT_BYTE, PAINT) };
    let r = std::hint::black_box(f());
    // SAFETY: the same bytes, under this frame again.
    let paint = unsafe { std::slice::from_raw_parts(bottom as *const u8, PAINT) };
    let mut clean = 0;
    for chunk in paint.chunks(CLEAN.len()) {
        if chunk != &CLEAN[..chunk.len()] {
            clean += chunk.iter().take_while(|b| **b == PAINT_BYTE).count();
            break;
        }
        clean += chunk.len();
    }
    assert!(clean > 0, "`f` used all the paint");
    (r, sp - (bottom + clean))
}

/// The deep forms of the normal form and the forms the entry bounds (spec
/// §2.5): `f` with `k` repetitions, in a one-module package `t` that exports it.
fn deep_form(form: &str, k: usize) -> String {
    let wrap = |w: &dyn Fn(&str) -> String| (0..k).fold("x".to_string(), |s, _| w(&s));
    let literal = format!("{}x{}", "[".repeat(k), "]".repeat(k));
    let body = match form {
        "wrapping add" => wrap(&|s| format!("x +% ({s})")),
        "if" => wrap(&|s| format!("if x > 0 {{ {s} }} else {{ x }}")),
        // The normal form makes a `let` of each of these: they are not deep there.
        "tuple field" => wrap(&|s| format!("({s}, 0).0")),
        "call" => wrap(&|s| format!("id({s})")),
        // A literal that stays deep (W8-05), alone and with the chain of its
        // index (a place: an exported function takes no array to index).
        "literal" => {
            let array = format!("{}I32{}", "[".repeat(k), "; 1]".repeat(k));
            return format!(
                "fn g(_: {array}) -> I32 {{ 0 }}\n@export pub fn f(x: I32) -> I32 {{\n  let xs = {literal}\n  g(xs)\n}}\n"
            );
        }
        "literal and index" => format!("let xs = {literal}\n  xs{}", "[0]".repeat(k)),
        _ => unreachable!("{form}"),
    };
    format!("fn id(x: I32) -> I32 {{ x }}\n@export pub fn f(x: I32) -> I32 {{\n  {body}\n}}\n")
}

const DEEP_FORMS: [&str; 6] = ["wrapping add", "if", "tuple field", "call", "literal", "literal and index"];

/// The most repetitions of `form` the parser takes (spec §2.5): a bisection.
fn deepest_form(form: &str) -> usize {
    let takes = |k| onsa_syntax::parse(onsa_diag::FileId(0), &deep_form(form, k)).diagnostics.is_empty();
    let (mut lo, mut hi) = (1, 256);
    assert!(takes(lo) && !takes(hi), "{form}");
    while hi - lo > 1 {
        let mid = (lo + hi) / 2;
        if takes(mid) { lo = mid } else { hi = mid }
    }
    lo
}

/// The nodes on the deepest path from a Core node down, as V-22 counts them
/// (`onsa_core::verify::depth`: a block, a statement, an expression and a
/// place are one each).
fn core_depth(c: onsa_core::walk::Child<'_>) -> u32 {
    use onsa_core::walk::{Child, Eval, Part, Role, block_children, expr_children, place_children, stmt_children};
    let mut d = 0;
    let mut go = |c| d = d.max(core_depth(c));
    match c {
        Child::Expr(e, ..) => expr_children(e, &mut go),
        Child::Place(p, role) => place_children(p, role, &mut go),
        Child::Block(b, ..) => block_children(b, Role::Read, &mut |p| match p {
            Part::Stmt(s) => {
                let mut ds = 0;
                stmt_children(s, &mut |c| ds = ds.max(core_depth(c)));
                d = d.max(ds + 1);
            }
            Part::Value(v, _) => d = d.max(core_depth(Child::Expr(v, Eval::Always, Role::Read))),
        }),
    }
    d + 1
}

/// The stack of each stage on `form` with `k` repetitions: check (parsing and
/// the analysis), lowering (with the normal form and the verifier) and the C
/// backend (no C compiler), and the Core depth of `f`.
fn stack_of_stages(form: &str, k: usize) -> ([usize; 3], u32) {
    let input = onsa_driver::PackageInput::single_file("t.onsa", deep_form(form, k));
    let mut loaded = onsa_driver::Loaded::from_input(input).unwrap();
    let (analyzed, check) =
        painted(|| onsa_driver::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.message)));
    assert!(
        analyzed.diagnostics.is_empty(),
        "{form} x{k}: {}",
        onsa_diag::to_text(&loaded.sources, &analyzed.diagnostics)
    );
    let (module, lower) =
        painted(|| onsa_driver::lower_core(&analyzed).unwrap_or_else(|e| panic!("{form} x{k}: {e:?}")));
    let opts =
        onsa_backend_c::EmitOptions { prefix: Some("t_".into()), export_fns: vec!["t.f".into()], ..Default::default() };
    let (unit, c) = painted(|| onsa_backend_c::emit(&module, &opts).unwrap_or_else(|d| panic!("{form} x{k}: {d:?}")));
    assert!(unit.source.contains("t_f("), "{form} x{k}: no `t_f` in the C");
    let f = module.fns.iter().find(|f| f.name == "t.f").expect("`t.f`");
    let body = f.body.as_ref().expect("a body");
    let depth =
        core_depth(onsa_core::walk::Child::Block(body, onsa_core::walk::Scope::Opens, onsa_core::walk::Eval::Always));
    ([check, lower, c], depth)
}

/// The stages [`stack_of_stages`] measures, and the loose bounds of each, in
/// K: a repetition, and the use at the most repetitions the parser takes. They
/// are a little under twice the most of the forms measured on
/// aarch64-apple-darwin in a debug build (2026-12-01, X-31 F9): a repetition
/// takes at most 5.5 K in check (`x +% (...)`), 5.9 K in lowering
/// (`(..., 0).0`) and 20.7 K in C (`x +% (...)`, as much a Core node), and
/// a stage uses at most 1085 K (255 calls), 774 K and 5279 K (a literal 255
/// deep). The bound of C is 1.6 times the most: 33 K a Core node times
/// `onsa_core::CORE_DEPTH_LIMIT` (1920) is 62 MiB, within [`STACK_SIZE`].
const STAGES: [(&str, f64, f64); 3] = [("check", 10.0, 2000.0), ("lower", 10.0, 1500.0), ("C", 33.0, 10000.0)];

/// The numbers behind `rules/common.md` 3.4, `onsa_core::CORE_DEPTH_LIMIT`
/// and [`STACK_SIZE`] (printed with `--nocapture`), in this build: the stack
/// each stage uses on each deep form, at the most repetitions the parser
/// takes and at half of them, and from the two a repetition and a Core node.
/// The bounds of [`STAGES`] catch a regression.
#[test]
#[ignore = "heavy: the gate item `heavy` runs it"]
fn heavy_measure_the_stack_of_check_lowering_and_c() {
    let kib = |b: usize| b as f64 / 1024.0;
    onsa_diag::stack::run(|| {
        let mut deep_in_core = 0;
        for form in DEEP_FORMS {
            let k2 = deepest_form(form);
            let k1 = k2 / 2;
            let (u1, d1) = stack_of_stages(form, k1);
            let (u2, d2) = stack_of_stages(form, k2);
            println!("{form}: {k1} and {k2} repetitions, Core depth {d1} and {d2}");
            deep_in_core += usize::from(d2 > d1);
            for (i, (stage, per_rep_bound, at_limit_bound)) in STAGES.iter().enumerate() {
                let grew = kib(u2[i]) - kib(u1[i]);
                let per_rep = grew / (k2 - k1) as f64;
                let per_node = if d2 > d1 { grew / (d2 - d1) as f64 } else { f64::NAN };
                println!(
                    "  {stage}: {:.0} K and {:.0} K; {per_rep:.1} K a repetition, {per_node:.1} K a Core node",
                    kib(u1[i]),
                    kib(u2[i])
                );
                assert!(per_rep <= *per_rep_bound, "{form}, {stage}: {per_rep:.1} K a repetition");
                assert!(kib(u2[i]) <= *at_limit_bound, "{form}, {stage}: {:.0} K at {k2}", kib(u2[i]));
            }
        }
        // A form the normal form keeps deep is measured.
        assert!(deep_in_core > 0, "no form is deep in the Core");
    })
}

/// The stack the C backend uses on a chain of `n` declarations, and the
/// zero a C initializer of an empty array of the last (`[S{n-1}; 0]`) is
/// braced to (`consts::zero`, the first field of each struct down to a
/// `U32`), checked.
fn stack_of_the_zero_of_a_chain(n: usize) -> usize {
    let mut src = String::from("pub struct S0 {\n  x: U32,\n}\n");
    for i in 1..n {
        src.push_str(&format!("pub struct S{i} {{\n  a: S{},\n}}\n", i - 1));
    }
    src.push_str(&format!("pub fn f(s: U32) -> U32 {{\n  let v: [S{}; 0] = []\n  v.len() + s\n}}\n", n - 1));
    let module = lower_here(&src);
    let opts =
        onsa_backend_c::EmitOptions { prefix: Some("t_".into()), export_fns: vec!["t.f".into()], ..Default::default() };
    let (unit, used) = painted(|| onsa_backend_c::emit(&module, &opts).unwrap_or_else(|d| panic!("{d:?}")));
    let zero = format!("{{ {{ {}{{ .x = 0 }}{} }} }}", "{ .a = ".repeat(n - 1), " }".repeat(n - 1));
    assert!(unit.source.contains(&zero), "{n}: no zero of the chain in the C");
    used
}

/// R-319: the zero of a chain of 10000 declarations is made in a loop, on
/// the stack of a command, from check through lowering to the C backend:
/// the C backend uses no more stack on it than on a chain of 1000.
#[test]
fn the_zero_of_an_empty_array_of_a_chain_of_ten_thousand_declarations_is_made() {
    let (short, long) =
        onsa_diag::stack::run(|| (stack_of_the_zero_of_a_chain(1000), stack_of_the_zero_of_a_chain(10000)));
    println!("the C backend: {short} bytes of stack at 1000, {long} at 10000");
    assert!(long <= short, "{short} bytes of stack at 1000, {long} at 10000");
}

/// The stack the interpreter's zero of an element of `Buf.zeroed`
/// (`value::zero`) uses on a chain of `n` declarations, its value dropped
/// after it is measured, and the value checked down to the `U32`.
fn stack_of_the_interpreters_zero_of_a_chain(n: usize) -> usize {
    let mut src = String::from("pub struct S0 {\n  x: U32,\n}\n");
    for i in 1..n {
        src.push_str(&format!("pub struct S{i} {{\n  a: S{},\n}}\n", i - 1));
    }
    src.push_str(&format!("pub fn f(s: U32) -> U32 {{\n  let v: [S{}; 0] = []\n  v.len() + s\n}}\n", n - 1));
    let module = lower_here(&src);
    let last = format!("t.S{}", n - 1);
    let id = module.types.iter().position(|t| t.name == last).unwrap_or_else(|| panic!("no `{last}`"));
    let ty = module.tys.ids().find(|&t| *module.tys.kind(t) == onsa_core::TyKind::Struct(onsa_core::TypeId(id as u32)));
    let (v, used) = painted(|| onsa_interp::zero(&module, ty.expect("the type of the last"), None));
    let mut at = &v;
    for _ in 1..n {
        at = &at.struct_fields().expect("a struct")[0];
    }
    assert!(matches!(at.struct_fields(), Some([Value::U32(0)])), "{n}: {at:?}");
    used
}

/// R-319: the interpreter's zero of a chain of 10000 declarations (of an
/// element of `Buf.zeroed`) is made in a loop: it uses no more stack than
/// of a chain of 1000.
#[test]
fn the_interpreters_zero_of_a_chain_of_ten_thousand_declarations_is_made_in_a_loop() {
    let (short, long) = onsa_diag::stack::run(|| {
        (stack_of_the_interpreters_zero_of_a_chain(1000), stack_of_the_interpreters_zero_of_a_chain(10000))
    });
    println!("the interpreter: {short} bytes of stack at 1000, {long} at 10000");
    assert!(long <= short, "{short} bytes of stack at 1000, {long} at 10000");
}
