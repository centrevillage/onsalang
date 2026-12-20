//! The call depth limit over Onsa source (§12.5, S-222).
//! The limit counts the calls nested in one evaluation, whose
//! entry (the body of a `test`, a function called from outside, a `const`
//! initializer) is depth 0: `f(n)` called from outside makes `n` nested calls,
//! and from the body of a `test`, `n + 1`.
//!
//! The stack of the stages before, from check to the C backend, which have no
//! net of their own, is measured here too, and of the interpreter under the
//! forms that go deep (`onsa_tests::deep_forms`, R-592, R-594):
//! `heavy_measure_the_stack_of_check_lowering_and_c`,
//! `heavy_measure_the_stack_of_the_interpreter_under_the_deep_forms`.

use onsa_diag::stack::{STACK_SIZE, with_stack_left};
use onsa_interp::{Interp, MAX_CALL_DEPTH, Value};
use onsa_tests::deep_forms::{self, BASE_NODES, FORMS, Fit, Form, Kind, LINE_NODES_A_LEVEL, SOURCE_LIMIT};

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

fn on_one_mib(f: impl FnOnce() + Send) {
    std::thread::scope(|s| std::thread::Builder::new().stack_size(1 << 20).spawn_scoped(s, f).unwrap().join().unwrap());
}

#[test]
fn places_at_the_height_limit_on_one_mib() {
    use onsa_core::*;
    onsa_diag::stack::run(|| {
        let at = onsa_diag::Span::empty(onsa_diag::FileId(0), 0);
        let root = LocalId(0);
        for pick in [false, true] {
            let make = || {
                (1..CORE_DEPTH_LIMIT).fold(Place::Local(root), |p, i| {
                    let x = Box::new(Expr::new(Types::U32, at, ExprKind::Local(LocalId(1))));
                    match i % 3 {
                        _ if pick => Place::Pick { choice: x, alts: vec![p, Place::Local(root)] },
                        0 => Place::Field(Box::new(p), 0),
                        1 => Place::Index(Box::new(p), x, at, Bounds::Checked),
                        _ => Place::Payload(Box::new(p), 0, 0),
                    }
                })
            };
            let (p, q) = (make(), make());
            on_one_mib(|| {
                assert_eq!(p.root(), root);
                assert_eq!(p.indexed(), !pick);
                assert!(p.same_text(&q));
            });
        }
    });
}

/// The rule of [`MAX_CALL_DEPTH`] over source: every shape, as deep as the
/// limit lets it go, fits in half of the command stack (R-05).
#[test]
fn every_shape_fits_at_the_limit_with_half_the_stack_to_spare() {
    let module = lower(SHAPES);
    on_one_mib(|| {
        let it = Interp::new(&module);
        for name in NAMES {
            let f = it.fn_by_name(&format!("t.{name}")).unwrap();
            it.call(f, vec![Value::U32(deepest(name))]).unwrap();
        }
    });
    let half = STACK_SIZE / 2;
    for name in NAMES {
        let r = run_left(&module, name, deepest(name), Some(half));
        assert!(matches!(r, Ok(Ok(_))), "{name}: {r:?}");
    }
}

/// Spec §12.5: a call beyond the limit is a panic of the program at the call,
/// for every shape, however deep the program asks (the depth in the panic is
/// the limit, not the request).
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
fn painted<T>(f: impl FnOnce() -> T) -> (T, usize) {
    painted_in(PAINT, f)
}

/// [`painted`] with `paint` bytes painted: a use of all of them is a panic.
#[inline(never)]
fn painted_in<T>(paint: usize, f: impl FnOnce() -> T) -> (T, usize) {
    let anchor = 0u8;
    let sp = std::hint::black_box(&anchor) as *const u8 as usize;
    let bottom = ((sp - ROOM) & !4095) - paint;
    // SAFETY: the thread has STACK_SIZE bytes of stack (`onsa_diag::stack`),
    // this frame is near its top, and nothing lives under it now.
    unsafe { std::ptr::write_bytes(bottom as *mut u8, PAINT_BYTE, paint) };
    let r = std::hint::black_box(f());
    // SAFETY: the same bytes, under this frame again.
    let painted = unsafe { std::slice::from_raw_parts(bottom as *const u8, paint) };
    let mut clean = 0;
    for chunk in painted.chunks(CLEAN.len()) {
        if chunk != &CLEAN[..chunk.len()] {
            clean += chunk.iter().take_while(|b| **b == PAINT_BYTE).count();
            break;
        }
        clean += chunk.len();
    }
    assert!(clean > 0, "`f` used all the {} MiB of paint", paint >> 20);
    (r, sp - (bottom + clean))
}

/// The bytes to paint for a stage whose line is `per_unit` bytes a unit, on
/// `units` of them: what the line allows, and room (a stage over its line
/// uses all the paint, which is a panic).
fn paint_for(per_unit: usize, units: usize) -> usize {
    ((per_unit * units + (2 << 20)) & !4095).min(STACK_SIZE - (24 << 20))
}

/// The use of each stage, in bytes, on one source of a form (`n` wraps): check
/// (parsing and the analysis), lowering (with the normal form and the
/// verifier) and the C backend (no C compiler: none for a form that has a
/// `Buf`, which the C backend does not take, E0200); and the Core depth of
/// the form's function (what a flow lowers to).
struct Used {
    stack: [Option<usize>; 3],
    depth: u32,
}

fn stack_of_stages(form: &Form, fit: &Fit, n: usize) -> Used {
    let name = format!("t.f_{}", form.name);
    // A function is reached from an exported entry, which the C backend takes as the roots of what it emits.
    let source = match form.kind {
        Kind::Fn => deep_forms::source(form, n) + &deep_forms::entry(form),
        Kind::Flow => deep_forms::source(form, n).replace("pub flow f_", "@export pub flow f_"),
    };
    let input = onsa_driver::PackageInput::single_file("t.onsa", source);
    let mut loaded = onsa_driver::Loaded::from_input(input).unwrap();
    let levels = fit.levels(n);
    let nodes = LINE_NODES_A_LEVEL * levels + BASE_NODES;
    let (analyzed, check) = painted_in(paint_for(CHECK_PER_LEVEL, levels), || {
        onsa_driver::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.message))
    });
    assert!(
        analyzed.diagnostics.is_empty(),
        "{} x{n}: {}",
        form.name,
        onsa_diag::to_text(&loaded.sources, &analyzed.diagnostics)
    );
    let (module, lower) = painted_in(paint_for(LOWER_PER_LEVEL, levels), || {
        onsa_driver::lower_core(&analyzed).unwrap_or_else(|e| panic!("{} x{n}: {e:?}", form.name))
    });
    let opts = onsa_backend_c::EmitOptions { prefix: Some("t_".into()), ..Default::default() };
    let c = (!deep_forms::allocates(form)).then(|| {
        // The C backend takes the Core after compile-time evaluation.
        let module = onsa_driver::lower_evaluated(&analyzed, onsa_driver::Purpose::Check)
            .unwrap_or_else(|e| panic!("{} x{n}: {e:?}", form.name));
        let (unit, c) = painted_in(paint_for(onsa_core::STACK_PER_NODE, nodes), || {
            onsa_backend_c::emit(&module, &opts.plan(&module, Default::default(), false), &opts)
                .unwrap_or_else(|d| panic!("{} x{n}: {d:?}", form.name))
        });
        assert!(unit.source.contains(&format!("f_{}", form.name)), "{} x{n}: no `f_{}` in the C", form.name, form.name);
        c
    });
    let depth = deep_forms::item_depth(&module, &name).unwrap_or_else(|| panic!("no Core function of `{name}`"));
    Used { stack: [Some(check), Some(lower), c], depth }
}

/// The lines of the stages [`stack_of_stages`] measures, each by a unit and in
/// bytes. Check and lowering take a level of the source (a form takes one
/// level a wrap or two), lowering and the C backend also a Core node (the
/// depth of V-22, `onsa_core::item_depths`). The line of a node is the
/// contract of the Core's depth, `onsa_core::STACK_PER_NODE` (`CORE_DEPTH_LIMIT`
/// nodes of it fit [`STACK_SIZE`], asserted there); of a level, a little
/// under twice the most of the forms measured on aarch64-apple-darwin in a
/// debug build (2026-12-11, R-592): check 4.5 K, lowering 19.0 K (`fxdp`, 9
/// nodes a level).
const CHECK_PER_LEVEL: usize = 8 << 10;
const LOWER_PER_LEVEL: usize = 40 << 10;
const STAGES: [&str; 3] = ["check", "lower", "C"];
/// `(stage, per level or per node, bytes)`.
const LINES: [(usize, Per, usize); 4] = [
    (0, Per::Level, CHECK_PER_LEVEL),
    (1, Per::Level, LOWER_PER_LEVEL),
    (1, Per::Node, onsa_core::STACK_PER_NODE),
    (2, Per::Node, onsa_core::STACK_PER_NODE),
];

#[derive(Clone, Copy, PartialEq, Debug)]
enum Per {
    Level,
    Node,
}

/// The numbers behind `rules/common.md` 3.4, `onsa_core::CORE_DEPTH_LIMIT`,
/// `onsa_core::STACK_PER_NODE` and [`STACK_SIZE`] (printed with `--nocapture`),
/// in this build: of each of the deep forms (`onsa_tests::deep_forms::FORMS`,
/// the functions and the flows) at the most wraps the source takes (§2.5) and
/// at half of them, the stack each stage uses (check, lowering, the C backend)
/// and, from the two, the stack a level and a Core node of it takes. The
/// [`LINES`] catch a regression, and a form that takes more than
/// `STACK_PER_NODE` a Core node.
#[test]
#[ignore = "heavy: the gate item `heavy` runs it"]
fn heavy_measure_the_stack_of_check_lowering_and_c() {
    let kib = |b: usize| b as f64 / 1024.0;
    onsa_diag::stack::run(|| {
        let mut rows = Vec::new();
        for form in FORMS {
            let fit = deep_forms::fit(form);
            let (n2, n1) = (fit.n, fit.n / 2);
            let (u1, u2) = (stack_of_stages(form, &fit, n1), stack_of_stages(form, &fit, n2));
            let (levels, nodes) = ((fit.levels(n2), fit.levels(n1)), (u2.depth, u1.depth));
            let (dl, dn) = (levels.0 - levels.1, (nodes.0 - nodes.1) as usize);
            let mut row = format!(
                "{:<18} {:>3} levels, {:>4} nodes ({:.1} a level)",
                form.name,
                levels.0,
                nodes.0,
                dn as f64 / dl as f64
            );
            for (stage, name) in STAGES.iter().enumerate() {
                let Some((at1, at2)) = u1.stack[stage].zip(u2.stack[stage]) else {
                    row += &format!("  {name} none");
                    continue;
                };
                let grew = kib(at2) - kib(at1);
                row += &format!(
                    "  {name} {:.0} K ({:.1} a level, {:.1} a node)",
                    kib(at2),
                    grew / dl as f64,
                    if dn > 0 { grew / dn as f64 } else { f64::NAN }
                );
                // A form the normal form keeps flat has no Core node to count: its line is the level's.
                for (_, per, bytes) in LINES.iter().filter(|(s, per, _)| *s == stage && (*per == Per::Level || dn > 0))
                {
                    let (units, at_limit) = if *per == Per::Level { (dl, levels.0) } else { (dn, nodes.0 as usize) };
                    let line = kib(*bytes);
                    assert!(
                        grew <= line * units as f64,
                        "{}, {name}: {grew:.0} K more in {units} {per:?}s\n{row}",
                        form.name
                    );
                    // The use at the limit, with the room a stage keeps that does not grow with the depth.
                    assert!(
                        kib(at2) <= line * at_limit as f64 + ROOM_K,
                        "{}, {name}: {:.0} K at {} levels\n{row}",
                        form.name,
                        kib(at2),
                        levels.0
                    );
                }
                // A form the normal form keeps flat takes no more of the C backend.
                assert!(
                    stage != 2 || dn > 0 || grew <= ROOM_K,
                    "{}: flat Core, {grew:.0} K more in C\n{row}",
                    form.name
                );
            }
            rows.push(row);
        }
        println!(
            "{} forms, at the most wraps the source takes (§2.5) and at half of them:\n{}",
            rows.len(),
            rows.join("\n")
        );
    })
}

/// What a stage keeps that does not grow with the depth, in K.
const ROOM_K: f64 = 512.0;

/// The most wraps of `fit` with a call of the form's function itself at the
/// bottom of the nest (a few levels more than the form's own innermost text
/// takes: `(if left == 0 { .. } else { f(.., left - 1) })`, §2.5).
fn wraps_with_recursion(fit: &Fit) -> usize {
    (SOURCE_LIMIT - RECURSION_LEVELS - fit.base) / fit.per
}

/// The levels the recursion takes at the bottom of the nest, and the room.
const RECURSION_LEVELS: usize = 10;

/// One package of the function forms with a recursion at the bottom of the
/// nest (`deep_forms::recursion`), each of `wraps(fit)` wraps, lowered, and
/// the forms left out with the reason.
fn recursive_package(
    fits: &[(&'static Form, Fit)],
    wraps: &dyn Fn(&Fit) -> usize,
) -> (onsa_core::Module, Vec<(&'static str, &'static str)>) {
    let (mut parts, mut left_out) = (Vec::new(), Vec::new());
    for (form, fit) in fits {
        match deep_forms::recursion(form, wraps(fit)) {
            Ok(text) => parts.push((*form, text)),
            Err(why) => left_out.push((form.name, why)),
        }
    }
    (lower_here(&deep_forms::package_of(&parts)), left_out)
}

/// The calls of [`MAX_CALL_DEPTH`] a form keeps for what its nest calls at the
/// bottom (`mk()` and the conversion of a `FixedStr` literal in `fxd`, a
/// subject `idu(k)`): a call of them past the limit is a panic, so the
/// recursion stops short (with two kept `fxd` fails).
const CALLS_KEPT: u32 = 3;

/// R-594: the interpreter on the deep forms, with a call of the function
/// itself at the bottom of the nest, nested `MAX_CALL_DEPTH - CALLS_KEPT + 1`
/// times (126, with the calls a nest makes, the most the limit takes), of the
/// nest of the most levels the source takes (§2.5). All calls together
/// use at most half the command stack. A form that does not take its call
/// down the nest (the guard not taken) never reaches the limit of the calls: the
/// measure fails on it. The forms that are no function (a flow,
/// which the interpreter does not run) or cannot call themselves are left
/// out (`deep_forms::NO_RECURSION`), and printed.
#[test]
#[ignore = "heavy: the gate item `heavy` runs it"]
fn heavy_measure_the_stack_of_the_interpreter_under_the_deep_forms() {
    let kib = |b: usize| b as f64 / 1024.0;
    let budget = STACK_SIZE;
    onsa_diag::stack::run(|| {
        let fits: Vec<(&Form, Fit)> = FORMS.iter().map(|f| (f, deep_forms::fit(f))).collect();
        let (m2, left_out) = recursive_package(&fits, &wraps_with_recursion);
        let (m1, _) = recursive_package(&fits, &|fit| wraps_with_recursion(fit) / 2);
        let (i1, i2) = (Interp::new(&m1), Interp::new(&m2));
        let mut rows = Vec::new();
        for (form, fit) in fits.iter().filter(|(f, _)| left_out.iter().all(|(name, _)| *name != f.name)) {
            let name = format!("t.f_{}", form.name);
            let id = |m: &onsa_core::Module| {
                let drive = format!("t.drive_{}", form.name);
                onsa_core::FnId(m.fns.iter().position(|f| f.name == drive).expect("the entry") as u32)
            };
            // Drive each form through its last successful call count and the first panic.
            on_one_mib(|| {
                let it = Interp::new(&m2);
                let drive = |n| it.call(id(&m2), vec![Value::U32(n)]);
                drive(MAX_CALL_DEPTH - CALLS_KEPT).unwrap();
                let failure = (MAX_CALL_DEPTH - CALLS_KEPT + 1..=MAX_CALL_DEPTH).find_map(|n| drive(n).err());
                let Some(onsa_interp::Failure::Panic(p)) = failure else { panic!("{}", form.name) };
                assert_eq!(p.message, format!("the call depth reached its limit of {MAX_CALL_DEPTH}"));
            });
            // The stack of the run with `left` calls under a paint of `paint` bytes.
            let used = |m: &onsa_core::Module, interp: &Interp, left: u32, paint: usize| {
                let (r, used) = painted_in(paint, || interp.call(id(m), vec![Value::U32(left)]));
                r.unwrap_or_else(|e| panic!("{}: {}", form.name, &format!("{e:?}")[..200]));
                used
            };
            let (calls, paint) = (MAX_CALL_DEPTH - CALLS_KEPT, budget / 2 + (8 << 20));
            let (d1, d2) = (
                deep_forms::item_depth(&m1, &name).expect("the depth"),
                deep_forms::item_depth(&m2, &name).expect("the depth"),
            );
            // The stack of a call: the runs with the calls less the run with none, by the calls.
            let per_call = |m, interp, paint| {
                used(m, interp, calls, paint).saturating_sub(used(m, interp, 0, 16 << 20)) / calls as usize
            };
            let (c1, c2) = (per_call(&m1, &i1, paint / 2), per_call(&m2, &i2, paint));
            let (total, nodes) = (used(&m2, &i2, calls, paint), (d2 - d1) as f64);
            // The growth from half the wraps to all, a Core node of it (a form the normal form keeps flat has none).
            let per_node = if nodes > 0.0 { (c2 as f64 - c1 as f64) / nodes } else { 0.0 };
            rows.push(format!(
                "{:<18} {:>3} levels, {d2:>4} nodes: a call {:.0} K, {:.0} B a node; {} calls {:.1} MiB, {:.0}% of {} MiB",
                form.name,
                fit.levels(wraps_with_recursion(fit)),
                kib(c2),
                per_node,
                calls + 1,
                total as f64 / f64::from(1 << 20),
                100.0 * total as f64 / budget as f64,
                budget >> 20
            ));
            let row = rows.last().unwrap();
            // The calls went down the nest: enough of them pass the limit, where a guard not taken
            // makes no call.
            let beyond = i2.call(id(&m2), vec![Value::U32(MAX_CALL_DEPTH)]);
            let limit = format!("the call depth reached its limit of {MAX_CALL_DEPTH}");
            assert!(
                matches!(&beyond, Err(onsa_interp::Failure::Panic(p)) if p.message == limit),
                "{}: the calls did not go down the nest\n{row}",
                form.name
            );
            assert!(total * 2 <= budget, "{}: {total} B of {budget}\n{row}", form.name);
        }
        println!(
            "{} forms, nested calls under the most wraps the source takes (§2.5) and half of them; left out: {left_out:?}\n{}",
            rows.len(),
            rows.join("\n")
        );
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
    src.push_str(&format!("@export pub fn f(s: U32) -> U32 {{\n  let v: [S{}; 0] = []\n  v.len() + s\n}}\n", n - 1));
    let module = lower_here(&src);
    let opts = onsa_backend_c::EmitOptions { prefix: Some("t_".into()), ..Default::default() };
    let (unit, used) = painted(|| {
        onsa_backend_c::emit(&module, &opts.plan(&module, Default::default(), false), &opts)
            .unwrap_or_else(|d| panic!("{d:?}"))
    });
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

/// The stack the interpreter's zero of an element of the output storage of `render`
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
/// element of the output storage of `render`) is made in a loop: it uses no more stack than
/// of a chain of 1000.
#[test]
fn the_interpreters_zero_of_a_chain_of_ten_thousand_declarations_is_made_in_a_loop() {
    let (short, long) = onsa_diag::stack::run(|| {
        (stack_of_the_interpreters_zero_of_a_chain(1000), stack_of_the_interpreters_zero_of_a_chain(10000))
    });
    println!("the interpreter: {short} bytes of stack at 1000, {long} at 10000");
    assert!(long <= short, "{short} bytes of stack at 1000, {long} at 10000");
}

fn check_constants(src: &str) {
    let input = onsa_driver::PackageInput::single_file("t.onsa", src);
    let mut loaded = onsa_driver::Loaded::from_input(input).unwrap();
    let checked = onsa_driver::check_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.message));
    assert!(checked.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &checked.diagnostics));
}

#[test]
#[ignore = "heavy: check three chains of 900 constants and lower on a small stack"]
fn heavy_constant_dependencies_on_a_small_stack() {
    for expr in ["id(NEXT)", "NEXT", "{\n  let x = NEXT\n  x\n}"] {
        let mut src = String::from("fn id(x: U32) -> U32 { x }\n");
        for i in 0..900 {
            let rhs = expr.replace("NEXT", &format!("K{}", i + 1));
            src.push_str(&format!("const K{i}: U32 = {rhs}\n"));
        }
        src.push_str("const K900: U32 = 1\n");
        onsa_diag::stack::run(|| check_constants(&src));
        std::thread::Builder::new()
            .stack_size(4 << 20)
            .spawn(move || {
                let m = lower_here(&src);
                assert_eq!(m.consts.len(), 901);
                assert_eq!(m.consts[0].name, "t.K900");
                assert_eq!(m.consts[900].name, "t.K0");
            })
            .unwrap()
            .join()
            .unwrap();
    }
}

#[test]
#[ignore = "heavy: time check of a table that reads 900 later constants"]
fn heavy_constant_dependencies_fanrev900() {
    let entries = (0..900).map(|i| format!("K{i}")).collect::<Vec<_>>().join(", ");
    let mut src = format!("fn id(x: U32) -> U32 {{ x }}\nconst T: [U32; 900] = [{entries}]\n");
    for i in 0..900 {
        src.push_str(&format!("const K{i}: U32 = id({i})\n"));
    }
    src.push_str("@export\npub fn f(i: U32) -> U32 { T[i % 900] }\n");
    onsa_diag::stack::run(|| {
        let start = std::time::Instant::now();
        check_constants(&src);
        println!("fanrev900 check: {:?}", start.elapsed());
    });
}
