//! Unit tests for lowering, monomorphization and the verifier.

use onsa_diag::{FileId, SourceMap};
use onsa_sema::{Module as SModule, Package};

use crate::ir::*;
use crate::{dump, lower, verify};

mod alias_flow_tests;
mod alias_move_arg_tests;
mod alias_tests;
mod bounds_conds_tests;
mod bounds_facts_tests;
mod bounds_states_tests;
mod bounds_tests;
mod build_expr_tests;
mod callee_value_tests;
mod chains_tests;
mod choice_lower_tests;
mod closure_capture_tests;
mod closure_lower_tests;
mod closure_value_tests;
mod const_chain_tests;
mod depth_tests;
mod discard_tests;
mod drops_tests;
mod effects_tests;
mod exits_value_tests;
mod fn_value_lower_tests;
mod fn_value_verify_tests;
mod from_fn_lift_tests;
mod guarded_store_tests;
mod init_tests;
mod materialize_tests;
mod names_tests;
mod normal_form_tests;
mod ord_tests;
mod order_move_tests;
mod order_source_tests;
mod order_tests;
mod owned_for_tests;
mod owned_tests;
mod owns_tests;
mod path_takeout_tests;
mod paths_tests;
mod pick_tests;
mod placed_drops_tests;
mod prim_tests;
mod result_fields_tests;
mod result_tests;
mod temp_takeout_tests;
mod types_tests;
mod unset_tests;
mod verify_tests;
mod views_tests;
mod walk_tests;
mod writes_tests;

pub(crate) fn package(src: &str) -> (SourceMap, Package) {
    let mut sources = SourceMap::default();
    let std_mods: Vec<SModule> = onsa_sema::std_modules()
        .iter()
        .map(|m| {
            let file = sources.add(format!("std/{}", m.file), m.text);
            SModule::new(
                m.segments.iter().map(|s| s.to_string()).collect(),
                file,
                m.text.to_string(),
                onsa_syntax::parse(file, m.text),
            )
        })
        .collect();
    let std = std::sync::Arc::new(Package::std(std_mods));
    let file = sources.add("t.onsa", src);
    let parsed = onsa_syntax::parse(file, src);
    let user = SModule::new(vec!["t".into()], file, src.to_string(), parsed);
    (sources, Package::new("t", vec![user], vec![std]))
}

/// Lower a one-module package (lowering verifies it); panics on check or
/// lowering diagnostics.
pub(crate) fn core(src: &str) -> Module {
    core_opts(src, crate::LowerOptions::default())
}

/// [`core`] without the stage of the normal form
/// (`LowerOptions::skip_normalize`): the Core of a test of a form the
/// lowering makes, which that stage may then split (W8-03).
pub(crate) fn core_unnormalized(src: &str) -> Module {
    core_opts(src, crate::LowerOptions { skip_normalize: true, ..Default::default() })
}

/// [`crate::order::normalize`] of `f` of `m`, of a copy of its body (as
/// `lower::finish` does of the body itself): its body and the locals it adds.
pub(crate) fn normalized_body(m: &Module, f: &FnDef) -> Result<(Option<Block>, Vec<Local>), crate::order::Halt> {
    let alias = crate::alias::table(f, &m.tys);
    let Some(mut body) = f.body.clone() else { return Ok((None, Vec::new())) };
    let fixed = crate::bounds::fixed(&body, &f.locals).0;
    let locals = crate::order::normalize(m, f, (alias, fixed), &mut body)?;
    Ok((Some(body), locals))
}

/// The package of `src` and its analysis, of a source the check reports
/// nothing of: neither its parser (and the checks on its tree; E0011 is
/// one, W8-09 U3a) nor its analysis, after which lowering may assume a
/// checked body.
pub(crate) fn checked(src: &str) -> (SourceMap, Package, onsa_sema::Analysis) {
    let (sources, pkg) = package(src);
    let a = onsa_sema::analyze(&pkg);
    let parsed = pkg.modules.iter().flat_map(|m| &m.parsed.diagnostics);
    let check: Vec<_> = parsed.chain(&a.diagnostics).cloned().collect();
    assert!(check.is_empty(), "check diagnostics:\n{}", onsa_diag::to_text(&sources, &check));
    (sources, pkg, a)
}

/// A diagnostic of the parser's stage (an E0011 of a chain of `as`, §3.1)
/// is one of the check that [`core`] stops on, not a failure of lowering.
#[test]
#[should_panic(expected = "check diagnostics:\nt.onsa:2:3: error[E0011]")]
fn the_helper_stops_on_the_diagnostics_of_the_parser() {
    core("pub fn f(x: I32) -> I64 {\n  x as I64 as I64\n}\n");
}

/// Lowering diagnostics of a source that checks cleanly.
fn core_err(src: &str) -> Vec<onsa_diag::Diagnostic> {
    let (sources, pkg, a) = checked(src);
    match lower(&pkg, &a) {
        Err(crate::LowerFailure::Diagnostics(d)) => d,
        Err(f) => panic!("expected E0200:\n{}", failure_text(&sources, &f)),
        Ok(_) => panic!("expected a lowering error"),
    }
}

/// A variant constructor as a value is the wrapper that makes it (W8-09
/// U2b, `fn_value_lower_tests`), here given to `map_err` by a binding.
#[test]
fn a_variant_constructor_value_is_lowered() {
    let enums = "pub enum Low {\n  Bad,\n}\npub enum High {\n  Wrapped(Low),\n  Other,\n}\n";
    let held = "fn read() -> Result[U32, Low] {\n  Ok(1)\n}\npub fn go() -> Result[U32, High] {\n  let conv = High.Wrapped\n  read().map_err(conv)\n}\n";
    let d = text(&format!("{enums}{held}"));
    assert!(d.contains("fn __ctor.N6_t.High.0(move a0: t.Low)") && d.contains("= fn __ctor.N6_t.High.0"), "{d}");
}

pub(crate) fn failure_text(sources: &onsa_diag::SourceMap, f: &crate::LowerFailure) -> String {
    match f {
        crate::LowerFailure::Diagnostics(d) => onsa_diag::to_text(sources, d),
        crate::LowerFailure::Internal { message, .. } | crate::LowerFailure::Order { message, .. } => {
            format!("internal: {message}")
        }
        crate::LowerFailure::Verify { error, item_core } => format!("{error}\n{item_core}"),
    }
}

fn text(src: &str) -> String {
    dump(&core(src))
}

/// The implicit `cfg` of `init` is made before the arguments of its call are
/// lowered (`item_call`): of a `const` before the flow, which lowers first,
/// the empty `Config` is before the instance its argument makes.
#[test]
fn the_implicit_parameters_of_a_call_are_made_before_its_arguments() {
    let d = text(
        "struct W[T] {\n  v: T,\n}\nfn unwrap(w: W[F32]) -> F32 {\n  w.v\n}\nfn one(s: osc.State) -> U32 {\n  1\n}\n\
         const C: U32 = one(osc.init(unwrap(W { v: 1.0 })))\n\
         pub flow osc(x: F32 at sample) -> F32 at sample {\n  x\n}\npub fn go() -> U32 {\n  C\n}\n",
    );
    let at = |s: &str| d.find(s).unwrap_or_else(|| panic!("no `{s}`:\n{d}"));
    assert!(at("type t.osc.Config = struct {}") < at("type t.W__F32 ="), "{d}");
}

#[test]
fn an_initializer_may_drop_a_state_before_its_flow_is_lowered() {
    let w = "struct W {\n  v: osc.State,\n}\nfn make() -> W { W { v: osc.init(48000.0) } }";
    let local = "{\n  let s = make()\n  one(s)\n}";
    for (defs, ty, first, second) in [
        ("", "osc.State", "osc.init(48000.0)", "{\n  let s = osc.init(48000.0)\n  one(s)\n}"),
        (w, "W", "make()", local),
        (
            "struct G[T] {\n  v: T,\n  s: osc.State,\n}\nfn make() -> G[U32] { G { v: 5, s: osc.init(1.0) } }",
            "G[U32]",
            "make()",
            local,
        ),
        ("struct W {\n  v: [osc.State; 1],\n}\nfn make() -> W { W { v: [osc.init(1.0)] } }", "W", "make()", local),
        (w, "W", "make()", "{\n  let a = par i in 0 ..< 2 { one(make()) + i }\n  a[0]\n}"),
        (w, "W", "make()", "(fn(w: W) -> U32 { 1 }).(make())"),
    ] {
        let d = text(&format!(
            "{defs}\nfn one(s: {ty}) -> U32 {{ 1 }}\n\
             const C: U32 = one({first})\nconst D: U32 = {second}\n\
             pub flow osc(x: F32 at sample) -> F32 at sample {{\n  x\n}}\n"
        ));
        assert!(!d.contains("t.C.__init") && d.contains("t.D.__init"), "{d}");
    }
}

#[test]
fn operators_carry_overflow_modes() {
    let d = text(
        "pub fn f(a: I32, b: I32) -> I32 {\n  let c = a + b\n  let w = a +% b\n  let s = a *| b\n  let _ = a / b\n  let _ = a % b\n  let _ = a << 3\n  (c - w) & s\n}\n",
    );
    assert!(d.contains("(a + b)"), "{d}");
    assert!(d.contains("(a +% b)"), "{d}");
    assert!(d.contains("(a *| b)"), "{d}");
    assert!(d.contains("(a / b)"), "{d}");
    assert!(d.contains("(a << 3:U32)"), "{d}");
}

#[test]
fn float_rem_is_fmod_and_literals_keep_their_kind() {
    let d = text("pub fn f(x: F32, y: F64) -> F32 {\n  let _ = y % 2.0\n  x % 1.5\n}\n");
    assert!(d.contains("math.fmod.F64(y, 2.0:F64)"), "{d}");
    assert!(d.contains("math.fmod.F32(x, 1.5:F32)"), "{d}");
}

#[test]
fn try_lowers_to_switch_with_early_return() {
    let d = text("pub fn f(x: Option[I32]) -> Option[I32] {\n  let v = x?\n  Some(v + 1)\n}\n");
    assert!(d.contains("type std.core.Option__I32 = enum { None, Some(I32) }"), "{d}");
    assert!(d.contains("switch x {"), "{d}");
    assert!(d.contains("return std.core.Option__I32.None"), "{d}");
    assert!(d.contains("payload(x, Some, 0)"), "{d}");
    assert!(d.contains("std.core.Option__I32.Some((v + 1:I32))"), "{d}");
}

#[test]
fn match_on_enum_is_a_switch() {
    let d = text(
        "pub enum Shape {\n  Circle(F32),\n  Rect(F32, F32),\n}\n\npub fn area(s: Shape) -> F32 {\n  match s {\n    Shape.Circle(r) => r * r,\n    Shape.Rect(w, h) => w * h,\n  }\n}\n",
    );
    assert!(d.contains("switch s {"), "{d}");
    assert!(d.contains("Circle => {"), "{d}");
    assert!(d.contains("let r: F32 = payload(s, Circle, 0)"), "{d}");
    assert!(d.contains("Rect => {"), "{d}");
}

/// `return e` with `e: ()` keeps `e` as a statement before the `return`
/// (R-07): the call runs, then the function is left.
#[test]
fn return_of_a_unit_call_keeps_the_call() {
    let d = text(
        "fn bump(inout x: I32) {\n  x = x + 1\n}\n\npub fn f(inout x: I32, c: Bool) {\n  if c {\n    return bump(inout x)\n  }\n  x = x + 100\n}\n",
    );
    let f = d.find("fn t.f").unwrap_or_else(|| panic!("{d}"));
    let body = &d[f..];
    let call = body.find("t.bump(").unwrap_or_else(|| panic!("the call is dropped: {d}"));
    let ret = body.find("return").unwrap_or_else(|| panic!("{d}"));
    assert!(call < ret, "the call comes after the return: {d}");
}

/// A `match` whose value is not used, with a guard: the arms of an `Exits`,
/// each that matches left by a `Leave` (R-554). The same `match` whose value
/// is used (W8-06 U5): an `Exits` of the value, each `Leave` with the value
/// of its arm, and no result local.
#[test]
fn match_with_guard_uses_exits() {
    let d = text(
        "pub fn f(inout y: I32, x: Option[I32]) {\n  match x {\n    Some(v) if v > 0 => {\n      y = v\n    },\n    \
         Some(v) => {\n      y = -v\n    },\n    None => {\n      y = 0\n    },\n  }\n}\n",
    );
    assert!(d.contains("exits {") && d.contains("} or {") && d.contains("leave") && !d.contains("__done"), "{d}");
    assert!(d.contains("(tag(x) == 1:U8)"), "{d}");
    assert!(!d.contains("__result"), "{d}");
    let d = text(
        "pub fn f(x: Option[I32]) -> I32 {\n  match x {\n    Some(v) if v > 0 => v,\n    Some(v) => -v,\n    None => 0,\n  }\n}\n",
    );
    assert!(d.contains("exits {") && d.contains("leave v") && d.contains("leave 0:I32"), "{d}");
    assert!(!d.contains("__result") && !d.contains("leave\n"), "{d}");
}

/// X1 (W8-04 U3-0): of a general `match`, the last arm of no guard has no
/// test (§7: the arms of no guard cover every value), so no path falls
/// through it: of `Bool`, and of arms of guards before it; a pattern of no
/// lowering in it is reported still (E0200). An arm of a guard keeps its test.
#[test]
fn the_last_arm_of_no_guard_has_no_test() {
    let arm = |pat: &str, v: &str| format!("    {pat} => {{\n      y = {v}\n    }},\n");
    let f = |params: &str, arms: &[String]| {
        format!("pub fn f(inout y: I32, {params}) {{\n  match x {{\n{}  }}\n}}\n", arms.concat())
    };
    let d = text(&f("x: Bool", &[arm("true", "1"), arm("false", "2")]));
    assert!(
        d.contains("if (x == true) {") && !d.contains("(x == false)") && d.contains("} or {\n    y = 2:I32"),
        "{d}"
    );
    let guards = [arm("true if c", "1"), arm("false if c", "2"), arm("true", "3"), arm("false", "4")];
    let d = text(&f("x: Bool, c: Bool", &guards));
    assert!(d.matches("(x == false)").count() == 1 && d.contains("} or {\n    y = 4:I32"), "{d}");
    let d = text(&f("x: Option[I32]", &[arm("Some(v) if v > 0", "v"), arm("Some(v)", "-v"), arm("None", "0")]));
    assert!(d.contains("(tag(x) == 1:U8)") && !d.contains("(tag(x) == 0:U8)"), "{d}");
    // The two instances have no root of their own. Their type errors
    // prove both patterns were lowered, including the last (no test).
    let last = [arm("true if c", "1"), arm("Flags.YES | true", "2"), arm("Flags.NO | false", "3")];
    let consts = "pub struct Bits[T] { x: T }\nimpl[T] Bits[T] {\n  const YES: Bool = \"a\".len() == 1\n  const NO: Bool = \"bb\".len() == 1\n}\ntype Flags = Bits[U8]\n";
    let src = format!("{consts}{}", f("x: Bool, c: Bool", &last));
    let ds = core_err(&src);
    assert_eq!(ds.len(), 2, "{ds:?}");
    for text in ["\"a\"", "\"bb\""] {
        assert!(
            ds.iter().any(|d| d.code == onsa_diag::Code::E0200 && d.span.start as usize == src.find(text).unwrap()),
            "{ds:?}"
        );
    }
}

#[test]
fn option_equality_uses_generated_eq() {
    let d = text("pub fn f(a: Option[U8], b: U8) -> Bool {\n  a == Some(b)\n}\n");
    // The borrowed literal goes to a `let` (N6).
    assert!(
        d.contains(
            "let __t: std.core.Option__U8 = std.core.Option__U8.Some(b)\n  __eq.N19_std.core.Option__U8(a, __t)"
        ),
        "{d}"
    );
    assert!(
        d.contains("rt fn __eq.N19_std.core.Option__U8(a: std.core.Option__U8, b: std.core.Option__U8) -> Bool"),
        "{d}"
    );
    assert!(d.contains("if (tag(a) != tag(b)) {"), "{d}");
}

#[test]
fn for_over_array_is_an_index_loop() {
    let d = text("pub fn sum(xs: [F32; 4]) -> F32 {\n  var acc = 0.0\n  for x in xs { acc = acc + x }\n  acc\n}\n");
    assert!(d.contains("for __i in 0:U32..4:U32 {"), "{d}");
    assert!(d.contains("let x: F32 = xs[known __i]"), "{d}");
}

#[test]
fn for_over_span_uses_len_prim() {
    let d =
        text("pub rt fn total(xs: Span[F32]) -> F32 {\n  var acc = 0.0\n  for x in xs { acc = acc + x }\n  acc\n}\n");
    // The end held before the loop (V-24).
    assert!(d.contains("let __t: U32 = len(xs)\n  for __i in 0:U32..__t {"), "{d}");
}

#[test]
fn from_fn_closure_is_inlined() {
    let d = text(
        "use std.array\n\npub fn squares(k: F32) -> [F32; 3] {\n  array.from_fn(fn(i) { (F32.round_from(i)) * k })\n}\n",
    );
    // A `Build` (V-36) where the value goes, the result: no array copied.
    let build = "  build __i < 3 call {\n    let i: U32 = __i\n    (round.U32.F32(i) * k)\n  }\n";
    assert!(d.contains(build) && !d.contains("__arr") && !d.contains("zeroed"), "{d}");
    assert!(d.contains("sret"), "{d}");
}

#[test]
fn generics_are_monomorphized_and_deduplicated() {
    let d = text(
        "pub fn clamp[T: PartialOrd](x: T, lo: T, hi: T) -> T {\n  if x < lo { lo } else if x > hi { hi } else { x }\n}\n\npub fn f(a: F32, b: I32) -> F32 {\n  let p = clamp(a, 0.0, 1.0)\n  let q = clamp(a, 0.5, 1.0)\n  let _ = clamp(b, 0, 10)\n  p + q\n}\n",
    );
    assert_eq!(d.matches("fn t.clamp__F32(").count(), 1, "{d}");
    assert_eq!(d.matches("fn t.clamp__I32(").count(), 1, "{d}");
    assert!(d.contains("t.clamp__F32(a, 0.0:F32, 1.0:F32)"), "{d}");
}

/// A `for` over `a..=b` is one loop with its end included (S-257): the dump
/// shows `..=`, and `..<` as before.
#[test]
fn a_for_over_a_closed_range_keeps_its_end() {
    let d = text(
        "pub fn f(n: U8) -> U32 {\n  var c: U32 = 0\n  for _ in 0..=n { c = c + 1 }\n  for _ in 0..<n { c = c + 1 }\n  c\n}\n",
    );
    assert!(d.contains("in 0:U8..=n {") && d.contains("in 0:U8..n {"), "{d}");
}

#[test]
fn const_generics_name_instances() {
    let d = text("use std.math.{sum}\n\npub fn f(xs: [F32; 4]) -> F32 {\n  sum(xs)\n}\n");
    assert!(d.contains("std.math.sum__F32__4(xs)"), "{d}");
    assert!(d.contains("rt fn std.math.sum__F32__4(xs: [F32; 4]) -> F32"), "{d}");
    assert!(d.contains("for i in 1:U32..4:U32 {"), "{d}");
}

#[test]
fn consts_and_assoc_consts() {
    let d =
        text("const N: U32 = 8\nconst TWO_PI: F32 = 6.283\n\npub fn f() -> F32 {\n  let _ = N\n  F32.PI * TWO_PI\n}\n");
    assert!(d.contains("const t.N: U32 = 8:U32"), "{d}");
    assert!(d.contains("3.1415927:F32"), "{d}");
    assert!(d.contains("const t.TWO_PI"), "{d}");
}

#[test]
fn methods_and_builtin_prims() {
    let d = text(
        "pub fn f(x: F64, n: I64) -> I32 {\n  let a = I32.trunc_sat_from(x)\n  let b = match I32.narrow_from(n) {\n    Some(v) => v,\n    None => 0,\n  }\n  let _ = x.to_bits()\n  a + b\n}\n",
    );
    assert!(d.contains("trunc_sat.F64.I32(x)"), "{d}");
    // `narrow_from` is Onsa over its primitive (S-71).
    assert!(d.contains("std.core.num.I32.narrow_from__I64(n)"), "{d}");
    assert!(d.contains("narrow_parts.I64.I32(x)"), "{d}");
    assert!(d.contains("to_bits.F64(x)"), "{d}");
    assert!(d.contains("switch "), "{d}");
}

#[test]
fn span_coercions_and_bang_methods() {
    let d = text(
        "pub rt fn fill(inout out: Span[F32]) {\n  out.fill!(0.0)\n}\n\npub rt fn g(inout buf: [F32; 8]) -> U32 {\n  fill(inout buf)\n  buf.fill!(1.0)\n  let n = buf.len()\n  n\n}\n",
    );
    assert!(d.contains("fill(inout span(buf))"), "{d}");
    // `fill` of a `Span` is a primitive, of an array std's Onsa (§5.3, S-853).
    assert!(d.contains("fill(inout out, 0.0:F32)"), "{d}");
    assert!(d.contains("std.core.seq.[T; N].fill__F32__8(inout buf, 1.0:F32)"), "{d}");
    // `len` of an array is std's Onsa too (S-862).
    assert!(d.contains("let n: U32 = std.core.seq.[T; N].len__F32__8(buf)"), "{d}");
}

#[test]
fn flow_members_are_lowered_when_referenced() {
    let d = text(
        "pub flow one(x: F32 at sample) -> F32 at sample {\n  x\n}\n\npub fn mk(sr: F32) -> one.State {\n  one.init(sr)\n}\n",
    );
    assert!(d.contains("type t.one.State = struct { _poisoned: Bool, _initialized: Bool }"), "{d}");
    assert!(d.contains("fn t.one.init(cfg: t.one.Config, sample_rate: F32) -> t.one.State sret s {"), "{d}");
    assert!(d.contains("rt fn t.one.__tick(inout s: t.one.State, x: F32) -> F32 {"), "{d}");
}

/// S-67: lowering does not stop at the first unsupported feature of a
/// function; the driver removes the duplicates (`onsa_driver::reduce`).
#[test]
fn every_unsupported_feature_of_a_function_is_reported() {
    // `assert_near` as a value: an E0200 of a form this version keeps (S-1304).
    let src = "use std.dsp.test.assert_near\n\nfn pick(h: fn(F64, F64, F64), x: U32) -> U32 {\n  x\n}\n\n\
               pub fn two() -> Bool {\n  (pick(assert_near, 1) == 1) && (pick(assert_near, 2) == 2)\n}\n\n\
               pub fn lt[T: PartialOrd](a: T, b: T) -> Bool {\n  pick(assert_near, 3) == 3\n}\n\n\
               pub fn use_lt(a: [I32; 2], p: (I32, I32)) -> Bool {\n  lt(a, a) && lt(p, p)\n}\n";
    let diags = core_err(src);
    let mut at: Vec<u32> = diags.iter().map(|d| d.span.start).collect();
    at.sort();
    assert!(diags.iter().all(|d| d.code == onsa_diag::Code::E0200), "{diags:?}");
    // The two values of `two`, and that of `lt` once: the second instance
    // finds the expression already a placeholder
    let at_arg = |n: &str| src.find(&format!("assert_near, {n}")).unwrap() as u32;
    let (first, second, generic) = (at_arg("1"), at_arg("2"), at_arg("3"));
    assert_eq!(at, [first, second, generic], "{diags:?}");
}

/// S-67: an arm pattern that uses an unsupported feature is a placeholder
/// too, and lowering goes on (W1-04/b M-1); a value of a type lowering does
/// not lower is none: it stops the unit with that one E0200 (§18.1).
#[test]
fn a_type_stops_the_unit_and_patterns_do_not_stop_the_item() {
    let lines = |src: &str| {
        let mut l: Vec<(u32, String)> = core_err(src)
            .iter()
            .map(|d| (src[..d.span.start as usize].matches('\n').count() as u32 + 1, d.message.clone()))
            .collect();
        l.sort();
        l
    };
    let locals = "pub fn f() -> I32 uses {Alloc} {\n  let _ = \"abc\"\n  let _ = \"def\"\n  \
                  let _ = assert_near\n  1\n}\n\nuse std.dsp.test.assert_near\n";
    // A type lowering does not lower stops the unit at its first expression
    // (§18.1, S-67): neither the second `Str` nor the value after it (an
    // E0200 of its own, S-1304) is reported.
    let got = lines(locals);
    assert_eq!(got.iter().map(|(l, _)| *l).collect::<Vec<_>>(), [2], "{got:?}");
    assert!(got[0].1.contains("Shared type `Str`"), "{got:?}");
    let eq = "pub fn g() -> I32 uses {Alloc} {\n  if \"a\" == \"b\" { 1 } else { 2 }\n}\n";
    assert_eq!(lines(eq).len(), 1, "{:?}", lines(eq));
    let arms = "const K: U32 = {\n  let a = \"ok\".len()\n  a\n}\n\n\
                fn pick(h: fn(F64, F64, F64), x: U32) -> U32 {\n  x\n}\n\n\
                pub fn m(x: U32) -> U32 {\n  match x {\n    \
                K => 1,\n    _ => if pick(assert_near, 1) == 1 { 1 } else { 2 },\n  }\n}\n\n\
                use std.dsp.test.assert_near\n";
    // A stopped constant makes a pattern hole. It is reported once at
    // its own expression, and the arm after it is reported too.
    let got = lines(arms);
    assert_eq!(got.iter().map(|(l, _)| *l).collect::<Vec<_>>(), [2, 13], "{got:?}");
    assert!(got[0].1.contains("Shared type `Str`") && got[1].1.contains("as a function value"), "{got:?}");
}

#[test]
fn unsupported_features_are_e0200() {
    let diags = core_err("pub fn f() -> Str {\n  \"abc\"\n}\n");
    assert_eq!(diags[0].code, onsa_diag::Code::E0200, "{diags:?}");
}

const CYCLE_MK: &str = "rt fn mk[T: Default]() -> T {\n  T.default()\n}\n";

/// One E0903 with the note of the way by the declarations: the names of the
/// instances and of what lowering makes are not shown (§18.1).
#[test]
fn a_cycle_of_the_instances_is_one_e0903_with_its_way_by_the_declarations() {
    let q = "pub struct Q {\n  n: I32,\n}\nimpl Default for Q {\n  rt fn default() -> Q {\n    let q: Q = mk()\n    q\n  }\n}\n";
    let src = format!("{q}{CYCLE_MK}");
    let diags = core_err(&src);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].code, onsa_diag::Code::E0903);
    let at = diags[0].span.start as usize;
    assert!(src[at..].starts_with("mk()"), "the first call written: {diags:?}");
    assert!(diags[0].message.contains("`Q.default` recurses through `mk`"), "{diags:?}");
    assert_eq!(diags[0].notes.len(), 1, "{diags:?}");
    assert!(diags[0].notes[0].message.ends_with("cycle: Q.default -> mk -> Q.default"), "{diags:?}");
}

/// The way goes through what a derive makes, by the declaration of its type.
#[test]
fn the_way_of_a_cycle_through_a_derive_names_the_type_of_the_derive() {
    let src = "pub struct P: Default {\n  q: Q,\n}\npub struct Q {\n  n: I32,\n}\nimpl Default for Q {\n  rt fn default() -> Q {\n    P.default().q\n  }\n}\n";
    let diags = core_err(src);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert!(diags[0].notes[0].message.ends_with("cycle: Q.default -> P.default -> Q.default"), "{diags:?}");
}

/// Two instances of one call have the same position and text: the driver
/// keeps one (§18.1). Two types through one `mk` differ in the text: two.
#[test]
fn the_text_of_an_e0903_tells_two_cycles_and_not_two_instances() {
    let w = "pub struct W[T] {\n  v: T,\n}\nimpl[T: Default] Default for W[T] {\n  rt fn default() -> W[T] {\n    let w: W[T] = mk()\n    w\n  }\n}\n";
    let uses = "pub rt fn a() -> W[I32] {\n  W.default()\n}\npub rt fn b() -> W[U8] {\n  W.default()\n}\n";
    let diags = core_err(&format!("{CYCLE_MK}{w}{uses}"));
    assert_eq!(diags.len(), 2, "one for each instance: {diags:?}");
    assert_eq!(diags[0].message, diags[1].message);
    assert_eq!(diags[0].span, diags[1].span);
    let q = |n: u32| {
        format!(
            "pub struct Q{n} {{\n  n: I32,\n}}\nimpl Default for Q{n} {{\n  rt fn default() -> Q{n} {{\n    let q: Q{n} = mk()\n    q\n  }}\n}}\n"
        )
    };
    let diags = core_err(&format!("{CYCLE_MK}{}{}", q(1), q(2)));
    assert_eq!(diags.len(), 2, "{diags:?}");
    assert_ne!(diags[0].message, diags[1].message);
}

/// An unsupported feature and a cycle are reported at once, and a placeholder
/// is no call: the cycle it would close is not a cycle yet (S-911).
#[test]
fn a_placeholder_is_no_edge_and_the_e0200_goes_with_the_e0903() {
    let q = "pub struct Q {\n  n: I32,\n}\nimpl Default for Q {\n  rt fn default() -> Q {\n    let q: Q = mk()\n    q\n  }\n}\n";
    let hole = "pub fn f() -> Str {\n  \"abc\"\n}\n";
    let codes: Vec<_> = core_err(&format!("{q}{CYCLE_MK}{hole}")).iter().map(|d| d.code).collect();
    assert_eq!(codes, [onsa_diag::Code::E0200, onsa_diag::Code::E0903]);
    // A call through a value is not counted (§10 rule 5): no E0903.
    let app = "rt fn app(f: rt fn() -> Q) -> Q {\n  f.()\n}\npub struct Q {\n  n: I32,\n}\nimpl Default for Q {\n  rt fn default() -> Q {\n    app(Q.default)\n  }\n}\n";
    core(app);
}

/// What lowering alone makes may recur on a recursive type (S-914): a cycle
/// with no function written in the source is not reported, and one with
/// such a function is, at its call. The modules are made by hand: no program
/// of this version closes the first (`Array` is not lowered).
#[test]
fn a_cycle_of_what_lowering_makes_is_not_reported() {
    let (_, pkg) = package("rt fn w() -> U32 {\n  1\n}\n");
    let a = onsa_sema::analyze(&pkg);
    let flat = onsa_sema::flatten(&pkg);
    let span = onsa_diag::Span::new(FileId(0), 0, 0);
    let call = |to: u32| Expr::new(Types::U32, span, ExprKind::Call { callee: Callee::Fn(FnId(to)), args: Vec::new() });
    let generated = FnDef {
        env: 0,
        wrapper: false,
        name: "__eq.L".into(),
        params: Vec::new(),
        ret: Types::U32,
        sret: false,
        rt: true,
        locals: Vec::new(),
        body: Some(Block { stmts: Vec::new(), value: Some(Box::new(call(0))) }),
        span,
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: Vec::new(),
        ret_local: None,
    };
    let mut m = Module { fns: vec![generated], ..Module::default() };
    assert!(crate::rt_cycles::rt_cycles(&m, &a, &flat).is_empty());
    let w = a.defs.iter().position(|d| d.name == "w").expect("the function");
    m.fns[0].decl = Some(onsa_sema::DefId(w as u32));
    let diags = crate::rt_cycles::rt_cycles(&m, &a, &flat);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert!(diags[0].notes[0].message.ends_with("cycle: w -> w"), "{diags:?}");
}

#[test]
fn verifier_rejects_bad_modules() {
    let span = onsa_diag::Span::new(FileId(0), 0, 0);
    let mut m = Module::default();
    m.fill_all_facts();
    m.fns.push(FnDef {
        env: 0,
        wrapper: false,
        name: "bad".into(),
        params: Vec::new(),
        ret: Types::int(IntKind::I32),
        sret: false,
        rt: false,
        locals: vec![Local::value("x", Types::int(IntKind::I32))],
        body: Some(Block {
            stmts: Vec::new(),
            value: Some(Box::new(Expr::new(Types::int(IntKind::I32), span, ExprKind::Local(LocalId(0))))),
        }),
        span,
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: Vec::new(),
        ret_local: None,
    });
    let err = verify(&m).unwrap_err();
    assert!(err.message.contains("read before definition"), "{err}");
    assert_eq!(err.rule, crate::Rule::V04, "{err}");
    // Type mismatch: a Bool body for an I32 function.
    m.fns[0].body = Some(Block {
        stmts: Vec::new(),
        value: Some(Box::new(Expr::new(Types::BOOL, span, ExprKind::Lit(Lit::Bool(true))))),
    });
    let err = verify(&m).unwrap_err();
    assert!(err.message.contains("mismatch"), "{err}");
    assert_eq!(err.rule, crate::Rule::V01, "{err}");
}

/// V-25 (S-196): an index known in range and not proved in range (`[0][1]`) is in the sample loop of a
/// generated `process` only. The same index outside it, before the loop of `process` or in the loop of
/// another function, fails the verifier.
#[test]
fn the_verifier_rejects_an_index_known_in_range_outside_the_sample_loop() {
    let mut m = core("pub flow f(x: F32 at sample) -> F32 at sample {\n  x\n}\n");
    let span = onsa_diag::Span::new(FileId(0), 0, 0);
    let one = m.tys.intern(TyKind::Array(Types::U32, 1));
    m.fill_all_facts();
    let index = |bounds: Bounds| {
        let zero = Expr::new(Types::U32, span, ExprKind::Lit(Lit::Int(0)));
        let past = Expr::new(Types::U32, span, ExprKind::Lit(Lit::Int(1)));
        let base = Expr::new(one, span, ExprKind::Array(vec![zero]));
        let e = Expr::new(Types::U32, span, ExprKind::Index { base: Box::new(base), index: Box::new(past), bounds });
        Stmt { span, kind: StmtKind::Expr(e) }
    };
    let process = m.flows[0].fns.process.expect("a `process`").0 as usize;
    fn body(m: &mut Module, f: usize) -> &mut Vec<Stmt> {
        &mut m.fns[f].body.as_mut().expect("a body").stmts
    }
    body(&mut m, process).insert(0, index(Bounds::Checked));
    verify(&m).unwrap_or_else(|e| panic!("{e}"));
    body(&mut m, process)[0] = index(Bounds::Known);
    let err = verify(&m).unwrap_err();
    assert!(err.message.contains("outside the sample loop") && err.fn_name.ends_with(".process"), "{err}");
    assert_eq!(err.rule, crate::Rule::V25, "{err}");
    body(&mut m, process).remove(0);
    verify(&m).unwrap_or_else(|e| panic!("{e}"));
    let i = LocalId(0);
    let lit = |n| Expr::new(Types::U32, span, ExprKind::Lit(Lit::Int(n)));
    // A loop that runs: in the body of one that does not, all is proved.
    let looped = StmtKind::for_excluded(i, lit(0), lit(1), Block { stmts: vec![index(Bounds::Known)], value: None });
    m.fns.push(FnDef {
        env: 0,
        wrapper: false,
        name: "other".into(),
        params: Vec::new(),
        ret: Types::UNIT,
        sret: false,
        rt: true,
        locals: vec![Local::value("i", Types::U32)],
        body: Some(Block { stmts: vec![Stmt { span, kind: looped }], value: None }),
        span,
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: Vec::new(),
        ret_local: None,
    });
    let err = verify(&m).unwrap_err();
    assert!(err.message.contains("outside the sample loop") && err.fn_name == "other", "{err}");
}

/// Every table has the built-in types at the ids of their constants
/// (`ir::BUILTINS`), and no kind twice: interning one gives its id again.
#[test]
fn the_built_in_types_are_at_the_ids_of_their_constants() {
    let mut t = Types::default();
    let n = t.kinds().len();
    use IntKind::*;
    let ints = [I8, I16, I32, I64, U8, U16, U32, U64].map(|k| (TyKind::Int(k), Types::int(k)));
    let floats = [FloatKind::F32, FloatKind::F64].map(|k| (TyKind::Float(k), Types::float(k)));
    let others = [(TyKind::Bool, Types::BOOL), (TyKind::Char, Types::CHAR), (TyKind::Unit, Types::UNIT)];
    for (k, id) in ints.into_iter().chain(floats).chain(others).chain([(TyKind::Int(U32), Types::U32)]) {
        assert_eq!(t.intern(k.clone()), id, "{k:?}");
        assert_eq!((t.kind(id), Types::builtin(id)), (&k, Some(&k)));
    }
    assert_eq!(t.kinds().len(), n, "no built-in type is made again");
    let arr = t.intern(TyKind::Array(Types::U32, 2));
    assert_eq!((arr.index(), t.intern(TyKind::Array(Types::U32, 2)), Types::builtin(arr)), (n, arr, None));
}

/// A planar array is an array of spans (§5.3): neither an array of another
/// element, a span, nor a tuple with a span is one.
#[test]
fn a_planar_array_is_an_array_of_spans() {
    let mut t = Types::default();
    let span = t.intern(TyKind::Span(Types::U32));
    let planar = t.intern(TyKind::Array(span, 2));
    let others = [t.intern(TyKind::Array(Types::U32, 2)), span, t.intern(TyKind::Tuple(Box::new([span, Types::U32])))];
    assert!(t.is_planar(planar));
    assert_eq!(others.map(|o| t.is_planar(o)), [false; 3]);
}

// ---------------------------------------------------------------- flows (T3-5, T3-6)

#[test]
fn only_layout_depends_on_pointer_width() {
    let run = |ptr| {
        let mut m = core(RESONATOR);
        assert!(m.layout.is_none());
        let before = dump(&m);
        let target = crate::target::Target { ptr, ..Default::default() };
        crate::target::place_module(&mut m, &target);
        assert_eq!(dump(&m), before);
        let span = m.tys.ids().find(|&t| matches!(m.tys.kind(t), TyKind::Span(_))).unwrap();
        (before, crate::size_align(&m, span))
    };
    let (narrow, a) = run(4);
    let (wide, b) = run(8);
    assert_eq!(narrow, wide);
    assert_eq!((a, b), ((8, 4), (16, 8)));
}

pub(crate) fn core_opts(src: &str, opts: crate::LowerOptions) -> Module {
    let (sources, pkg, a) = checked(src);
    crate::lower_with(&pkg, &a, &opts).unwrap_or_else(|f| panic!("lowering failed:\n{}", failure_text(&sources, &f)))
}

/// Byte offset of `needle` in `hay`, panicking with the dump when absent.
fn pos(hay: &str, needle: &str) -> usize {
    hay.find(needle).unwrap_or_else(|| panic!("`{needle}` not found in:\n{hay}"))
}

const RESONATOR: &str = "use std.math.{exp, cos}

pub flow resonator(x: F32 at sample, fc: F32 at block, bw: F32 at block) -> F32 at sample {
  let r  = exp(-(F32.PI * bw) / sample_rate())
  let w  = (2.0 * F32.PI * fc) / sample_rate()
  let b1 = 2.0 * r * cos(w)
  let b2 = r * r
  let y1 = prev~(^y)
  let y2 = prev~(y1)
  let y  = ((1.0 - r) * x) + (b1 * y1) - (b2 * y2)
  y
}
";

#[test]
fn a_delay_init_of_a_type_decided_later_is_rounded_once() {
    // R-20: `^y` has its type from a later statement, so the initial value is
    // evaluated before its type is known, and rounded once when it is lowered
    // (F64 then F32 would give 1.0).
    let m = core(
        "pub flow f(x: F32 at sample) -> F32 at sample {\n  let p = prev~(^y, -1.0000000596046447753906250001)\n  let y = x + p\n  y\n}\n",
    );
    let d = dump(&m);
    assert!(d.contains("1.0000001:F32"), "{d}");
}

#[test]
fn a_constant_let_is_shared_by_all_reading_phases() {
    // R-488 (§11.3): init and ctl read l0; tick reads b through l1.
    let m = core(
        "const K: I32 = 2\npub flow f(x: I32 at sample, p: I32 at block, c: I32 at init) -> I32 at sample {\n  let l0 = K\n  let l1 = l0\n  let b = l1 * l1\n  let t = c * l0\n  let q = p * l0\n  x + b + t + q\n}\n",
    );
    let d = dump(&m);
    let (init, ctl, tick) = (pos(&d, "fn t.f.init("), pos(&d, "rt fn t.f.__ctl("), pos(&d, "rt fn t.f.__tick("));
    let end = |at: usize| at + d[at..].find("\n}\n").unwrap();
    for (at, k) in [(init, 0), (ctl, 0), (tick, 2)] {
        let body = &d[at..end(at)];
        assert!(body.contains(&format!("const t.f.__k{k}")), "{body}");
        for local in ["l0", "l1", "b"] {
            assert!(!body.contains(&format!("let {local}:")), "{body}");
        }
    }
}

#[test]
fn resonator_lowers_to_the_five_functions() {
    let mut m = core(RESONATOR);
    let d = dump(&m);
    // State fields (S-05): _sample_rate, the Ctl lets read at Sig, the prev
    // nodes, the hoisted `1.0 - r` of `y` (§11.3, §12.4: `r` is read at Ctl
    // only), _poisoned.
    assert!(
        d.contains("type t.resonator.State = struct { _sample_rate: F32, b1: F32, b2: F32, y1: F32, y2: F32, y._hoist_0: F32, _poisoned: Bool, _initialized: Bool }"),
        "{d}"
    );
    // ctl: Ctl lets in order, state ones stored; `r` and `w` are plain
    // locals; the hoisted field last (S-1159).
    let ctl = pos(&d, "rt fn t.resonator.__ctl(");
    let tick = pos(&d, "rt fn t.resonator.__tick(inout s: t.resonator.State, x: F32) -> F32 {");
    assert!(ctl < tick);
    assert!(d[ctl..tick].contains("s.1 = b1\n"), "{d}");
    assert!(d[ctl..tick].contains("let w: F32 ="), "{d}");
    assert!(!d[ctl..tick].contains("= w\n") && !d[ctl..tick].contains("= r\n"), "{d}");
    assert!(d[ctl..tick].contains("s.5 = (1.0:F32 - r)\n}"), "{d}");
    // tick reads the field.
    assert!(d[tick..].contains("let y: F32 = (((s.5 * x) + "), "{d}");
    // tick: prev reads first, the output is materialised, then the stores in node order.
    let read_y1 = pos(&d, "= s.3\n");
    let read_y2 = pos(&d, "= s.4\n");
    let out = pos(&d, "let __out: F32 = y\n");
    let store_y1 = pos(&d, "  s.3 = y\n");
    let store_y2 = pos(&d, "  s.4 = y1");
    assert!(read_y1 < read_y2 && read_y2 < out && out < store_y1 && store_y1 < store_y2, "{d}");
    // init / reset / process / process_inplace / render exist with the §11.6 shapes.
    assert!(
        d.contains("fn t.resonator.init(cfg: t.resonator.Config, sample_rate: F32) -> t.resonator.State sret s {"),
        "{d}"
    );
    assert!(d.contains("rt fn t.resonator.reset(inout s: t.resonator.State) -> () {\n  s.3 = 0.0:F32\n  s.4 = 0.0:F32\n  s.6 = false\n}"), "{d}");
    assert!(d.contains("rt fn t.resonator.process_inplace("), "{d}");
    assert!(d.contains("t.resonator.process(inout s, params, output, inout output)"), "{d}");
    assert!(d.contains("-> t.resonator.Rendered sret {"), "{d}");
    // Layout (T3-6): 6 × F32 + Bool, padded to the F32 alignment.
    crate::target::place_module(&mut m, &Default::default());
    let f = &m.flows[0].fns;
    let t = m.fn_(f.init).ret;
    assert_eq!(crate::size_align(&m, t), (28, 4));
    assert!(m.bulk_of(t).is_none());
    assert_eq!(
        m.layouts().field_layouts(&m, f.state, false).iter().map(|x| x.name.as_str()).collect::<Vec<_>>(),
        ["_sample_rate", "b1", "b2", "y1", "y2", "y._hoist_0", "_poisoned", "_initialized"]
    );
    assert!(!d.contains("const t.resonator.SIZE:"), "{d}");
}

#[test]
fn process_reads_all_inputs_then_writes_all_outputs() {
    let d = text(RESONATOR);
    let process = pos(&d, "rt fn t.resonator.process(");
    let p = &d[process..];
    let len = pos(p, "let len: U32 = len(input");
    let check = pos(p, "if (len(output) != len) {\n    panic(\"span lengths differ\")");
    let ctl = pos(p, "t.resonator.__ctl(inout s, params)");
    let read = pos(p, "[known i]\n");
    let tick = pos(p, "t.resonator.__tick(inout s, x");
    let write = pos(p, "output[known i] = v");
    assert!(len < check && check < ctl && ctl < read && read < tick && tick < write, "{p}");
}

#[test]
fn delay_ring_buffer_order() {
    // Both fill with zero (§11.4). Only the written value has a constant.
    for (call, init) in [("delay~(x, 4)", "0.0:F32"), ("delay~(x, 4, 0.0)", "const t.dl.__k0")] {
        delay_ring_buffer_order_of(call, init);
    }
}

fn delay_ring_buffer_order_of(call: &str, init: &str) {
    let d = text(&format!("pub flow dl(x: F32 at sample) -> F32 at sample {{\n  let y = {call}\n  y\n}}\n"));
    assert!(
        d.contains("type t.dl.State = struct { y.buf: [F32; 4], y.w: U32, _poisoned: Bool, _initialized: Bool }"),
        "{d}"
    );
    // init: buffer filled with init, w = 0.
    if init.starts_with("const") {
        assert!(d.contains("const t.dl.__k0: F32 = 0.0:F32"), "{d}");
    }
    assert_eq!(d.matches(&format!("s.0 = [{init}; 4]\n  s.1 = 0:U32")).count(), 2, "{d}");
    // tick: output = buf[w], then (at the end) buf[w] = e, w = (w + 1) % N;
    // `w` is below N (V-26), so its index is known in range (§9.2).
    let read = pos(&d, "= s.0[known s.1]\n");
    let store = pos(&d, "s.0[known s.1] = x\n");
    let advance = pos(&d, "s.1 = ((s.1 + 1:U32) % 4:U32)\n");
    assert!(read < store && store < advance, "{d}");
}

#[test]
fn vdelay_formula_order() {
    let d = text(
        "pub flow ec(x: F32 at sample, fb: F32 at block, t: F32 at block) -> F32 at sample {\n  let d = t * 100.0\n  let y = x + (fb * vdelay~(^y, d, 8))\n  y\n}\n",
    );
    assert!(d.contains("y.vdelay_0.buf: [F32; 9], y.vdelay_0.w: U32"), "{d}");
    let tick = pos(&d, "rt fn t.ec.__tick(");
    let t = &d[tick..];
    let mut last = 0;
    for name in [
        "y.vdelay_0.d",
        "y.vdelay_0.dc",
        "y.vdelay_0.k",
        "y.vdelay_0.f",
        "y.vdelay_0.wlk",
        "y.vdelay_0.a",
        "y.vdelay_0.b",
    ] {
        let p = pos(t, &format!("let {name}: "));
        assert!(p > last, "{name} out of order in:\n{t}");
        last = p;
    }
    // dc clamps to [1, MAX] with NaN -> 1.0; k = trunc; f = dc - k; a and b read the ring.
    assert!(t.contains("if (y.vdelay_0.d >= 1.0:F32) {"), "{t}");
    assert!(t.contains("if (y.vdelay_0.d <= 8.0:F32) {"), "{t}");
    assert!(t.contains("trunc.F32.U32(y.vdelay_0.dc)"), "{t}");
    assert!(t.contains("(y.vdelay_0.dc - round.U32.F32(y.vdelay_0.k))"), "{t}");
    assert!(t.contains("(y.vdelay_0.wlk % 9:U32)"), "{t}");
    assert!(t.contains("((y.vdelay_0.wlk - 1:U32) % 9:U32)"), "{t}");
    assert!(t.contains("(((1.0:F32 - y.vdelay_0.f) * y.vdelay_0.a) + (y.vdelay_0.f * y.vdelay_0.b))"), "{t}");
    // The store and advance come after the output is materialised.
    let out = pos(t, "let __out");
    let store = pos(t, "] = y\n");
    let advance = pos(t, "% 9:U32)\n  __out\n}");
    assert!(out < store && store < advance, "{t}");
}

#[test]
fn echo_bulk_layout() {
    let src = "const MAX_ECHO: U32 = 96000\n\npub flow echo(x: F32 at sample, time: F32 at block, feedback: F32 at block) -> F32 at sample {\n  let d = time * sample_rate()\n  let y = x + (feedback * vdelay~(^y, d, MAX_ECHO))\n  y\n}\n";
    let mut m = core(src);
    let original = m.clone();
    let (_, pkg, a) = checked(src);
    m.flows[0].states[0].1[3].bulk = true;
    let mut target = crate::target::Target { bulk: true, ..Default::default() };
    crate::target::lay_out(&mut m, &target, &a.defs, &pkg, &mut Vec::new());
    crate::verify::target(&m).unwrap();
    let state = m.flows[0].fns.state;
    let t = m.fn_(m.flows[0].fns.init).ret;
    let b = m.bulk_of(t).unwrap();
    assert_eq!(crate::size_align(&m, b.ty).0, 384004);
    let fields = m.layouts().field_layouts(&m, b.id, true);
    assert_eq!(fields.iter().map(|x| x.name.as_str()).collect::<Vec<_>>(), ["y.vdelay_0.buf"]);
    let fields = m.layouts().field_layouts(&m, state, false);
    assert_eq!(
        fields.iter().map(|x| (x.name.as_str(), x.offset)).collect::<Vec<_>>(),
        [
            ("_bulk", 0),
            ("_sample_rate", 8),
            ("feedback", 12),
            ("d", 16),
            ("y.vdelay_0.w", 20),
            ("_poisoned", 24),
            ("_initialized", 25)
        ]
    );
    assert_eq!(crate::size_align(&m, t), (32, 8));
    assert!(!dump(&m).contains("const t.echo.BULK_SIZE:"));
    // A second placement replaces the first.
    target.ptr = 4;
    crate::target::place_module(&mut m, &target);
    let fields = m.layouts().field_layouts(&m, state, false);
    let fast: Vec<_> = fields.iter().map(|x| (x.name.as_str(), x.offset)).collect();
    assert_eq!(fast[..3], [("_bulk", 0), ("_sample_rate", 4), ("feedback", 8)]);
    assert_eq!(crate::size_align(&m, t), (24, 4));
    assert_eq!(crate::size_align(&m, m.bulk_of(t).unwrap().ty).0, 384004);
    // Without the split everything is fast.
    let mut m = original;
    crate::target::place_module(&mut m, &Default::default());
    assert_eq!(crate::size_align(&m, t).0, 384024);
    assert!(m.bulk_of(t).is_none());
}

#[test]
fn sub_instances_are_wired_per_phase() {
    let src = "pub flow saw(f0: F32 at block) -> F32 at sample {\n  let phase = prev~(^phase) + (f0 / sample_rate())\n  phase\n}\n\npub flow smooth(x: F32 at block, time: F32 at init) -> F32 at sample {\n  let a = 1.0 / (time * sample_rate())\n  let y = x + (a * (prev~(^y) - x))\n  y\n}\n\npub flow voice(f0: F32 at block, gain: F32 at block) -> F32 at sample {\n  let src = saw~(f0)\n  src * smooth~(gain, 0.01)\n}\n";
    let d = text(src);
    assert!(
        d.contains("type t.voice.State = struct { src: t.saw.State, _out.smooth_0: t.smooth.State, _poisoned: Bool, _initialized: Bool }"),
        "{d}"
    );
    // init: sub inits with Config from the Init args; ctl: sub ctls with Params from the Ctl args; tick: sub ticks.
    // The borrowed `Config` and `Params` go to a `let` each (N6).
    assert!(d.contains("t.saw.Config = t.saw.Config {}\n  s.0 = t.saw.init(__t@6, sample_rate)"), "{d}");
    let config = "t.smooth.Config = t.smooth.Config { time: 0.01:F32 }\n  s.1 = t.smooth.init(__t@7, sample_rate)";
    assert!(d.contains(config), "{d}");
    assert!(d.contains("t.saw.Params = t.saw.Params { f0: p.0 }\n  t.saw.__ctl(inout s.0, __t@5)"), "{d}");
    assert!(d.contains("t.smooth.Params = t.smooth.Params { x: p.1 }\n  t.smooth.__ctl(inout s.1, __t@6)"), "{d}");
    assert!(d.contains("= t.saw.__tick(inout s.0)"), "{d}");
    assert!(d.contains("= t.smooth.__tick(inout s.1)"), "{d}");
    assert!(d.contains("t.saw.reset(inout s.0)\n  t.smooth.reset(inout s.1)"), "{d}");
    // The sub states store the inputs they read at Sig, the Init let and
    // the hoisted `f0 / sample_rate()` (§11.3: `f0` is read at Ctl only).
    assert!(
        d.contains(
            "type t.saw.State = struct { _sample_rate: F32, phase.prev_0: F32, phase._hoist_0: F32, _poisoned: Bool, _initialized: Bool }"
        ),
        "{d}"
    );
    assert!(
        d.contains(
            "type t.smooth.State = struct { x: F32, a: F32, y.prev_0: F32, _poisoned: Bool, _initialized: Bool }"
        ),
        "{d}"
    );
    // No Sig inputs: `process_inplace` is not generated, `render` takes `frames`.
    assert!(!d.contains("t.voice.process_inplace"), "{d}");
    assert!(d.contains("frames: U32, sample_rate: F32) -> t.voice.Rendered sret"), "{d}");
}

#[test]
fn par_replicates_state_and_loops() {
    let src = "use std.math.{sum}\n\nconst N: U32 = 4\n\npub flow saw(f0: F32 at block) -> F32 at sample {\n  let phase = prev~(^phase) + (f0 / sample_rate())\n  phase\n}\n\npub flow uni(f0: F32 at block) -> F32 at sample {\n  let saws = par~ i in 0..<N {\n    saw~(f0 * (1.0 + (F32.round_from(i) * 0.01)))\n  }\n  sum(saws)\n}\n";
    let d = text(src);
    assert!(
        d.contains("type t.uni.State = struct { saws: [t.uni.saws.__State; 4], _poisoned: Bool, _initialized: Bool }"),
        "{d}"
    );
    // The part at `init` of the argument is hoisted in each replica (S-1140),
    // in the one loop of the body, before the `init` of the call (S-1233).
    assert!(d.contains("type t.uni.saws.__State = struct { saw_0: t.saw.State, _hoist_0: F32 }"), "{d}");
    let field = "for i in 0:U32..4:U32 {\n    s.0[known i].1 = (1.0:F32 + (round.U32.F32(i) * 0.01:F32))\n";
    // The borrowed `Config` and `Params` go to a `let` each (N6).
    let init = "    let __t: t.saw.Config = t.saw.Config {}\n    s.0[known i].0 = t.saw.init(__t, sample_rate)";
    assert!(d.contains(&format!("{field}{init}")), "{d}");
    let params = "let __t: t.saw.Params = t.saw.Params { f0: (p.0 * s.0[known i].1) }\n    t.saw.__ctl(inout s.0[known i].0, __t)";
    assert!(d.contains(params), "{d}");
    assert!(d.contains("= t.saw.__tick(inout s.0[known __i].0)"), "{d}");
    assert!(d.contains("t.saw.reset(inout s.0[known i].0)"), "{d}");
    assert!(d.contains("std.math.sum__F32__4("), "{d}");
}

#[test]
fn planar_and_struct_outputs() {
    let src = "pub struct Stereo {\n  l: F32,\n  r: F32,\n}\n\npub flow pan(x: F32 at sample, p: F32 at block) -> Stereo at sample {\n  Stereo { l: x * (1.0 - p), r: x * p }\n}\n\npub flow dup(x: [F32; 2] at sample) -> [F32; 2] at sample {\n  x\n}\n";
    let d = text(src);
    assert!(d.contains("inout output: t.pan.Out) -> () {"), "{d}");
    assert!(d.contains("output.0[known i] = v.0\n    output.1[known i] = v.1"), "{d}");
    assert!(d.contains("input: [Span[F32]; 2], inout output: [Span[F32]; 2]) -> () {"), "{d}");
    // R-22: every channel of every span is compared with the first, before `ctl`.
    assert!(
        d.contains("[known 1:U32]) != len) {\n    panic(\"span lengths differ\")\n  }\n  if (len(output[known 0:U32]) != len) {"),
        "{d}"
    );
    assert!(
        d.contains("if (len(output[known 1:U32]) != len) {\n    panic(\"span lengths differ\")\n  }\n  t.dup.__ctl("),
        "{d}"
    );
    assert!(d.contains("[known 0:U32][known i], input"), "{d}");
    assert!(d.contains("[known 1:U32][known i]]\n"), "{d}");
    assert!(
        d.contains("output[known 0:U32][known i] = v[known 0:U32]\n    output[known 1:U32][known i] = v[known 1:U32]"),
        "{d}"
    );
    assert!(d.contains("t.pan.Rendered { l: move l, r: move r }"), "{d}");
}

#[test]
fn params_default_from_param_attributes() {
    let src = "pub flow g(x: F32 at sample, @param(min: 0.0, max: 1.0, default: 0.5) k: F32 at block) -> F32 at sample {\n  x * k\n}\n";
    let d = text(src);
    let body = "t.g.Params { k: const t.g.__param_k_default }";
    assert!(d.contains(&format!("fn t.g.__params_default() -> t.g.Params sret {{\n  {body}\n}}")), "{d}");
}

// ------------------------------------------------- W2-13: reachability

const REACH_SRC: &str = "use std.array

fn leaf(n: U32) -> U32 {
  n + 1
}

fn mid(n: U32) -> U32 {
  leaf(n) + 1
}

fn looped(n: U32) -> U32 {
  if n == 0 {
    return 0
  }
  looped(n - 1)
}

fn in_closure(i: U32) -> U32 {
  i * 2
}

fn table() -> [U32; 3] {
  array.from_fn(fn(i) {
    in_closure(i)
  })
}

fn for_const(n: U32) -> U32 {
  n
}

const LOW: U32 = for_const(4)
const MIDDLE: U32 = LOW + 1
const HIGH: U32 = MIDDLE + 1

fn only_unreached() -> U32 {
  2
}

fn unreached() -> U32 {
  only_unreached()
}

const UNREAD: U32 = unreached()

fn reads_unread() -> U32 {
  UNREAD
}

pub fn root(n: U32) -> U32 {
  let t = table()
  mid(n) + looped(n) + t[0] + HIGH
}
";

/// The names of the functions and of the `const`s that the functions `roots` reach, sorted.
fn reached_names(m: &Module, roots: &[&str]) -> (Vec<String>, Vec<String>) {
    let ids: Vec<FnId> = roots
        .iter()
        .map(|r| FnId(m.fns.iter().position(|f| f.name == format!("t.{r}")).unwrap_or_else(|| panic!("{r}")) as u32))
        .collect();
    let r = crate::reach(m, &ids);
    let mut fns: Vec<String> = r.fns.iter().map(|f| m.fn_(*f).name.clone()).collect();
    let mut consts: Vec<String> = r.consts.iter().map(|c| m.const_(*c).name.clone()).collect();
    fns.sort();
    consts.sort();
    (fns, consts)
}

/// Spec §15.2, S-242: from the root, the reach follows a chain of calls, a call to itself (once),
/// the call in an anonymous function given to `array.from_fn` (expanded in place), and the chain
/// of `const`s a function reads with the call in the last initializer; it takes no function and no
/// `const` that nothing reached calls or reads.
#[test]
fn reach_follows_calls_closures_and_const_chains_only_from_the_roots() {
    let m = core(REACH_SRC);
    let (fns, consts) = reached_names(&m, &["root"]);
    let mut want: Vec<String> = ["root", "mid", "leaf", "looped", "table", "in_closure", "for_const"]
        .iter()
        .map(|n| format!("t.{n}"))
        .collect();
    want.sort();
    assert_eq!(fns, want);
    assert_eq!(consts, ["t.HIGH", "t.LOW", "t.MIDDLE"]);

    // A root that reads the `const` nothing else reads: its initializer and the calls in it.
    let (fns, consts) = reached_names(&m, &["reads_unread"]);
    assert_eq!(fns, ["t.only_unreached", "t.reads_unread", "t.unreached"]);
    assert_eq!(consts, ["t.UNREAD"]);

    // No root: nothing.
    assert_eq!(crate::reach(&m, &[]), crate::Reach::default());
}

/// X9-36: a panic of Core says whether a failed `assert` raised it; the
/// message cannot.
#[test]
fn a_panic_holds_its_origin() {
    let m = core("pub fn f(o: Option[I32], x: I32) -> I32 {\n  assert x == 0\n  o.unwrap()\n}\n");
    let mut got = Vec::new();
    for f in &m.fns {
        let Some(body) = &f.body else { continue };
        crate::walk::walk_block(body, &mut |e| {
            if let ExprKind::Panic { msg, origin, .. } = &e.kind {
                got.push((m.messages[msg.0 as usize].clone(), *origin));
            }
        });
    }
    got.sort_by(|a, b| a.0.cmp(&b.0));
    assert_eq!(
        got,
        [
            ("assert x == 0".to_string(), PanicOrigin::Assert),
            ("called `unwrap()` on `None`".to_string(), PanicOrigin::Panic)
        ]
    );
}

/// A failed `assert` of a comparison of operands with `Show` holds the two
/// values (§18.1, S-1261): an operand without an effect read again, both in
/// temporaries, in order, when the right has one; none of `()`.
/// A constant also binds an operand with an effect (S-1263).
#[test]
fn a_shown_assert_holds_its_values_and_binds_an_effect_in_order() {
    let m = core(
        "pub fn next(inout n: I32) -> I32 {\n  n = n + 1\n  n\n}\n\
         pub fn one() -> I32 {\n  1\n}\n\
         pub const K: I32 = {\n  assert one() == 1\n  2\n}\n\
         pub fn f(x: I32, o: Option[I32]) -> I32 {\n  assert (x * 2 == 1)\n  assert o != None\n  var y = x\n  \
         assert y == next(inout y)\n  assert () == ()\n  K\n}\n",
    );
    let f = m.fns.iter().find(|f| f.name.ends_with(".f")).expect("f");
    let text = crate::dump::dump_item(&m, &f.name);
    for want in [
        "panic(\"assert (x * 2 == 1)\"; (x * 2:I32), 1:I32)",
        "panic(\"assert o != None\"; o, std.core.Option__I32.None)",
        "panic(\"assert y == next(inout y)\"; __shown@",
        "panic(\"assert () == ()\")",
    ] {
        assert!(text.contains(want), "no {want:?} in\n{text}");
    }
    let (left, right) = (text.find("let __shown").expect("a temporary"), text.find("next(inout").expect("the call"));
    assert!(left < right, "the left is bound before the call:\n{text}");
    let k = m.consts.iter().find(|c| c.name.ends_with(".K")).expect("K");
    let mut panics = Vec::new();
    let Some(ConstInit::Fn(g)) = k.init() else { panic!("missing initializer") };
    crate::walk::walk_block(m.fn_(*g).body.as_ref().unwrap(), &mut |e| {
        if let ExprKind::Panic { shown, .. } = &e.kind {
            panics.push(shown.len());
        }
    });
    assert_eq!(panics, [2], "{}", dump(&m));
}

/// The `shown` of the `assert` of `x == 1` in the one function of `m`.
fn shown_of(m: &mut Module) -> &mut Vec<Expr> {
    let body = m.fns.iter_mut().find_map(|f| f.body.as_mut()).expect("a body");
    let Some(StmtKind::If(_, then, _)) = body.stmts.iter_mut().map(|s| &mut s.kind).next() else { panic!("no if") };
    let Some(StmtKind::Expr(Expr { kind: ExprKind::Panic { shown, .. }, .. })) =
        then.stmts.first_mut().map(|s| &mut s.kind)
    else {
        panic!("no panic")
    };
    shown
}

/// The values of a `Panic` are its children (V-01, R-439): `verify` checks
/// them, so a read of a local out of range there is an error, and the walk
/// meets them, after the comparison (`x` twice).
#[test]
fn the_values_of_a_panic_are_checked_and_walked() {
    let mut m = core("pub fn f(x: I32) {\n  assert x == 1\n}\n");
    let reads = |m: &Module| {
        let mut n = 0;
        crate::walk::walk_block(m.fns.iter().find_map(|f| f.body.as_ref()).expect("a body"), &mut |e| {
            n += usize::from(matches!(e.kind, ExprKind::Local(_)));
        });
        n
    };
    assert_eq!(shown_of(&mut m).len(), 2, "{}", dump(&m));
    assert_eq!(reads(&m), 2, "{}", dump(&m));
    shown_of(&mut m)[0].kind = ExprKind::Local(LocalId(999));
    assert!(verify(&m).is_err(), "{}", dump(&m));
}

// ---------------------------------------------------------------- limits

/// Lowering `src` with the limit of the instances at `limit`, on a stack of
/// the command's size: a growing call goes 256 levels (S-290).
fn lower_at(src: &str, limit: u32) -> (SourceMap, Result<Module, crate::LowerFailure>) {
    let src = src.to_string();
    onsa_diag::stack::run(move || {
        let (sources, pkg, a) = checked(&src);
        let opts = crate::LowerOptions { instance_limit: limit, ..Default::default() };
        let lowered = crate::lower_with(&pkg, &a, &opts);
        (sources, lowered)
    })
}

/// The one diagnostic of a limit: anything else is a failure of the test.
fn the_one_limit(src: &str, limit: u32) -> onsa_diag::Diagnostic {
    match lower_at(src, limit) {
        (_, Err(crate::LowerFailure::Diagnostics(d))) if d.len() == 1 => d.into_iter().next().unwrap(),
        (s, Err(f)) => panic!("not one diagnostic:\n{}", failure_text(&s, &f)),
        (_, Ok(_)) => panic!("expected a limit:\n{src}"),
    }
}

/// The instances of `src`: the least limit it lowers at, one below it being E0423.
fn instances_of(src: &str) -> u32 {
    let n = (1..200).find(|&n| lower_at(src, n).1.is_ok()).expect("lowers at some limit");
    assert_eq!(the_one_limit(src, n - 1).code, onsa_diag::Code::E0423, "{src}");
    n
}

fn text_at(src: &str, span: onsa_diag::Span) -> &str {
    &src[span.start as usize..span.end as usize]
}

const ID: &str = "fn id[T](x: T) -> T {\n  x\n}\npub fn go() -> I32 {\n  id(1)\n}\n";

#[test]
fn the_instances_are_the_pairs_of_item_and_arguments() {
    assert_eq!(instances_of(ID), 2, "`go` and `id[I32]`");
    for (more, what, added) in [
        ("pub fn two() -> F32 {\n  id(1.0)\n}\n", "a new argument: the function and `id[F32]`", 2),
        ("pub fn again() -> I32 {\n  id(2)\n}\n", "the same arguments: the function only", 1),
        ("pub struct P[T] {\n  x: T,\n}\npub fn p(a: P[I32]) -> I32 {\n  a.x\n}\n", "a struct", 2),
        ("pub enum E[T] {\n  A(T),\n  B,\n}\npub fn e(a: E[I32]) -> I32 {\n  1\n}\n", "an enum", 2),
        ("test \"t\" {\n  assert(1 == 1)\n}\n", "a test", 1),
        ("pub struct S {\n  v: I32,\n}\nimpl S {\n  const K: I32 = 1\n}\n", "the constant of an `impl`", 1),
        ("pub struct D {\n  v: I32 = 1,\n}\n", "a default", 1),
    ] {
        assert_eq!(instances_of(&format!("{ID}{more}")), 2 + added, "{what}");
    }
}

#[test]
fn what_is_generated_and_a_constant_of_a_module_are_not_counted() {
    let eq = "pub fn eq(a: (I32, I32), b: (I32, I32)) -> Bool {\n  a == b\n}\n";
    let flow = "pub flow one(x: F32 at sample) -> F32 at sample {\n  x\n}\n";
    let derived =
        "pub struct D: Default {\n  v: I32,\n}\npub fn d(a: D) -> I32 {\n  1\n}\npub fn m() -> D {\n  D.default()\n}\n";
    for (more, what, added) in [
        ("const K: I32 = 1\n", "a constant of a module", 0),
        (eq, "the function, not its `__eq`", 1),
        // `one` has no `Config` and no `Params` (§11.6, S-112).
        (flow, "the two structs of a flow, not its functions", 2),
        // The default of the field of `I32` is a literal of Core, no call (§6.3).
        (derived, "`D`, `d` and `m`, not the `default` of the derive", 3),
    ] {
        assert_eq!(instances_of(&format!("{ID}{more}")), 2 + added, "{what}");
    }
}

/// §18.1: the limit is the one diagnostic, whatever lowering found before it.
#[test]
fn e0423_is_alone_and_names_the_item_with_the_most_instances() {
    let many = format!("{ID}pub fn f() -> F32 {{\n  id(1.0)\n}}\npub fn b() -> Bool {{\n  id(true)\n}}\n");
    let d = the_one_limit(&many, 5);
    assert_eq!(d.code, onsa_diag::Code::E0423);
    assert!(d.message.contains("more than 5 instances"), "{}", d.message);
    assert!(d.notes.iter().any(|n| n.message.contains(".id` has the most instances: 2")), "{:?}", d.notes);
    let unsupported = "pub fn s(f: fn(I32) -> I32) -> I32 {\n  f.(1)\n}\n";
    assert_eq!(the_one_limit(&format!("{unsupported}{ID}"), 1).code, onsa_diag::Code::E0423);
}

const GROW: &str = "fn g[T: Copy](x: T, n: U32) -> U32 {\n  if n == 0 {\n    return 0\n  }\n  g(Some(x), n - 1)\n}\n";

#[test]
fn e0422_of_an_instance_is_short_and_shows_at_most_three_places_of_the_path() {
    let root = "pub fn go() -> U32 {\n  g(1, 3)\n}\n";
    let d = the_one_limit(&format!("{GROW}{root}"), u32::MAX);
    assert_eq!(d.code, onsa_diag::Code::E0422);
    assert_eq!(d.message, "the type is deeper than 256 levels (§4.4)");
    assert_eq!(d.notes.iter().filter(|n| n.span.is_some()).count(), 1, "the root's: the call that recurs is the place");
    let hops: String = (0..6)
        .map(|k| format!("fn a{k}[T: Copy](x: T, n: U32) -> U32 {{\n  a{}(Some(x), n - 1)\n}}\n", (k + 1) % 6))
        .collect();
    let d = the_one_limit(&format!("{hops}pub fn go() -> U32 {{\n  a0(1, 3)\n}}\n"), u32::MAX);
    assert_eq!(d.notes.iter().filter(|n| n.span.is_some()).count(), 3, "{:?}", d.notes);
}

#[test]
fn over_the_limits_in_a_declaration_is_at_the_type_of_the_innermost_field() {
    let use_it = "pub fn u(r: R[I32]) -> U32 {\n  0\n}\n";
    for (decl, at) in [
        ("pub struct R[T] {\n  t: T,\n  a: fn(R[(T, T)]) -> I32,\n}\n", "fn(R[(T, T)]) -> I32"),
        ("pub enum R[T] {\n  A(I32, fn(R[(T, T)]) -> I32),\n  B(T),\n}\n", "fn(R[(T, T)]) -> I32"),
        (
            "pub struct R[T] {\n  v: V[T],\n}\npub struct V[T] {\n  w: fn(R[(T, T)]) -> I32,\n}\n",
            "fn(R[(T, T)]) -> I32",
        ),
    ] {
        let src = format!("{decl}{use_it}");
        let d = the_one_limit(&src, u32::MAX);
        assert_eq!(d.code, onsa_diag::Code::E0422, "{decl}");
        assert_eq!(text_at(&src, d.span), at, "{decl}");
    }
}

/// §4.4: the tuple is one plus its names, each array adds a form and a length.
/// Only the field of the instance puts the arrays around the tuple.
#[test]
fn nested_arrays_of_an_instance_at_size_4096_and_4097() {
    let source = |names| {
        let wide = vec!["U8"; names].join(", ");
        format!("pub struct A[T] {{\n  xs: [[T; 1]; 1],\n}}\npub fn f(a: A[({wide})]) -> U32 {{\n  0\n}}\n")
    };
    core(&source(4091));
    let src = source(4092);
    let d = the_one_limit(&src, u32::MAX);
    assert_eq!(d.code, onsa_diag::Code::E0422);
    assert_eq!(text_at(&src, d.span), "[[T; 1]; 1]");
}

/// The measure of a function type counts its result (§4.4): `T` of `Pair` is
/// a function type of a result of about 2100, and `(T, T)` is over the size.
#[test]
fn the_measure_of_a_function_type_at_a_type_parameter_counts_its_result() {
    let wide = vec!["U8"; 2100].join(", ");
    let src =
        format!("pub struct Pair[T] {{\n  a: (T, T),\n}}\npub fn u(p: Pair[fn() -> ({wide})]) -> U32 {{\n  0\n}}\n");
    let d = the_one_limit(&src, u32::MAX);
    assert_eq!(d.code, onsa_diag::Code::E0422, "{}", d.message);
    assert_eq!(text_at(&src, d.span), "(T, T)");
}

/// A `FixedStr` literal in a body is of the size of its text, not of its
/// capacity (§4.2, S-614): `[0; N]` with the bytes of the text written in it.
#[test]
fn a_fixed_str_literal_is_of_the_size_of_its_text() {
    let src = "use std.text.FixedStr\npub fn f() -> U32 {\n  let a: FixedStr[1000000] = \"ab\"\n  a.len()\n}\n";
    let t = text(src);
    assert!(t.len() < 2000, "{t}");
    assert!(t.contains("[0:U8; 1000000]") && t.contains("= 98:U8"), "{t}");
}

/// A flow with a port of a derived clock runs as an instance only (§11.9,
/// the review's M3 of W7-16): its Core has no `process`, `process_inplace`
/// and `render`; its output at `sample / 4` is that of its `tick_4`, whose
/// parameter is its input, and its `tick` gives nothing. Its caller has them.
#[test]
fn a_flow_with_a_port_at_sample_over_n_has_no_process() {
    let m = core(
        "flow sl(x: F32 at (sample / 4)) -> F32 at (sample / 4) {\n  prev~(x) * 2.0\n}\n\
         pub flow k(p: F32 at block) -> F32 at sample {\n  sl~(p at (sample / 4)) at sample\n}\n",
    );
    let fl = |name: &str| m.flows.iter().find(|f| f.name.ends_with(name)).expect("the flow");
    let sl = &fl(".sl").fns;
    assert_eq!((sl.process, sl.process_inplace, sl.render), (None, None, None));
    assert!(!m.fns.iter().any(|f| f.name.ends_with("sl.process") || f.name.ends_with("sl.render")), "{}", dump(&m));
    let tick4 = m.fn_(sl.stages[0].1);
    assert_eq!((tick4.params.len(), &tick4.ret), (2, &Types::float(FloatKind::F32)));
    assert_eq!(m.fn_(sl.tick).ret, Types::UNIT);
    assert!(fl(".k").fns.process.is_some() && fl(".k").fns.render.is_some());
}

/// The time (§11.4, S-1129 (1), W7-16 U5b2): the stages of a flow that
/// reads `sample_tick()`, or whose callee does, take it after the state;
/// `process` passes the counter of the phase, a caller its own; a flow
/// that does not read it takes none.
#[test]
fn the_time_is_a_parameter_of_the_stages_of_a_flow_that_reads_it() {
    let m = core(
        "flow tk(x: F32 at sample) -> U32 at sample {\n  sample_tick()\n}\n\
         pub flow top(x: F32 at sample) -> F32 at sample {\n  x + F32.round_from(tk~(x))\n}\n\
         pub flow plain(x: F32 at sample) -> F32 at sample {\n  x\n}\n",
    );
    let fl = |name: &str| m.flows.iter().find(|f| f.name.ends_with(name)).expect("the flow");
    let params = |name: &str| {
        let tys = m.fn_(fl(name).fns.tick).params.iter().map(|p| m.tys.kind(p.ty).clone());
        tys.collect::<Vec<_>>()
    };
    let st = |name: &str| TyKind::Struct(fl(name).fns.state);
    let (f32, u32) = (TyKind::Float(FloatKind::F32), TyKind::Int(IntKind::U32));
    assert_eq!(params(".tk"), [st(".tk"), u32.clone(), f32.clone()]);
    assert_eq!(params(".top"), [st(".top"), u32, f32.clone()]);
    assert_eq!(params(".plain"), [st(".plain"), f32]);
}

/// The counter of the phase of a flow whose output is at `sample / 4`
/// advances at the end of its `tick` alone (§11.4, §11.9, W7-16 U5b2):
/// `tick_4` makes the output and leaves it; and `sample_tick()` of a child
/// reads the time its function takes (`t`), not the `_tick` of its state,
/// which a caller passes on (S-1129 (1); at a frame 0 of the two they are
/// equal, so the values of a case cannot tell them apart).
#[test]
fn the_counter_advances_in_tick_alone_and_sample_tick_reads_the_time_passed() {
    let m = core(
        "flow so(p: F32 at block) -> F32 at (sample / 4) {\n  prev~(p at (sample / 4))\n}\n\
         flow tk(x: F32 at sample) -> U32 at sample {\n  sample_tick()\n}\n\
         pub flow top(p: F32 at block, x: F32 at sample) -> F32 at sample {\n  (so~(p) at sample) + F32.round_from(tk~(x))\n}\n",
    );
    let text = |end: &str| {
        let f = m.fns.iter().find(|f| f.name.ends_with(end)).unwrap_or_else(|| panic!("no {end}\n{}", dump(&m)));
        crate::dump::dump_item(&m, &f.name)
    };
    assert!(text(".so.__tick").contains("+% 1:U32"), "{}", text(".so.__tick"));
    assert!(!text(".so.__tick_4").contains("+% 1:U32"), "{}", text(".so.__tick_4"));
    let tick = m.fns.iter().find(|f| f.name.ends_with(".tk.__tick")).expect("tk.__tick");
    let t = tick.params[1].local;
    let reads_t = |s: &Stmt| matches!(&s.kind, StmtKind::Let(_, e) if matches!(e.kind, ExprKind::Local(l) if l == t));
    assert!(tick.body.as_ref().expect("a body").stmts.iter().any(reads_t), "{}", text(".tk.__tick"));
    let top = m.fns.iter().find(|f| f.name.ends_with(".top.__tick")).expect("top.__tick");
    let passed = |e: &Expr| matches!(e.kind, ExprKind::Local(l) if l == top.params[1].local);
    let (mut calls, tk) = (Vec::new(), tick_id(&m, ".tk.__tick"));
    crate::walk::walk_block(top.body.as_ref().expect("a body"), &mut |e: &Expr| {
        if let ExprKind::Call { callee: Callee::Fn(g), args } = &e.kind
            && *g == tk
        {
            calls.push(args.get(1).is_some_and(|a| passed(&a.expr)));
        }
    });
    assert_eq!(calls, [true], "{}", text(".top.__tick"));
}

fn tick_id(m: &Module, end: &str) -> FnId {
    FnId(m.fns.iter().position(|f| f.name.ends_with(end)).expect("the function") as u32)
}

/// V-25 (W8-02): the sample loop of `process` ends with it: an index known in range after the loop, and
/// not proved in range (`[0][1]`), is rejected.
#[test]
fn the_verifier_rejects_an_index_known_after_the_sample_loop() {
    let mut m = core("pub flow f(x: F32 at sample) -> F32 at sample {\n  x\n}\n");
    let span = onsa_diag::Span::new(FileId(0), 0, 0);
    let one = m.tys.intern(TyKind::Array(Types::U32, 1));
    m.fill_all_facts();
    let zero = Expr::new(Types::U32, span, ExprKind::Lit(Lit::Int(0)));
    let past = Expr::new(Types::U32, span, ExprKind::Lit(Lit::Int(1)));
    let base = Expr::new(one, span, ExprKind::Array(vec![zero]));
    let e = Expr::new(
        Types::U32,
        span,
        ExprKind::Index { base: Box::new(base), index: Box::new(past), bounds: Bounds::Known },
    );
    let process = m.flows[0].fns.process.expect("a `process`").0 as usize;
    verify(&m).unwrap_or_else(|e| panic!("{e}"));
    m.fns[process].body.as_mut().expect("a body").stmts.push(Stmt { span, kind: StmtKind::Expr(e) });
    let err = verify(&m).unwrap_err();
    assert_eq!(err.rule, crate::Rule::V25, "{err}");
}

#[test]
fn soft_does_not_count_towards_the_instance_limit() {
    onsa_diag::stack::run(|| {
        let src = "use std.math.{sin}\npub fn one(x: F64) -> F64 { sin(x) }\nconst ONE: F64 = one(1.0)\n";
        let m = core_opts(
            src,
            crate::LowerOptions {
                instance_limit: 1,
                soft: crate::SoftFor::InterpRoots(crate::InterpRoots::Consts),
                ..Default::default()
            },
        );
        assert_eq!(m.soft.len(), 1);
        assert!(m.fns.len() > 1);
    });
}

#[test]
fn soft_does_not_add_to_the_users_moves() {
    onsa_diag::stack::run(|| {
        let src = r#"
use std.math.{exp, exp2, log, log2, sin, cos, tan, tanh, pow}

fn all[T: Float](x: T) -> T {
  exp(x) + exp2(x) + log(x) + log2(x) + sin(x) + cos(x) + tan(x) + tanh(x) + pow(x, x)
}

pub fn pick(c: Bool, x: F32, y: F64) -> (F32, F64) {
  let a = (all(x), all(y))
  let b = (x, y)
  if c { a } else { b }
}

const BOTH: (F32, F64) = pick(true, 1.0, 1.0)
"#;
        let plain = core(src);
        let bound = core_opts(
            src,
            crate::LowerOptions { soft: crate::SoftFor::InterpRoots(crate::InterpRoots::Consts), ..Default::default() },
        );
        assert_eq!(bound.soft.len(), 18);
        assert_eq!(plain.moves.len(), 1);
        assert_eq!(bound.moves.len(), plain.moves.len());
    });
}

#[test]
fn const_function_and_non_value_outcomes() {
    let mut m = core("const K: U32 = 2\nfn make() -> U32 { 4 }\npub fn read() -> U32 { K }\n");
    let index = |name| FnId(m.fns.iter().position(|f| f.name == name).unwrap() as u32);
    let (make, read) = (index("t.make"), index("t.read"));
    let id = ConstId(0);
    let c = &mut m.consts[0];
    let at = c.span;
    *c = ConstDef::new(c.name.clone(), c.ty, at, c.decl, ConstInit::Fn(make));
    assert!(crate::reach(&m, &[read]).fns.contains(&make));
    verify(&m).unwrap();
    assert_eq!(crate::dump_item(&m, "t.K"), "const t.K: U32 = t.make()\n");
    assert_eq!(crate::bounds::const_intervals(&m), [None]);
    assert_eq!(m.const_u32(id), None);
    let mut wrong = m.clone();
    wrong.consts[0].ty = Types::BOOL;
    assert_eq!(verify(&wrong).unwrap_err().fn_name, "t.K");
    let mut values = crate::values::Values::default();
    let v = values.intern(&m, Types::U32, crate::values::ValueNode::Scalar(4));
    wrong.values = values.clone();
    wrong.settle(id, Outcome::Value(v));
    assert_eq!(verify(&wrong).unwrap_err().fn_name, "t.K");
    let mut done = m.clone();
    done.values = values;
    done.settle(id, Outcome::Value(v));
    verify(&done).unwrap();
    assert_eq!(done.const_u32(id), Some(Ok(4)));
    assert_eq!(crate::bounds::const_intervals(&done), [Some(crate::bounds::Iv { lo: 4, hi: 4 })]);
    m.messages.push("oops".into());
    for (outcome, text) in [
        (Outcome::Skipped, "<skipped>"),
        (Outcome::Deferred(Deferred { origin: PanicOrigin::Panic, at, msg: MsgId(0) }), "panic \"oops\""),
        (Outcome::Failed, "<failed>"),
    ] {
        let mut m = m.clone();
        m.settle(id, outcome);
        assert_eq!(crate::dump_item(&m, "t.K"), format!("const t.K: U32 = {text}\n"));
        assert!(!crate::reach(&m, &[read]).fns.contains(&make));
        assert_eq!(crate::bounds::const_intervals(&m), [None]);
        let failed = matches!(outcome, Outcome::Failed);
        assert_eq!(m.const_u32(id), failed.then_some(Err(())));
        assert_eq!(verify(&m).is_err(), failed);
    }
}
