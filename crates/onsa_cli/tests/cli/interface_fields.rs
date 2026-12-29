//! `onsa interface`: a field of a state is `name: type  // place` (the type first, place and size in the note, a part two spaces deeper) (§11.6, §12.4, §18.2; S-1381, S-65; W9-15
//! U1/t, U2/t). The forms the example does not show are the provisional reading of S-1382. By hand from §12.4 (natural alignment, declaration order, a flag 1 byte, the size of a state is rounded to its alignment,
//! which a field line does not show; a pointer 4 bytes at `daisy`, 8 at `big8`); `delay~(x, N)` is `buf: [T; N]` and `w: U32`, `vdelay~(x, d, MAX)` is `buf: [T; MAX + 1]` (§11.4). Every block ends with the two
//! flags (`Bool`, `implicit`), the first at the offset given. Not asked: the header of a state, the order of the parts that the spec does not give, `_tick` when no `_tick_hi` follows, a `par` in a `par`.

use crate::test_support;

use std::sync::OnceLock;

use serde_json::Value;
use test_support::*;

const SRC: &str = "\
flow leaf(x: F32 at sample) -> F32 at sample {
  let p = prev~(x)
  p
}
flow tk() -> U32 at sample { sample_tick() }
flow gd(x: F32 at (sample * 4)) -> F32 at (sample * 2) { [x[0], x[3]] }
flow line(x: F32 at sample) -> F32 at sample {
  @mem(bulk) let d = delay~(x, 100)
  d
}
pub flow top(x: F32 at sample, cut: F32 at param) -> F32 at sample {
  let g = cut * 0.5
  let on = cut > 0.5
  let z = prev~(x)
  let l = leaf~(z)
  (if on { l } else { g }) + leaf~(x) + prev~(x)
}
pub flow rate_in(x: F32 at sample, cut: F32 at param, t: F32 at init) -> F32 at sample {
  let k = cut * sample_rate()
  x * k * t
}
pub flow timed() -> U32 at sample { tk~().down~(2) at sample }
pub flow rack(x: F32 at sample) -> F32 at sample {
  let a = line~(x)
  let z = prev~(x)
  let b = line~(z)
  a + b
}
pub flow echo(x: F32 at sample) -> F32 at sample {
  let a = delay~(x, 4)
  let v = vdelay~(x, 1.5, 8)
  a + v
}
pub flow taps(x: F32 at sample, d: F32 at param, t: F32 at init) -> F32 at sample {
  @mem(bulk) let a = vdelay~(x, d at sample, 2)
  let b = vdelay~(x, t, 1)
  a + b
}
pub flow parts(x: F32 at sample, start: F32 at init, c: Bool at param) -> F32 at sample {
  let p = prev~(x, start)
  let q = delay~(x, 3, start)
  let h = leaf~(x).when~(c)
  let r = prev~(x).when~(c)
  p + q + h + r
}
pub flow both(x: F32 at sample) -> F32 at sample { gd~(x).down~(4) at sample }
pub flow lines(x: F32 at sample) -> F32 at sample {
  let bank = par i in 0 ..< 2 { line~(x) + prev~(x) }
  bank[0] + bank[1]
}
pub flow multi(x: F32 at sample, f0: F32 at param) -> F32 at sample {
  let m = par i in 0 ..< 3 { delay~(x * (f0 * 0.5), 4) + line~(x) }
  m[0] + m[1] + m[2]
}
";

static TEXT: [OnceLock<String>; 3] = [OnceLock::new(), OnceLock::new(), OnceLock::new()];
static JSON: [OnceLock<String>; 2] = [OnceLock::new(), OnceLock::new()];

/// `onsa interface <args>` of the package of `SRC` with two targets that have bulk (`daisy`: width 4, `big8`: width 8); the five runs are made once.
fn run_once(cell: &'static OnceLock<String>, args: &[&str]) -> &'static str {
    cell.get_or_init(|| {
        let d = Dir::bare("interface_fields");
        let t = |n: &str, p: &str| format!("[targets.{n}]\nkind = \"source\"\nlang = \"c\"\nplatform = \"{p}\"\n[targets.{n}.memory]\nbulk = true\n");
        let manifest = "[package]\nname = \"demo\"\nedition = \"2026\"\n[export]\nprefix = \"fl_\"\n";
        d.write("onsa.toml", &format!("{manifest}{}{}", t("daisy", "thumbv7em-none-eabihf"), t("big8", "x86_64-unknown-linux-gnu")));
        d.write("m.onsa", SRC);
        let out = run(d.root(), &[&["interface"][..], args].concat());
        assert!(out.code == 0 && out.stderr.is_empty(), "{args:?}: {}{}", out.stdout, out.stderr);
        out.stdout
    })
}

/// The text with no target (0), at `daisy` (1) and at `big8` (2); the JSON with no target (0) and at `big8` (1).
fn text(k: usize) -> &'static str {
    let args: [&[&str]; 3] = [&[], &["--target", "daisy"], &["--target", "big8"]];
    run_once(&TEXT[k], args[k])
}

fn json(k: usize) -> Value {
    let args: [&[&str]; 2] = [&["--json"], &["--json", "--target", "big8"]];
    serde_json::from_str(run_once(&JSON[k], args[k])).expect("JSON")
}

/// The lines of the fields of `<flow>.State` (the indentation of a field taken off) are `want` and the two flags, the first at `flags`.
fn want_block(text: &str, flow: &str, want: &str, flags: u32) {
    let head = format!("struct {flow}.State  // ");
    let mut lines = text.lines().skip_while(|l| !l.trim_start().trim_start_matches("pub ").starts_with(&head));
    let first = lines.next().unwrap_or_else(|| panic!("no `{head}` in:\n{text}"));
    let indent = first.len() - first.trim_start().len();
    let fields: Vec<&str> =
        lines.take_while(|l| l.len() - l.trim_start().len() > indent).map(|l| &l[indent + 2..]).collect();
    let tail = format!(
        "_poisoned: Bool  // implicit; offset {flags}, size 1\n_initialized: Bool  // implicit; offset {}, size 1",
        flags + 1
    );
    assert_eq!(fields.join("\n"), format!("{want}\n{tail}"), "the fields of {flow}.State in:\n{text}");
}

fn find<'a>(v: &'a Value, name: &str) -> Option<&'a Value> {
    if v["name"] == name && v["kind"] == "struct" {
        return Some(v);
    }
    match v {
        Value::Object(m) => m.values().find_map(|x| find(x, name)),
        Value::Array(xs) => xs.iter().find_map(|x| find(x, name)),
        _ => None,
    }
}

/// The `fields` of `<flow>.State` in the JSON document `doc`.
fn json_fields(doc: &Value, flow: &str) -> Vec<Value> {
    let s = find(doc, &format!("{flow}.State")).unwrap_or_else(|| panic!("no `{flow}.State` in {doc}"));
    s["fields"].as_array().unwrap_or_else(|| panic!("no `fields` in {s}")).clone()
}

fn field<'a>(fs: &'a [Value], name: &str) -> &'a Value {
    fs.iter().find(|f| f["name"] == name).unwrap_or_else(|| panic!("no field `{name}` in {fs:?}"))
}

/// The type (the text of the type alone), the place, the size, the alignment and the mark of a field of the JSON.
fn want_field(f: &Value, ty: &str, offset: u64, size: u64, align: u64, implicit: bool) {
    assert_eq!(f["ty"], ty, "{f}");
    let got = (f["offset"].as_u64(), f["size"].as_u64(), f["align"].as_u64());
    assert_eq!(got, (Some(offset), Some(size), Some(align)), "{f}");
    assert_eq!(f.get("implicit"), implicit.then_some(&Value::Bool(true)), "{f}");
}

// ---- U1 ---------------------------------------------------------------------------------------

/// §11.6, §12.4, S-65, S-1381: a `let` is its value type, `prev~` is `prev[F32]`, a child is the `State` of its flow, what the compiler puts is `implicit` (the copy of an input keeps its name).
/// `leaf`: p 0..4, flags 4. `top`: g 0..4, on 4..5, z 8..12 (align 4), l (size 8) 12..20, `_out.leaf_0` 20..28, `_out.prev_0` 28..32, flags 32. `rate_in`: `_sample_rate` 0..4, `t` (an `init` input
/// that `sample` reads) 4..8, `k` (a `param` `let` that `sample` reads) 8..12, flags 12. `timed`: `_tick` 0..4, `_tick_hi` 4..8 (a `.down~` before the read of `sample_tick()`), tk.State (`_tick`,
/// 2 flags -> 8) 8..16, the slow output read at `sample` (hidden, `U32`) 16..20, flags 20.
#[test]
fn u1_a_field_has_its_type_before_and_its_place_and_size_in_the_note() {
    want_block(text(0), "leaf", "p: prev[F32]  // offset 0, size 4", 4);
    let top0 = "\
g: F32  // offset 0, size 4
on: Bool  // offset 4, size 1
z: prev[F32]  // offset 8, size 4
l: leaf.State  // offset 12, size 8
_out.leaf_0: leaf.State  // offset 20, size 8
_out.prev_0: prev[F32]  // offset 28, size 4";
    want_block(text(0), "top", top0, 32);
    let rate_in0 = "\
_sample_rate: F32  // implicit; offset 0, size 4
t: F32  // implicit; offset 4, size 4
k: F32  // offset 8, size 4";
    want_block(text(0), "rate_in", rate_in0, 12);
    let timed0 = "\
_tick: U32  // implicit; offset 0, size 4
_tick_hi: U32  // implicit; offset 4, size 4
_out.tk_0: tk.State  // offset 8, size 8
_out._hoist_0: U32  // implicit; offset 16, size 4";
    want_block(text(0), "timed", timed0, 20);
}

/// §12.4, S-1381, S-1382 (a) (b): with no target `@mem(bulk)` is ignored (line.State 400 + 4 + 2 -> 408; rack: a 0..408, z 408..412, b 412..820, flags 820), no line says bulk. At `daisy` line.State is 12
/// (`_bulk` 0..4, `d.w` 4..8, flags 8, 400 in bulk); rack: `_bulk` 0..4, a 4..16, z 16..20, b 20..32, flags 32, bulk offsets 0 and 400. At `big8` (line.State 16, `_bulk` 0..8, `d.w` 8..12, flags 12): `_bulk` 0..8,
/// a 8..24, z 24..28, b (align 8) 32..48, flags 48. A child with a part in each region has `; bulk offset N, size M`.
#[test]
fn u1_with_bulk_a_child_has_a_place_in_each_region() {
    let rack = "\
a: line.State  // offset 0, size 408
z: prev[F32]  // offset 408, size 4
b: line.State  // offset 412, size 408";
    want_block(text(0), "rack", rack, 820);
    let rack1 = "\
_bulk: pointer  // implicit; offset 0, size 4
a: line.State  // offset 4, size 12; bulk offset 0, size 400
z: prev[F32]  // offset 16, size 4
b: line.State  // offset 20, size 12; bulk offset 400, size 400";
    want_block(text(1), "rack", rack1, 32);
    let rack2 = "\
_bulk: pointer  // implicit; offset 0, size 8
a: line.State  // offset 8, size 16; bulk offset 0, size 400
z: prev[F32]  // offset 24, size 4
b: line.State  // offset 32, size 16; bulk offset 400, size 400";
    want_block(text(2), "rack", rack2, 48);
}

/// §18.2, S-1382 (e): a JSON field has `name`, `ty` (the type alone), `offset`, `size`, `align` and `"implicit": true` for what the compiler puts only (left out otherwise). At `big8`
/// `_bulk` is a pointer, a child with parts in both regions has `bulk_offset`, `bulk_size` and `bulk_align` (of `F32`, where its fast part has that of the pointer), `z` has none of them nor `region`.
#[test]
fn u1_the_json_field_has_the_type_alone_and_the_place_apart() {
    let fs = json_fields(&json(0), "top");
    want_field(field(&fs, "on"), "Bool", 4, 1, 1, false);
    want_field(field(&fs, "l"), "leaf.State", 12, 8, 4, false);
    want_field(field(&fs, "_poisoned"), "Bool", 32, 1, 1, true);
    want_field(field(&json_fields(&json(0), "rate_in"), "t"), "F32", 4, 4, 4, true);
    let fs = json_fields(&json(1), "rack");
    want_field(field(&fs, "_bulk"), "pointer", 0, 8, 8, true);
    want_field(field(&fs, "b"), "line.State", 32, 16, 8, false);
    let bulk = |n: &str| ["bulk_offset", "bulk_size", "bulk_align"].map(|k| field(&fs, n)[k].as_u64());
    assert_eq!((bulk("a"), bulk("b")), ([Some(0), Some(400), Some(4)], [Some(400), Some(400), Some(4)]));
    assert!(field(&fs, "z").get("bulk_offset").is_none() && field(&fs, "z").get("region").is_none(), "{fs:?}");
}

/// §11.3, §11.4, §11.6, §12.4: only the buffer moves to bulk. A constant (echo) has no k or f.
#[test]
fn vdelay_parts_follow_the_stage_of_d() {
    let taps = "\
_bulk: pointer  // implicit; offset 0, size 4
a: vdelay[F32, 2][d: param]
  a.buf: [F32; 3]  // bulk, offset 0, size 12
  a.w: U32  // offset 4, size 4
  a.k: U32  // offset 8, size 4
  a.f: F32  // offset 12, size 4
b: vdelay[F32, 1][d: init]
  b.buf: [F32; 2]  // offset 16, size 8
  b.w: U32  // offset 24, size 4
  b.k: U32  // offset 28, size 4
  b.f: F32  // offset 32, size 4";
    want_block(text(1), "taps", taps, 36);
}

// ---- U2 ---------------------------------------------------------------------------------------

/// §11.6, §12.4, S-1381: a delay is a heading with the pseudo type (the `N` or `MAX` that was written) and no place of its own, `.buf` and `.w` are its parts; `.init` (an `init` that is no constant),
/// `.held` (`when~`) and `._ran` (`when~` over a delay) are parts of the node, in the order of the list of §11.6; `p`, `h` and `r` keep a place of their own. `echo`: a.buf 0..16, a.w 16..20, v.buf (9 elements)
/// 20..56, v.w 56..60, flags 60. `parts`: the copy of `c` (a `param` input that `when~` reads) 0..1, p 4..8, p.init 8..12 (`start` has no copy: it is read where the saved value is made), q.buf 12..24, q.w
/// 24..28, q.init 28..32, h (size 8) 32..40, h.held 40..44, r 44..48, r.held 48..52, r._ran 52..53, flags 53.
#[test]
fn u2_delay_vdelay_init_held_and_ran_are_parts_of_the_node() {
    let echo0 = "\
a: delay[F32, 4]
  a.buf: [F32; 4]  // offset 0, size 16
  a.w: U32  // offset 16, size 4
v: vdelay[F32, 8]
  v.buf: [F32; 9]  // offset 20, size 36
  v.w: U32  // offset 56, size 4";
    want_block(text(0), "echo", echo0, 60);
    let parts0 = "\
c: Bool  // implicit; offset 0, size 1
p: prev[F32]  // offset 4, size 4
  p.init: F32  // offset 8, size 4
q: delay[F32, 3]
  q.buf: [F32; 3]  // offset 12, size 12
  q.w: U32  // offset 24, size 4
  q.init: F32  // offset 28, size 4
h: leaf.State  // offset 32, size 8
  h.held: F32  // offset 40, size 4
r: prev[F32]  // offset 44, size 4
  r.held: F32  // offset 48, size 4
  r._ran: Bool  // offset 52, size 1";
    want_block(text(0), "parts", parts0, 53);
}

/// §11.6, §11.9, §12.4: the ring of a gathered input and the array of a dealt output are parts of the child (`<node>._gather_<boundary>_<input>`, `<node>._deal_<boundary>`: arrays of the `N` of the
/// boundary), the ring first. `both`: `_tick` 0..4, gd.State (2 flags, size 2) 4..6, its ring of 4 `F32` (align 4) 8..24, its array of 2 `F32` 24..32, the hidden slow output 32..36, flags 36.
#[test]
fn u2_the_rings_and_the_arrays_of_a_down_are_parts_of_the_child() {
    let both = "\
_tick: U32  // implicit; offset 0, size 4
_out.gd_0: gd.State  // offset 4, size 2
  _out.gd_0._gather_0_0: [F32; 4]  // offset 8, size 16
  _out.gd_0._deal_0: [F32; 2]  // offset 24, size 8
_out._hoist_0: F32  // implicit; offset 32, size 4";
    want_block(text(0), "both", both, 36);
}

/// §11.6, §12.4, S-1381, S-1382 (c) (h): a `par` is `[par; N]` with the place and the size of all the copies; the parts show one copy by its types (no place, it is from the head of the copy). The names are
/// those in the copy, as in the example (`line_0`, not `bank.line_0`). `lines`: a copy is line.State 408 + prev 4, two are 824, flags 824. `multi` (a copy: delay 4 * 4 + 4, line
/// 408 = 428; three are 1284) has a delay with its parts in the copy; the hidden `f0 * 0.5` reads no index, so it is one field outside the copies (S-1582), 1284..1288, flags 1288.
#[test]
fn u2_a_par_tilde_is_an_array_of_copies_with_one_copy_as_the_parts() {
    let lines0 = "\
bank: [par; 2]  // offset 0, size 824
  line_0: line.State
  prev_0: prev[F32]";
    want_block(text(0), "lines", lines0, 824);
    let multi0 = "\
m: [par; 3]  // offset 0, size 1284
  delay_0: delay[F32, 4]
    delay_0.buf: [F32; 4]
    delay_0.w: U32
  line_0: line.State
m._hoist_0: F32  // implicit; offset 1284, size 4";
    want_block(text(0), "multi", multi0, 1288);
}

/// §12.4, S-1382 (a): at a target with bulk the buffer of a `@mem(bulk)` delay is a part with `bulk` before its place (in the bulk region), `.w` stays in fast; with no target nothing says `bulk`
/// (d.buf 0..400, d.w 400..404, flags 404). At `daisy`: `_bulk` 0..4, d.w 4..8, flags 8. JSON (S-1382 (e)): the parts are `parts` of the heading (`offset` null); a part in bulk has `"region": "bulk"`;
/// at `big8` `_bulk` 0..8, d.w 8..12.
#[test]
fn u2_with_bulk_the_buffer_has_its_place_in_the_bulk_region() {
    let line0 = "\
d: delay[F32, 100]
  d.buf: [F32; 100]  // offset 0, size 400
  d.w: U32  // offset 400, size 4";
    want_block(text(0), "line", line0, 404);
    let line1 = "\
_bulk: pointer  // implicit; offset 0, size 4
d: delay[F32, 100]
  d.buf: [F32; 100]  // bulk, offset 0, size 400
  d.w: U32  // offset 4, size 4";
    want_block(text(1), "line", line1, 8);
    let fs = json_fields(&json(1), "line");
    let d = field(&fs, "d");
    assert_eq!((d["ty"].as_str(), d["offset"].is_null()), (Some("delay[F32, 100]"), true), "{d}");
    let parts = d["parts"].as_array().unwrap_or_else(|| panic!("no parts in {d}"));
    want_field(field(parts, "d.buf"), "[F32; 100]", 0, 400, 4, false);
    assert_eq!(field(parts, "d.buf")["region"], "bulk");
    want_field(field(parts, "d.w"), "U32", 8, 4, 4, false);
    assert!(field(parts, "d.w").get("region").is_none(), "{parts:?}");
}
