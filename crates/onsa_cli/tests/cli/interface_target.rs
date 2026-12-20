//! `onsa interface`: the four sizes, the notes, the reasons and `--target` (§12.1, §12.4, §4.1, §14.2, §15.3, §18.1, §18.2; S-65, S-939, S-1338,
//! S-1380, R-75; W9-07 U1..U3/t). A line is the example of S-1380; a reason is at the name of the declaration (the E0200 of a flow: where `check` has
//! it, §18.1). A test passes when its unit is done. By hand (§12.4: natural alignment, declaration order, `_bulk` (a pointer) first if the bulk region
//! is not empty, the fields, 2 flags; a delay of N `F32` is 4N bytes + `w` 4, `vdelay` 4(N+1)): echo 12+384004+4+2 -> 384024; with bulk P+12+4+2 =
//! 22 -> 24, width 8: 26 -> 32 (align 8), bulk 384004. With time and feedback at init (§11.3), d replaces time and the sample rate: echo 384020, with bulk 20 / 24.
//! nest adds 2 flags (and P with bulk): 384024, 28 / 40; twin has two such echoes: 768044, 48 / 64, bulk 768008; wide (`F64`, delay 1000) 8000+4+2 -> 8008, align
//! 8; with bulk 4+4+2 -> 12 (width 8: 16), bulk 8000, bulk align 8; tap 16+4+2 -> 24; Poly 4*24+4; Rack 2*384024; Chest 384024+1 -> 384028; bulky (delay
//! 8) 4+4+2 -> 12 (width 8: 16), bulk 32. A handle (`Buf`) is a pointer (§12.1): Holder {Buf, F32} 8 / 16; Pair {Holder, U8} 9 -> 12, 17 -> 24; Rendered
//! {out: Buf} 4 / 8; Both {Buf, echo.State} without bulk 4+384024, or 8+384024 -> 384032. A function value (Hook {fn, U8} 8 / 16) is a pointer by §12.1; Ptrs
//! [fn; 2^29] is 2^31 bytes with 4-byte pointers, over 2^31-1 at every width (§4.1, S-1371: `w9_16_*`). The layout of an `Option` is not in the spec (S-1374).

use crate::test_support;

use serde_json::Value;
use test_support::*;

const DSP: &str = r#"@export
pub flow echo(x: F32 at sample, @param(min: 0.01, max: 1.0, default: 0.3) time: F32 at block, @param(min: 0.0, max: 0.95, default: 0.5) feedback: F32 at block) -> F32 at sample {
  let d = time * sample_rate()
  @mem(bulk) let line = vdelay~(^y, d, 96000)
  let y = x + feedback * line
  y
}
pub flow tap(x: F32 at sample) -> F32 at sample { delay~(x, 4) }
@export
pub flow nest(x: F32 at sample) -> F32 at sample { echo~(x, 0.25, 0.5) }
@export
pub flow twin(x: F32 at sample) -> F32 at sample { (par~ i in 0 ..< 2 { echo~(x, 0.25, 0.5) })[0] }
@export
pub flow wide(x: F64 at sample) -> F64 at sample {
  @mem(bulk) let line = delay~(x, 1000)
  line
}
pub struct Rack { echoes: [echo.State; 2] }
pub struct Poly { voices: [tap.State; 4], next: U32 }
pub struct MaybeEcho { slot: Option[echo.State] }
"#;
const UTIL: &str = "use dsp.echo
pub struct Chest { e: echo.State, n: U8 }
pub struct Holder { buf: Buf[F32], gain: F32 }
pub struct Pair { h: Holder, tag: U8 }
pub struct Hook { f: fn(F32) -> F32, n: U8 }
pub struct Both { h: Buf[F32], e: echo.State }
";
const RS: &str = r#"pub struct Huge { a: [F64; 536870912] }
pub struct Small { a: F32 }
pub flow shout(x: F32 at sample) -> F32 at sample {
  let y = prev~(x)
  y * F32.round_from("ab".len())
}
pub flow calm(x: F32 at sample) -> F32 at sample {
  let y = prev~(x)
  y
}
pub flow bulky(x: F32 at sample) -> F32 at sample {
  @mem(bulk) let d = delay~(x, 8)
  d
}
pub struct Rack { l: [bulky.State; 2] }
pub struct Ptrs { fs: [fn(F32) -> F32; 536870912] }
pub struct Hook { f: fn(F32) -> F32, n: U8 }
pub struct Named { s: Str, n: U32 }
"#;

/// The lines without bulk and without a pointer: the same at every target.
const COMMON: &str = "pub struct tap.State  // Affine; size 24, bulk 0, align 4, bulk align 1
pub struct Poly  // Affine; size 100, align 4";
/// Without bulk (at any width, and without the flag, where each of them also has the note of bulk).
const NONE: &str = "pub struct echo.State  // Affine; size 384024, bulk 0, align 4, bulk align 1
pub struct nest.State  // Affine; size 384024, bulk 0, align 4, bulk align 1
pub struct twin.State  // Affine; size 768044, bulk 0, align 4, bulk align 1
pub struct wide.State  // Affine; size 8008, bulk 0, align 8, bulk align 1
pub struct Rack  // Affine; size 768048, align 4
pub struct Chest  // Affine; size 384028, align 4";
const DAISY: &str = "pub struct echo.State  // Affine; size 24, bulk 384004, align 4, bulk align 4
pub struct nest.State  // Affine; size 28, bulk 384004, align 4, bulk align 4
pub struct twin.State  // Affine; size 48, bulk 768008, align 4, bulk align 4
pub struct wide.State  // Affine; size 12, bulk 8000, align 4, bulk align 8
pub struct Rack  // Affine; no size: E0819 at dsp.onsa:18:12
pub struct Chest  // Affine; no size: E0819 at util.onsa:2:12
pub struct Both  // Affine; no size: E0819 at util.onsa:6:12
pub struct Holder  // Affine; size 8, align 4
pub struct Pair  // Affine; size 12, align 4";
const BIG8: &str = "pub struct echo.State  // Affine; size 32, bulk 384004, align 8, bulk align 4
pub struct nest.State  // Affine; size 40, bulk 384004, align 8, bulk align 4
pub struct twin.State  // Affine; size 64, bulk 768008, align 8, bulk align 4
pub struct wide.State  // Affine; size 16, bulk 8000, align 8, bulk align 8
pub struct Rack  // Affine; no size: E0819 at dsp.onsa:18:12
pub struct Both  // Affine; no size: E0819 at util.onsa:6:12
pub struct Holder  // Affine; size 16, align 8
pub struct Pair  // Affine; size 24, align 8";
const PLAIN4: &str = "pub struct Both  // Affine; size 384028, align 4
pub struct Holder  // Affine; size 8, align 4";
const PLAIN8: &str = "pub struct Both  // Affine; size 384032, align 8
pub struct Holder  // Affine; size 16, align 8";

fn dir(name: &str, files: &[(&str, &str)]) -> Dir {
    let (arm, x86, budget) =
        ("thumbv7em-none-eabihf", "x86_64-unknown-linux-gnu", "fast_budget = 8\nbulk_budget = 8\n");
    let mut m = format!("[package]\nname = \"{name}\"\nedition = \"2026\"\n\n[export]\nprefix = \"sz_\"\n");
    let targets =
        [("daisy", arm, true, ""), ("plain4", arm, false, ""), ("big8", x86, true, ""), ("plain8", x86, false, "")];
    for (n, p, bulk, extra) in targets.into_iter().chain([("tight", arm, true, budget)]) {
        m += &format!("\n[targets.{n}]\nkind = \"source\"\nlang = \"c\"\nplatform = \"{p}\"\n");
        m += &(if bulk { format!("[targets.{n}.memory]\nbulk = true\n{extra}") } else { String::new() });
    }
    let d = Dir::bare("interface_target");
    d.write("onsa.toml", &m);
    files.iter().for_each(|(f, s)| d.write(f, s));
    d
}

fn sz() -> Dir {
    dir("sz", &[("dsp.onsa", DSP), ("util.onsa", UTIL)])
}

/// The text of `onsa interface <args>` with exit code 0 and nothing on the error stream.
fn ok(d: &Dir, args: &[&str]) -> String {
    let out = run(d.root(), &[&["interface"][..], args].concat());
    assert_eq!(out.code, 0, "{args:?}: {}{}", out.stdout, out.stderr);
    assert!(out.stderr.is_empty(), "{args:?}: {}", out.stderr);
    out.stdout
}

fn json(d: &Dir, args: &[&str]) -> Value {
    serde_json::from_str(&ok(d, &[&["--json"][..], args].concat())).expect("one JSON document")
}

/// Every line of `rows` is a whole line of the text, indentation apart.
fn want(text: &str, rows: &str) {
    for w in rows.lines() {
        assert!(text.lines().any(|l| l.trim() == w), "`{w}` is not a line of:\n{text}");
    }
}

/// The line that starts with `head` (indentation apart).
fn row<'a>(text: &'a str, head: &str) -> &'a str {
    text.lines().map(str::trim).find(|l| l.starts_with(head)).unwrap_or_else(|| panic!("no line `{head}…` in:\n{text}"))
}

/// The struct `name` of the document: each word of `spec` is `path=<JSON>` (the value at the dotted path) or `!path` (nothing there).
fn fields(doc: &Value, name: &str, spec: &str) {
    fn find<'a>(v: &'a Value, name: &str) -> Option<&'a Value> {
        let is = |m: &serde_json::Map<String, Value>, k: &str, w: &str| m.get(k).and_then(Value::as_str) == Some(w);
        match v {
            Value::Object(m) if is(m, "name", name) && is(m, "kind", "struct") => Some(v),
            Value::Object(m) => m.values().find_map(|x| find(x, name)),
            Value::Array(xs) => xs.iter().find_map(|x| find(x, name)),
            _ => None,
        }
    }
    let it = find(doc, name).unwrap_or_else(|| panic!("no struct `{name}` in {doc}"));
    for w in spec.split(' ') {
        let (path, want) = w.split_once('=').unwrap_or((w.trim_start_matches('!'), ""));
        let got = path.split('.').try_fold(it, |v, k| v.get(k));
        let want = (!want.is_empty()).then(|| serde_json::from_str::<Value>(want).unwrap());
        assert_eq!(got, want.as_ref(), "{name}.{path}: {it}");
    }
}

/// The words of `fields` for the `no_size` of S-1380 (d): the span of §18.1 of the name of `len` bytes at `line`:`col`.
fn no_size(code: &str, f: &str, l: u32, c: u32, n: u32) -> String {
    let p = "no_size.span";
    format!("no_size.code=\"{code}\" {p}.file=\"{f}\" {p}.line={l} {p}.col={c} {p}.end_line={l} {p}.end_col={}", c + n)
}

/// The codes and lines of the diagnostics of a text output, sorted.
fn diags(out: &Out) -> Vec<(String, usize)> {
    let mut v: Vec<_> = (out.stdout.lines())
        .filter_map(|l| {
            let (head, rest) = l.split_once(": error[")?;
            Some((rest.split_once(']')?.0.to_string(), head.rsplit(':').nth(1)?.parse().ok()?))
        })
        .collect();
    v.sort();
    v
}

/// §12.1, §12.4, S-1380 (a): four sizes in the order of the header (`bulk align` 1 for no bulk), also with a bulk target in the manifest (no flag:
/// bulk disabled); a type that holds states has its size; a handle (so a `Rendered`), a struct of handles, a function value make it depend on the pointer.
#[test]
fn u1_the_four_sizes_the_types_that_hold_states_and_the_pointer_width_without_the_flag() {
    let t = ok(&sz(), &[]);
    want(&t, COMMON);
    for (n, kind) in [("Holder", "Affine"), ("Pair", "Affine"), ("echo.Rendered", "Affine"), ("Hook", "Copy")] {
        want(&t, &format!("pub struct {n}  // {kind}; size depends on the pointer width"));
    }
    for h in NONE.lines().chain(["pub struct MaybeEcho  // Affine; size "]) {
        row(&t, h);
    }
}

/// §12.1, S-939, S-1338: the item that cannot be sized has the reason alone, the others have sizes, exit code 0. `Huge` (unused, 4 GiB at every
/// target, S-1371) is E0409 and `Named` (a `Str`) E0200. The body of `shout` has an
/// E0200 of `check`, but its state has a size. `check` has that one only (an unused type is not read).
#[test]
fn u1_two_items_with_two_reasons_beside_the_sizes() {
    let d = dir("rs", &[("m.onsa", RS)]);
    let c = run(d.root(), &["check"]);
    assert_eq!((c.code, diags(&c)), (1, vec![("E0200".to_string(), 5)]), "{}", c.stdout);
    let rows = "pub struct Huge  // Copy; no size: E0409 at m.onsa:1:12
pub struct shout.State  // Affine; size 8, bulk 0, align 4, bulk align 1
pub struct Named  // Shared; no size: E0200 at m.onsa:18:12
pub struct Small  // Copy; size 4, align 4
pub struct calm.State  // Affine; size 8, bulk 0, align 4, bulk align 1";
    want(&ok(&d, &[]), rows);
}

/// S-1380 (d): `no_size` (code and span of §18.1) for the item that cannot be sized, `bulk_align` of a state, `size_depends_on` of the pointer;
/// a field that does not apply is left out.
#[test]
fn u1_the_json_of_the_reasons_and_the_pointer() {
    let d = json(&dir("rs", &[("m.onsa", RS)]), &[]);
    fields(&d, "Huge", &format!("size=null align=null !size_depends_on {}", no_size("E0409", "m.onsa", 1, 12, 4)));
    fields(&d, "Named", &format!("size=null align=null {}", no_size("E0200", "m.onsa", 18, 12, 5)));
    fields(&d, "shout.State", "size=8 !no_size");
    fields(&d, "calm.State", "size=8 align=4 bulk_size=0 bulk_align=1 !no_size !size_depends_on");
    fields(&d, "calm.Rendered", "size=null align=null size_depends_on=[\"pointer\"] !no_size");
}

/// §12.1, S-1338: a `check` diagnostic that is no E0200 (the E0409 of a type that a function takes) gives the diagnostics alone, exit code 1.
#[test]
fn a_check_error_gives_the_diagnostics_alone() {
    let src = "pub struct Huge { a: [F64; 536870912] }\npub fn first(h: Huge) -> F64 { h.a[0] }\n";
    let out = run(dir("e", &[("m.onsa", src)]).root(), &["interface"]);
    assert_eq!((out.code, diags(&out)), (1, vec![("E0409".to_string(), 1)]), "{}", out.stdout);
    assert!(!out.stdout.contains("module "), "{}", out.stdout);
}

/// §12.1, S-1380 (b): `differs with bulk memory` is of a state with its own mark (echo, wide) or a child's (nest, twin), and of an ordinary type
/// that holds one (a struct, in a module, an `Option`, with a handle); not of `tap` and `Poly`.
#[test]
fn u2_the_note_of_bulk_is_of_the_marks_and_of_what_holds_them() {
    let t = ok(&sz(), &[]);
    want(&t, COMMON);
    NONE.lines().for_each(|l| want(&t, &format!("{l}; differs with bulk memory")));
    let m = row(&t, "pub struct MaybeEcho  // Affine; size ");
    assert!(m.ends_with("; differs with bulk memory"), "{m}");
    let b = row(&t, "pub struct Both");
    assert!(b.contains("depends on the pointer width") && b.contains("differs with bulk memory"), "{b}");
}

/// S-1380 (d): `size_depends_on` lists what applies in the order `pointer`, `bulk`; `bulk_align` is of a state only.
#[test]
fn u2_the_json_of_the_dependence_on_bulk() {
    let d = json(&sz(), &[]);
    fields(&d, "echo.State", "size=384024 bulk_size=0 bulk_align=1 size_depends_on=[\"bulk\"] !no_size");
    fields(&d, "tap.State", "size=24 bulk_align=1 !size_depends_on !no_size");
    fields(&d, "Rack", "size=768048 align=4 size_depends_on=[\"bulk\"] !bulk_size !bulk_align");
    fields(&d, "Both", "size=null align=null size_depends_on=[\"pointer\",\"bulk\"] !no_size");
}

/// §12.1, §12.4, §14.2: the sizes at each target (the width of the platform, `memory.bulk`); E0819 for an ordinary type that holds a bulk state at a
/// bulk target, also one no export reaches; the numbers of a flow are those of the header of `onsa build` (R-75: echo 24, 384004, 4, 4; width 8: 32);
/// a budget the state is over is no E0820 of `interface` (the build has it).
#[test]
fn u3_the_sizes_at_four_targets_agree_with_the_header_of_the_build() {
    let d = sz();
    for (target, rows) in [("daisy", DAISY), ("big8", BIG8), ("plain4", PLAIN4), ("plain8", PLAIN8)] {
        let t = ok(&d, &["--target", target]);
        want(&t, COMMON);
        want(&t, rows);
        if target.starts_with("plain") {
            want(&t, NONE);
            continue;
        }
        let b = run(d.root(), &["build", "--target", target]);
        assert_eq!(b.code, 0, "{}{}", b.stdout, b.stderr);
        for flow in ["echo", "nest", "twin", "wide"] {
            let h = std::fs::read_to_string(d.path(&format!("target/{target}/sz_sz.h"))).unwrap();
            let f = |k: &str| {
                let key = format!("SZ_{}_{k} ", flow.to_uppercase());
                h[h.find(&key).unwrap() + key.len()..].split_whitespace().next().unwrap().to_string()
            };
            let [s, b, a, ba] = ["SIZE", "BULK_SIZE", "ALIGN", "BULK_ALIGN"].map(f);
            let sizes = format!("size {s}, bulk {b}, align {a}, bulk align {ba}");
            assert!(row(&t, &format!("pub struct {flow}.State  //")).ends_with(&sizes), "{target} {flow}: {sizes}");
        }
    }
    want(&ok(&d, &["--target", "tight"]), DAISY.lines().next().unwrap());
    let b = run(d.root(), &["build", "--target", "tight"]);
    assert_eq!((b.code, diags(&b).iter().any(|(c, _)| c == "E0820")), (1, true), "{}{}", b.stdout, b.stderr);
}

/// §12.4, §4.1, S-939, S-1338: three reasons of three codes beside the sizes in one run.
#[test]
fn u3_the_reasons_of_a_target_beside_the_sizes() {
    let common = "pub struct Huge  // Copy; no size: E0409 at m.onsa:1:12
pub struct Rack  // Affine; no size: E0819 at m.onsa:15:12
pub struct shout.State  // Affine; size 8, bulk 0, align 4, bulk align 1
pub struct Named  // Shared; no size: E0200 at m.onsa:18:12
pub struct Small  // Copy; size 4, align 4
pub struct calm.State  // Affine; size 8, bulk 0, align 4, bulk align 1\n";
    let big8 = "pub struct bulky.State  // Affine; size 16, bulk 32, align 8, bulk align 4
pub struct Hook  // Copy; size 16, align 8";
    let daisy = "pub struct bulky.State  // Affine; size 12, bulk 32, align 4, bulk align 4
pub struct Hook  // Copy; size 8, align 4";
    for (target, rows) in [("big8", big8), ("daisy", daisy)] {
        want(&ok(&dir("rs", &[("m.onsa", RS)]), &["--target", target]), &format!("{common}{rows}"));
    }
}

/// S-1380 (d), §18.1: at a target the JSON has the numbers, `no_size` with the span of the name, no `size_depends_on`.
#[test]
fn u3_the_json_at_a_target() {
    let d = json(&sz(), &["--target", "big8"]);
    fields(&d, "echo.State", "size=32 align=8 bulk_size=384004 bulk_align=4 !size_depends_on !no_size");
    fields(&d, "Rack", &format!("size=null align=null !size_depends_on {}", no_size("E0819", "dsp.onsa", 18, 12, 4)));
    let ptrs = format!("size=null !size_depends_on {}", no_size("E0409", "m.onsa", 16, 12, 4));
    fields(&json(&dir("rs", &[("m.onsa", RS)]), &["--target", "big8"]), "Ptrs", &ptrs);
}

/// §18.1, §18.2: a name that is not there (also with `--json`), no value, no manifest: exit code 2, no standard output.
#[test]
fn u3_a_wrong_name_no_value_and_no_manifest_are_a_usage_error() {
    let d = sz();
    let bare = Dir::bare("interface_target_bare");
    bare.write("m.onsa", "pub struct S { a: F32 }\n");
    let runs = [(&d, vec!["--target", "nope"]), (&d, vec!["--json", "--target", "nope"]), (&d, vec!["--target"])];
    for (d, args) in runs.into_iter().chain([(&bare, vec!["--target", "daisy", "m.onsa"])]) {
        let out = run(d.root(), &[&["interface"][..], &args[..]].concat());
        assert_eq!((out.code, out.stdout.as_str()), (2, ""), "{args:?}: {}", out.stderr);
    }
}

/// §15.3, §15.5, §18.1, §18.2: `kind = "exe"` and `fp = "strict-ftz"` for a platform with no known register are an E0200 at the line of the value (`check` ends with 0); the E1103 of the edition
/// and the E1104 of a target with no `platform` come in one report. Exit code 2, no size.
#[test]
fn u3_the_mistakes_of_the_manifest_and_of_the_target_are_reported_with_exit_code_2() {
    let k = "[package]\nname = \"d\"\nedition = \"2026\"\n\n[targets.x]\nkind = \"exe\"\nplatform = \"host\"\n\n[targets.y]\nkind = \"source\"\nlang = \"c\"\nplatform = \"riscv64-unknown-linux-gnu\"\nfp = \"strict-ftz\"\n";
    let t = "[package]\nname = \"d\"\nedition = \"2025\"\n\n[targets.t]\nkind = \"source\"\nlang = \"c\"\n";
    let e0200 = |at| vec![("E0200".to_string(), at)];
    let together = vec![("E1103".to_string(), 3), ("E1104".to_string(), 5)];
    for (manifest, target, want) in [(k, "x", e0200(6)), (k, "y", e0200(13)), (t, "t", together)] {
        let d = Dir::bare("interface_target_manifest");
        d.write("onsa.toml", manifest);
        d.write("m.onsa", "pub struct S { a: F32 }\n");
        assert!(target != "x" || run(d.root(), &["check"]).code == 0);
        let out = run(d.root(), &["interface", "--target", target]);
        assert_eq!((out.code, diags(&out)), (2, want.clone()), "{target}: {}{}", out.stdout, out.stderr);
        assert!(!out.stdout.contains("module "), "{}", out.stdout);
        let out = run(d.root(), &["interface", "--json", "--target", target]);
        let doc: Value = serde_json::from_str(&out.stdout).expect("one JSON document");
        let codes: Vec<_> =
            doc["diagnostics"].as_array().unwrap().iter().map(|d| d["code"].as_str().unwrap()).collect();
        assert_eq!((out.code, codes), (2, want.iter().map(|w| &*w.0).collect()), "{target}");
    }
}

/// The 1-based line of the first line of `src` that has `needle`.
fn line_of(src: &str, needle: &str) -> usize {
    src.lines().position(|l| l.contains(needle)).unwrap() + 1
}

/// §4.1, S-1371: `Ptrs` (2^29 function values of 4 bytes, 2^31 bytes: one over) has no size at every target and without one.
#[test]
fn w9_16_a_table_of_function_values_has_no_size_at_every_width() {
    let d = dir("rs", &[("m.onsa", RS)]);
    let runs: [&[&str]; 4] = [&[], &["--target", "daisy"], &["--target", "big8"], &["--target", "plain4"]];
    for args in runs {
        want(&ok(&d, args), "pub struct Ptrs  // Copy; no size: E0409 at m.onsa:16:12");
    }
}

/// §4.1, §18.1, S-1371: the first sentence counts 4-byte pointers and no bulk, so every command gives the one same E0409 at both widths, with and without bulk. `over` is an array of 2^31 bytes;
/// `two` has two delays of 1.5 GiB, one in bulk: 2 * (4 * 402653184 + 4) + 2 -> 3221225484 in one region (each region would fit with bulk). `fits` has delays of 800 MB: no E0409 anywhere.
#[test]
fn w9_16_every_command_gives_the_same_e0409_at_both_widths_with_and_without_bulk() {
    let two = |n: u32| {
        format!(
            "@export\npub flow two(x: F32 at sample) -> F32 at sample {{\n  @mem(bulk) let a = delay~(x, {n})\n  delay~(a, {n})\n}}\n"
        )
    };
    let cmds = ["check", "test", "interface", "dump --core", "interface --target daisy", "interface --target big8"];
    let builds = ["daisy", "plain4", "big8", "plain8"].map(|t| format!("build --target {t}"));
    let (over, fit) = ("pub fn over(a: [U8; 2147483648]) -> U8 { a[0] }\n".to_string(), two(200000000));
    for (src, line, code) in [(over, 1, 1), (two(402653184), 2, 1), (fit, 0, 0)] {
        let d = dir("rs", &[("m.onsa", src.as_str())]);
        for c in cmds.iter().map(|c| c.to_string()).chain(builds.clone()) {
            let out = run(d.root(), &c.split(' ').collect::<Vec<_>>());
            let exp = if code == 0 { vec![] } else { vec![("E0409".to_string(), line)] };
            assert_eq!((out.code, diags(&out)), (code, exp), "{c}: {}{}", out.stdout, out.stderr);
        }
    }
}

/// §4.1, §12.4, S-1371: with `memory.bulk = true` the fast region of a state an export reaches is counted at the width of the build (2^31 - 1 at 4, 2^32 - 1 at 8). By hand: a cell is 16 bytes (a `tick`
/// of 12, 2 flags) and 107374182 of them 1717986916 without bulk (within the first sentence); at width 4 a cell is 4 + 12 + 2 -> 20 and `reached` 4 + 20 * 107374182 + 2 -> 2147483648, one over
/// (`fits`, one cell less: 2147483628); at width 8 a cell is 8 + 16 + 2 -> 32, `reached` 3435973840, `fits` 3435973808. `hidden`, the same as `reached`, is reached by no export.
#[test]
fn w9_16_a_bulk_build_counts_the_fast_region_at_its_width_from_the_exports() {
    let flow = |n: &str, c: u32| {
        format!("pub flow {n}(x: U8 at sample) -> U8 at sample {{ (par~ i in 0 ..< {c} {{ cell~(x) }})[0] }}\n")
    };
    let src = format!(
        "flow tick(x: U8 at sample) -> U8 at sample {{\n  @mem(bulk) let d = delay~(x, 2)\n  d\n}}\nflow cell(x: U8 at sample) -> U8 at sample {{ tick~(x) }}\n@export\n{}@export\n{}{}",
        flow("reached", 107374182),
        flow("fits", 107374181),
        flow("hidden", 107374182)
    );
    let d = dir("rs", &[("m.onsa", src.as_str())]);
    assert_eq!(run(d.root(), &["check"]).code, 0);
    let size = |n: &str, s: u64, b: u64, a: u8| {
        format!("pub struct {n}.State  // Affine; size {s}, bulk {b}, align {a}, bulk align 1")
    };
    want(&ok(&d, &["--target", "daisy"]), &size("fits", 2147483628, 214748362, 4));
    want(
        &ok(&d, &["--target", "big8"]),
        &format!("{}\n{}", size("reached", 3435973840, 214748364, 8), size("fits", 3435973808, 214748362, 8)),
    );
    want(&ok(&d, &["--target", "plain4"]), &size("reached", 1717986916, 0, 4));
    assert!(row(&ok(&d, &["--target", "daisy"]), "pub struct reached.State").contains("no size: E0409"));
    let b = run(d.root(), &["build", "--target", "daisy"]);
    assert_eq!(
        (b.code, diags(&b)),
        (1, vec![("E0409".to_string(), line_of(&src, "pub flow reached"))]),
        "{}{}",
        b.stdout,
        b.stderr
    );
    for target in ["big8", "plain4", "plain8"] {
        let b = run(d.root(), &["build", "--target", target]);
        assert_eq!(b.code, 0, "{target}: {}{}", b.stdout, b.stderr);
    }
    // No export reaches any of them: the build at `daisy` has no E0409.
    let unreached = src.replace("@export\n", "");
    let b = run(dir("rs", &[("m.onsa", unreached.as_str())]).root(), &["build", "--target", "daisy"]);
    assert_eq!((b.code, diags(&b)), (0, vec![]), "{}{}", b.stdout, b.stderr);
}

/// §12.4, §4.1, S-1371: the order of the reports of a bulk build. The E0409 of the first sentence is a diagnostic of `check`, so the build does not go on to the E0819 of `in_local` (a bulk state held as a
/// plain value); without it, and with the E0409 of the second sentence (`reached`, over at `daisy`), the build reports the E0819 alone (E0819, then the second sentence, then E0820).
#[test]
fn w9_16_the_first_e0409_hides_the_e0819_of_a_bulk_build() {
    let tap = "flow tap(x: F32 at sample) -> F32 at sample {\n  @mem(bulk) let d = delay~(x, 3)\n  d\n}\n@export\npub fn in_local() { var s = tap.init(1.0)\n  tap.reset(inout s) }\n";
    let over = "pub fn over(a: [U8; 2147483648]) -> U8 { a[0] }\n";
    let cells = "flow cell(x: U8 at sample) -> U8 at sample {\n  @mem(bulk) let d = delay~(x, 2)\n  d\n}\n@export\npub flow reached(x: U8 at sample) -> U8 at sample { (par~ i in 0 ..< 107374182 { cell~(x) })[0] }\n";
    for (extra, first) in [("", "E0819"), (over, "E0409"), (cells, "E0819")] {
        let src = format!("{tap}{extra}");
        let d = dir("rs", &[("m.onsa", src.as_str())]);
        let line = line_of(&src, if first == "E0819" { "var s" } else { "pub fn over" });
        let runs: [(&[&str], i32); 2] = [(&["check"], (first == "E0409") as i32), (&["build", "--target", "daisy"], 1)];
        for (args, code) in runs {
            let out = run(d.root(), args);
            let exp = if code == 0 { vec![] } else { vec![(first.to_string(), line)] };
            assert_eq!((out.code, diags(&out)), (code, exp), "{extra:?} {args:?}: {}{}", out.stdout, out.stderr);
        }
    }
}
