//! `onsa interface`: the four sizes, the notes, the reasons and `--target` (§12.1, §12.4, §4.1, §14.2, §15.3, §18.1, §18.2; S-65, S-939, S-1338,
//! S-1380, R-75; W9-07 U1..U3/t). A line is the example of S-1380; a reason is at the name of the declaration (the E0200 of a flow: where `check` has
//! it, §18.1). A test passes when its unit is done. By hand (§12.4: natural alignment, declaration order, `_bulk` (a pointer) first if the bulk region
//! is not empty, the fields, 2 flags; a delay of N `F32` is 4N bytes + `w` 4, `vdelay` 4(N+1)): echo 12+384004+4+2 -> 384024; with bulk P+12+4+2 =
//! 22 -> 24, width 8: 26 -> 32 (align 8), bulk 384004; nest (one echo) 384026 -> 384028, with bulk P+24+2 -> 32 (width 8: 8+32+2 -> 48); twin (`par~` of
//! two, none in the container) 2*384024+2 -> 768052, bulk 768008, P+48+2 -> 56 (width 8: 8+64+2 -> 80); wide (`F64`, delay 1000) 8000+4+2 -> 8008, align
//! 8; with bulk 4+4+2 -> 12 (width 8: 16), bulk 8000, bulk align 8; tap 16+4+2 -> 24; Poly 4*24+4; Rack 2*384024; Chest 384024+1 -> 384028; bulky (delay
//! 8) 4+4+2 -> 12 (width 8: 16), bulk 32. A handle (`Buf`) is a pointer (§12.1): Holder {Buf, F32} 8 / 16; Pair {Holder, U8} 9 -> 12, 17 -> 24; Rendered
//! {out: Buf} 4 / 8; Both {Buf, echo.State} without bulk 4+384024, or 8+384024 -> 384032. A function value (Hook {fn, U8} 8 / 16; Ptrs [fn; 2^29]: 2^31
//! at width 4, over 2^32-1 at width 8) is a pointer only by S-1371's example (the spec text names handles). The layout of an `Option` is not in the spec.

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
pub struct nest.State  // Affine; size 384028, bulk 0, align 4, bulk align 1
pub struct twin.State  // Affine; size 768052, bulk 0, align 4, bulk align 1
pub struct wide.State  // Affine; size 8008, bulk 0, align 8, bulk align 1
pub struct Rack  // Affine; size 768048, align 4
pub struct Chest  // Affine; size 384028, align 4";
const DAISY: &str = "pub struct echo.State  // Affine; size 24, bulk 384004, align 4, bulk align 4
pub struct nest.State  // Affine; size 32, bulk 384004, align 4, bulk align 4
pub struct twin.State  // Affine; size 56, bulk 768008, align 4, bulk align 4
pub struct wide.State  // Affine; size 12, bulk 8000, align 4, bulk align 8
pub struct Rack  // Affine; no size: E0819 at dsp.onsa:18:12
pub struct Chest  // Affine; no size: E0819 at util.onsa:2:12
pub struct Both  // Affine; no size: E0819 at util.onsa:6:12
pub struct Holder  // Affine; size 8, align 4
pub struct Pair  // Affine; size 12, align 4";
const BIG8: &str = "pub struct echo.State  // Affine; size 32, bulk 384004, align 8, bulk align 4
pub struct nest.State  // Affine; size 48, bulk 384004, align 8, bulk align 4
pub struct twin.State  // Affine; size 80, bulk 768008, align 8, bulk align 4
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
pub struct Ptrs  // Copy; size depends on the pointer width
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
            let h = std::fs::read_to_string(d.path(&format!("target/{target}/sz_{flow}.h"))).unwrap();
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

/// §12.4, §4.1, S-939, S-1338: three reasons of three codes beside the sizes in one run (`Ptrs` is over 2^32-1 bytes at width 8 only).
#[test]
fn u3_the_reasons_of_a_target_beside_the_sizes() {
    let common = "pub struct Huge  // Copy; no size: E0409 at m.onsa:1:12
pub struct Rack  // Affine; no size: E0819 at m.onsa:15:12
pub struct shout.State  // Affine; size 8, bulk 0, align 4, bulk align 1
pub struct Named  // Shared; no size: E0200 at m.onsa:18:12
pub struct Small  // Copy; size 4, align 4
pub struct calm.State  // Affine; size 8, bulk 0, align 4, bulk align 1\n";
    let big8 = "pub struct Ptrs  // Copy; no size: E0409 at m.onsa:16:12
pub struct bulky.State  // Affine; size 16, bulk 32, align 8, bulk align 4
pub struct Hook  // Copy; size 16, align 8";
    let daisy = "pub struct Ptrs  // Copy; size 2147483648, align 4
pub struct bulky.State  // Affine; size 12, bulk 32, align 4, bulk align 4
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

/// §15.3, §18.1, §18.2: `kind = "exe"` and `fp = "strict-ftz"` are an E0200 at the line of the value (`check` ends with 0); the E1103 of the edition
/// and the E1104 of a target with no `platform` come in one report. Exit code 2, no size.
#[test]
fn u3_the_mistakes_of_the_manifest_and_of_the_target_are_reported_with_exit_code_2() {
    let k = "[package]\nname = \"d\"\nedition = \"2026\"\n\n[targets.x]\nkind = \"exe\"\nplatform = \"host\"\n\n[targets.y]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\nfp = \"strict-ftz\"\n";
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
