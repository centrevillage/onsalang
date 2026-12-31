//! The JavaScript of the AudioWorklet wrapper that `onsa build` writes beside the `.wasm` of a `kind = "wasm-worklet"` target (spec
//! §14.4, §14.2, §18.1; S-1488 (1)(6)(7), S-1491 (2); M6-04 U3a/t). What the JavaScript does is in the cases of
//! `crates/onsa_tests/tests/data/worklet/`.
//!
//! Only the names of the JavaScript and the optional preview page are public.

use serde_json::Value;

use crate::package_header_files::{SRC_TARGET, built, manifest, package, read};
use crate::test_support::*;

const WEB: &str = "\n[targets.web]\nkind = \"wasm-worklet\"\n";

/// A flow that the wrapper takes, and a function.
const LOADED: &str = "@export
pub flow tone(x: F32 at sample, @param(min: 0.0, max: 1.0, default: 0.5) amount: F32 at param) -> F32 at sample {
  x * amount
}

@export
pub fn version() -> U32 { 2 }
";

/// Five flows that the wrapper does not take. `f64_in` has an `F64` input and an `F64` parameter (the input is told), `four` 4
/// channels out, `both` 4 channels out and an `F64` parameter (the output is told), `f64_knob` an `F64` parameter.
const ONLY_WASM: &str = "@export
pub flow f64_in(x: F64 at sample, @param(min: 0.0, max: 1.0, default: 0.0) g: F64 at param) -> F32 at sample {
  if x > g { 1.0 } else { 0.0 }
}

@export
pub flow four(x: F32 at sample) -> [F32; 4] at sample {
  [x, x, x, x]
}

@export
pub flow both(x: F32 at sample, @param(min: 0.0, max: 1.0, default: 0.0) g: F64 at param) -> [F32; 4] at sample {
  let y = if g > 0.0 { x } else { 0.0 }
  [y, y, y, y]
}

@export
pub flow f64_knob(x: F32 at sample, @param(min: 0.0, max: 1.0, default: 0.0) g: F64 at param) -> F32 at sample {
  if g > 0.0 { x } else { 0.0 }
}

pub struct Band {
  @param(id: \"gain\", min: 0.0, max: 1.0, default: 0.0)
  g: F64,
}

@export
pub flow grouped(b: [Band; 2] at param) -> F32 at sample { F32.from(b[0].g) }
";

const NOTES: [(&str, &str); 5] = [
    ("f64_in", "the input `x` is `F64` (the wrapper takes `F32`)"),
    ("four", "the output `out` has 4 channels (the wrapper takes 1 or 2)"),
    ("both", "the output `out` has 4 channels (the wrapper takes 1 or 2)"),
    ("grouped", "the parameter `b.0.g` is `F64`"),
    ("f64_knob", "the parameter `g` is `F64`"),
];

fn voice(tag: &str, files: &[(&str, &str)]) -> Dir {
    package(tag, &manifest("voice", Some("vc_"), WEB), files)
}

fn product(d: &Dir, name: &str) -> Option<Vec<u8>> {
    std::fs::read(d.path(&format!("target/web/{name}"))).ok()
}

fn listed(d: &Dir) -> Vec<String> {
    let report: Value = serde_json::from_str(&read(d, "web", "onsa_build.json")).expect("onsa_build.json is JSON");
    array_of(&report, "files").iter().map(|f| f.as_str().expect("a file is a string").to_string()).collect()
}

/// S-1488 (8), §14.4, §15.3, §18.2: only a build with the flag writes and lists the page.
#[test]
fn html_is_opt_in_reproducible_and_left_in_place() {
    let src = LOADED.replace("default:", "label: \"</ScRiPt><b>\", default:");
    let d = voice("wrapper_html", &[("fx.onsa", &src)]);
    let name = "vc_voice.html";
    let plain = || {
        let out = built(&d, "web");
        assert!(!out.stdout.contains(name));
        assert!(!listed(&d).iter().any(|f| f == name));
    };
    plain();
    assert!(product(&d, name).is_none());
    let preview = || {
        let out = run(d.root(), &["build", "--target", "web", "--html", &d.arg()]);
        assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
        let files = listed(&d);
        for file in ["vc_voice.wasm", "vc_voice.js", name] {
            assert!(files.iter().any(|f| f == file), "{files:?}");
            assert!(out.stdout.lines().any(|l| l.trim() == file), "{}", out.stdout);
        }
        read(&d, "web", name)
    };
    let page = preview();
    assert!(!page.is_empty() && !page.contains("</ScRiPt><b>"));
    assert!(preview() == page);
    plain();
    assert!(read(&d, "web", name) == page);
}

#[test]
fn html_needs_a_wasm_worklet_target() {
    let d = package("wrapper_html_src", &manifest("voice", Some("vc_"), SRC_TARGET), &[("fx.onsa", LOADED)]);
    let out = run(d.root(), &["build", "--target", "src", "--html", &d.arg()]);
    assert_eq!(out.code, 2, "{}{}", out.stdout, out.stderr);
    assert!(out.stderr.contains("--html") && out.stderr.contains("wasm-worklet"), "{}", out.stderr);
    assert!(!d.root().join("target/src").exists());
}

/// The lines that tell of a flow that is not in the wrapper.
fn notes(out: &Out) -> Vec<String> {
    let lines = out.stdout.lines().chain(out.stderr.lines());
    lines.filter(|l| l.contains("is in the .wasm only")).map(|l| l.trim().to_string()).collect()
}

fn assert_notes(out: &Out) {
    let mut got = notes(out);
    let mut want: Vec<String> = NOTES
        .iter()
        .map(|(flow, why)| format!("note: `fx.{flow}` is in the .wasm only, not in the wrapper: {why}"))
        .collect();
    got.sort();
    want.sort();
    assert_eq!(got, want, "{}{}", out.stdout, out.stderr);
}

/// The flows that are only in the `.wasm` have their C functions there (§14.4: every `@export` item).
fn assert_in_the_wasm(d: &Dir) {
    let module = product(d, "vc_voice.wasm").expect("vc_voice.wasm");
    for (flow, _) in NOTES {
        let name = format!("vc_{flow}_process");
        assert!(module.windows(name.len()).any(|w| w == name.as_bytes()), "no {name} in the module");
    }
}

/// S-1488 (1), §14.2 (the stem `<prefix><package>`), §18.1 (`files`): `vc_voice.js` is written beside `vc_voice.wasm` and both are
/// listed; with every flow in the wrapper there is no note.
#[test]
fn the_build_writes_the_js_beside_the_wasm_and_lists_it() {
    let d = voice("wrapper_one", &[("fx.onsa", LOADED)]);
    let out = built(&d, "web");
    let js = product(&d, "vc_voice.js").expect("vc_voice.js");
    assert!(!js.is_empty(), "an empty vc_voice.js");
    let files = listed(&d);
    for name in ["vc_voice.wasm", "vc_voice.js"] {
        assert!(files.iter().any(|f| f == name), "{name} is not listed: {files:?}");
    }
    assert_eq!(notes(&out), Vec::<String>::new());
}

/// S-1488 (7): a flow that the wrapper does not take does not stop the build (exit code 0); each is told once, with the first
/// reason of its inputs, outputs and parameters, and is in the `.wasm`.
#[test]
fn flows_that_the_wrapper_does_not_take_are_told_and_the_build_goes_on() {
    let d = voice("wrapper_notes", &[("fx.onsa", ONLY_WASM), ("tone.onsa", LOADED)]);
    let out = built(&d, "web");
    assert_notes(&out);
    assert!(product(&d, "vc_voice.js").is_some(), "no vc_voice.js");
    assert_in_the_wasm(&d);
}

/// S-1488 (7): so does a package none of whose flows the wrapper takes.
#[test]
fn a_package_of_such_flows_only_writes_both_files() {
    let d = voice("wrapper_none", &[("fx.onsa", ONLY_WASM)]);
    let out = built(&d, "web");
    assert_notes(&out);
    assert!(product(&d, "vc_voice.js").is_some(), "no vc_voice.js");
    assert_in_the_wasm(&d);
}

/// S-1491 (2) ("関数だけのパッケージは書く"): a package of exported functions only writes the `.js` too.
#[test]
fn a_package_of_functions_only_writes_the_js() {
    let d = voice("wrapper_fns", &[("fx.onsa", "@export\npub fn version() -> U32 { 2 }\n")]);
    let out = built(&d, "web");
    assert!(product(&d, "vc_voice.js").is_some(), "no vc_voice.js");
    assert_eq!(notes(&out), Vec::<String>::new());
}

/// §15.3 ("onsa.lock が同じなら…生成するファイル…は同一"): a second build, and the build of the same package at another place, give the same
/// bytes of the `.js`.
#[test]
fn the_same_sources_give_the_same_js() {
    let files = [("fx.onsa", ONLY_WASM), ("tone.onsa", LOADED)];
    let d = voice("wrapper_same_a", &files);
    built(&d, "web");
    let first = product(&d, "vc_voice.js").expect("vc_voice.js");
    built(&d, "web");
    assert!(product(&d, "vc_voice.js").as_ref() == Some(&first), "a second build gave other bytes");
    let other = voice("wrapper_same_at_a_longer_place", &files);
    built(&other, "web");
    assert!(product(&other, "vc_voice.js").as_ref() == Some(&first), "another place gave other bytes");
}

/// S-1491 (2): with no `@export` item no file of the module or of the wrapper is written.
#[test]
fn a_package_without_export_items_writes_no_js() {
    let d = voice("wrapper_no_export", &[("fx.onsa", "pub fn f() -> I32 { 1 }\n")]);
    built(&d, "web");
    assert!(product(&d, "vc_voice.js").is_none(), "a vc_voice.js was written");
    let files = listed(&d);
    assert!(!files.iter().any(|f| f == "vc_voice.js"), "{files:?}");
}

/// Integer knobs on both sides of 2^24 (S-1500, R-710): `AudioParam` is a 32-bit float.
const LIMITS: &str = "pub struct Reg {
  @param(min: 0, max: 16777217, default: 0)
  bits: U32,
}

@export
pub flow u32_whole(@param(min: 0, max: 4294967295, default: 0) n: U32 at param) -> F32 at sample { F32.from(n) }

@export
pub flow i32_below(@param(min: -16777217, max: 0, default: 0) n: I32 at param) -> F32 at sample { F32.from(n) }

@export
pub flow i32_above(@param(min: 0, max: 16777217, default: 0) n: I32 at param) -> F32 at sample { F32.from(n) }

@export
pub flow u32_both(@param(min: 16777217, max: 16777218, default: 16777217) n: U32 at param) -> F32 at sample {
  F32.from(n)
}

@export
pub flow i32_both(@param(min: -33554432, max: -16777217, default: -16777217) n: I32 at param) -> F32 at sample {
  F32.from(n)
}

@export
pub flow stepped(@param(min: 0, max: 33554432, step: 1048576, default: 0) n: I32 at param) -> F32 at sample {
  F32.from(n)
}

@export
pub flow in_array(@param(min: 0, max: 16777217, default: [0, 0]) n: [I32; 2] at param) -> F32 at sample {
  F32.from(n[1])
}

@export
pub flow in_struct(r: [Reg; 2] at param) -> F32 at sample { F32.from(r[1].bits) }

@export
pub flow second(
  @param(min: 0, max: 8, default: 1) a: U32 at param,
  @param(min: 0, max: 16777217, default: 0) b: U32 at param,
) -> F32 at sample {
  F32.from(a) + F32.from(b)
}

@export
pub flow at_limit(@param(min: -16777216, max: 16777216, default: 0) n: I32 at param) -> F32 at sample { F32.from(n) }
";

const OVER: [&str; 9] =
    ["u32_whole", "i32_below", "i32_above", "u32_both", "i32_both", "stepped", "in_array", "in_struct", "second"];

/// The page of `LIMITS`; `__OVER__` is the C name and the reason that the build told, of each flow of `OVER`.
const LIMITS_PAGE: &str = r#"
module.exports = async ({ createNode, context, render, errors, assert }) => {
  for (const [name, why] of Object.entries(__OVER__)) {
    await assert.rejects(createNode(context, name), (e) => {
      assert.ok(e.message.includes(why), `${name}: no "${why}" in: ${e.message}`);
      return true;
    });
  }
  const node = await createNode(context, "vc_at_limit");
  const out = await render(node, { frames: 128, params: { n: -16777216 } });
  assert.deepEqual(out[0][0], Array(128).fill(-16777216));
  assert.equal(errors.length, 0, String(errors));
};
"#;

/// §14.4 "載る flow": an integer knob with a `min` or a `max` beyond 2^24 keeps its flow out of the wrapper; the build tells the
/// flow and a reason (the words are not fixed) and succeeds, the flow is in the `.wasm`, and `createNode` fails with that reason.
#[test]
fn integer_knobs_beyond_2_24_keep_a_flow_out_of_the_wrapper() {
    let d = voice("wrapper_limits", &[("fx.onsa", LIMITS)]);
    let out = run(d.root(), &["build", "--target", "web", "--html", &d.arg()]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    let lines = notes(&out);
    assert_eq!(lines.len(), OVER.len(), "{lines:?}");
    let module = product(&d, "vc_voice.wasm").expect("vc_voice.wasm");
    let mut reasons = serde_json::Map::new();
    for flow in OVER {
        let head = format!("note: `fx.{flow}` is in the .wasm only, not in the wrapper: ");
        let why: Vec<&str> = lines.iter().filter_map(|l| l.strip_prefix(&head)).collect();
        assert!(why.len() == 1 && !why[0].is_empty(), "{flow}: {lines:?}");
        reasons.insert(format!("vc_{flow}"), Value::from(why[0]));
        let name = format!("vc_{flow}_process");
        assert!(module.windows(name.len()).any(|w| w == name.as_bytes()), "no {name} in the module");
    }
    let page = d.path("page.js");
    std::fs::write(&page, LIMITS_PAGE.replace("__OVER__", &Value::Object(reasons).to_string())).expect("write page.js");
    let node = std::process::Command::new("node")
        .arg(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../onsa_tests/src/worklet.js"))
        .arg(&page)
        .arg(d.path("target/web/vc_voice.js"))
        .output()
        .expect("node");
    assert!(
        node.status.success(),
        "{}{}",
        String::from_utf8_lossy(&node.stdout),
        String::from_utf8_lossy(&node.stderr)
    );
}
