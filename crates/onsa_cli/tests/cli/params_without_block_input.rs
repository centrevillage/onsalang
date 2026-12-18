//! The C API of a flow that has no `block` input has no `params` (W10-02 U2a/t; spec §14.2 "`block` の入力の無い flow は `_params`・`_params_default` を持たず、`_process` は `params` を取らない" and the table of
//! the names, §11.6 the rule of the numbers, §11.7 `@param` and `@host` are the inputs of `block`, S-112). By hand from the text; no golden. A flow with a `block` input keeps `<p>_params`, `<p>_params_default` and the
//! `params` of `process`, and a call in another form is an error of the C compile (§14.2). Not written, because they are of other works: the `init` of a flow with an `init` input (U2b), the names of the arguments of
//! `process` and the tables of a flow with no `block` input (`_param_info`, `_param_index`; W10-03), the wrapper of an exported fn (W10-03).

use std::process::Command;

use crate::package_header_files::{
    SRC_TARGET, build, built, codes_of, compile, compiles_in_c99_and_cpp11, manifest, package, read,
};
use crate::test_support::Dir;

/// Says that `text` does not compile as C99 with `-pedantic -Werror` (the header of the package read; the call is in the wrong form).
fn rejected_in_c99(d: &Dir, what: &str, text: &str) {
    let (ok, _) = compile(d, "src", "clang", "-std=c99", "bad.c", text);
    assert!(!ok, "{what} compiled with clang -std=c99:\n{text}");
}

/// `text` with `from` put `to` (`from` is in it).
fn changed(text: &str, from: &str, to: &str) -> String {
    assert!(text.contains(from), "no `{from}` in\n{text}");
    text.replace(from, to)
}

/// Compiles `text` as C11 with the C source `target/src/<stem>.c` of the package, runs it and gives what it printed (its exit code is 0).
fn run_c(d: &Dir, stem: &str, text: &str) -> String {
    let (src, exe, include) = (d.file("run.c", text), d.path("run"), d.path("target/src"));
    let unit = format!("{include}/{stem}.c");
    let cc = Command::new("clang")
        .args(["-std=c11", "-O1", "-I", &include, &src, &unit, "-o", &exe])
        .output()
        .unwrap_or_else(|e| panic!("the C compiler `clang` is needed: {e}"));
    assert!(cc.status.success(), "clang: {}", String::from_utf8_lossy(&cc.stderr));
    let ran = Command::new(&exe).output().expect("run the program");
    assert_eq!(ran.status.code(), Some(0), "{ran:?}");
    String::from_utf8_lossy(&ran.stdout).trim().to_string()
}

/// A flow with a `sample` input and no `block` input: `tn_gain` in the header `tn_tone.h`.
const GAIN: &str = "@export\npub flow gain(x: F32 at sample) -> F32 at sample { x * 0.5 }\n";

fn tone(tag: &str) -> Dir {
    let d = package(tag, &manifest("tone", Some("tn_"), SRC_TARGET), &[("main.onsa", GAIN)]);
    built(&d, "src");
    d
}

/// Reads the header twice and calls `init`, `process` and `reset` in the form of the signature (no `params`); `x * 0.5` of 1, 2, -4, 0.5 is 0.5, 1, -2, 0.25 (exact in `F32`).
const CALL_GAIN: &str = "#include <stdio.h>
#include \"tn_tone.h\"
#include \"tn_tone.h\"
int main(void) {
  static union { double align; unsigned char bytes[TN_GAIN_SIZE]; } mem;
  tn_gain* s = (tn_gain*)mem.bytes;
  float in[4] = {1.0f, 2.0f, -4.0f, 0.5f};
  float out[4] = {7.0f, 7.0f, 7.0f, 7.0f};
  if (tn_gain_init(s, 0, 48000.0f) != 0) return 1;
  if (tn_gain_process(s, in, out, 4) != 0) return 2;
  tn_gain_reset(s);
  printf(\"%g %g %g %g\\n\", out[0], out[1], out[2], out[3]);
  return 0;
}
";

/// §14.2 ("`block` の入力の無い flow は `_params`・`_params_default` を持たず、`_process` は `params` を取らない"; the table: "`<p>_params` … `block` の入力と `init` の入力。その入力のある flow だけ", "`<p>_params_default` …
/// `block` の入力のある flow だけ"), S-112: `gain` has no `tn_gain_params` (the name is in the header neither as a type nor as `tn_gain_params_default`), and the C99 and C++11 program that calls it with no `params` compiles; a call
/// with an argument for `params` does not ("シグネチャと違う呼び出しは C のコンパイルの誤りになる").
#[test]
fn a_flow_with_no_block_input_has_no_params_and_its_process_takes_none() {
    let d = tone("params_none");
    let header = read(&d, "src", "tn_tone.h");
    assert!(!header.contains("tn_gain_params"), "tn_gain_params (or _default) is in tn_tone.h:\n{header}");
    for declared in ["tn_gain_init(", "tn_gain_reset(", "tn_gain_process("] {
        assert!(header.contains(declared), "tn_tone.h declares {declared}:\n{header}");
    }
    compiles_in_c99_and_cpp11(&d, "src", CALL_GAIN);
    let process = "tn_gain_process(s, in, out, 4)";
    rejected_in_c99(&d, "an argument for params", &changed(CALL_GAIN, process, "tn_gain_process(s, 0, in, out, 4)"));
}

/// §14.2 as above, run: the C source that `build` writes and the program of `CALL_GAIN` linked as C11 give `x * 0.5` (§11.6: each sample is the product with 0.5) and the return code 0 of `init` and `process`.
#[test]
fn a_flow_with_no_block_input_runs_through_a_process_with_no_params() {
    let d = tone("params_none_run");
    assert_eq!(run_c(&d, "tn_tone", CALL_GAIN), "0.5 1 -2 0.25");
}

/// A package of two modules: `gain` (`dsp`) has a `block` input, `half` and `quarter` (`fx`) have none; `quarter` calls `gain` with a constant for its `block` input, which does not give `quarter` a `block` input.
fn mix(tag: &str) -> Dir {
    let dsp = "@export
pub flow gain(x: F32 at sample, @param(min: 0.0, max: 1.0, default: 0.5) amount: F32 at block) -> F32 at sample { x * amount }
";
    let fx = "use dsp.gain

@export
pub flow half(x: F32 at sample) -> F32 at sample { x * 0.5 }

@export
pub flow quarter(x: F32 at sample) -> F32 at sample { gain~(x, 0.25) }
";
    let d = package(tag, &manifest("mix", Some("mx_"), SRC_TARGET), &[("dsp.onsa", dsp), ("fx.onsa", fx)]);
    built(&d, "src");
    d
}

/// Each flow is called in the form of its own signature: `gain` with `params` (the field `amount`, set from `params_default`), `half` and `quarter` with none.
const CALL_MIX: &str = "#include \"mx_mix.h\"
int main(void) {
  static unsigned char g[MX_GAIN_SIZE], h[MX_HALF_SIZE], q[MX_QUARTER_SIZE];
  float in[4] = {1.0f, 2.0f, -4.0f, 0.5f}, out[4];
  mx_gain_params p;
  mx_gain_params_default(&p);
  p.amount = 0.5f;
  if (mx_gain_init((mx_gain*)g, 0, 48000.0f) != 0) return 1;
  if (mx_half_init((mx_half*)h, 0, 48000.0f) != 0) return 2;
  if (mx_quarter_init((mx_quarter*)q, 0, 48000.0f) != 0) return 3;
  if (mx_gain_process((mx_gain*)g, &p, in, out, 4) != 0) return 4;
  if (mx_half_process((mx_half*)h, in, out, 4) != 0) return 5;
  if (mx_quarter_process((mx_quarter*)q, in, out, 4) != 0) return 6;
  return 0;
}
";

/// §14.2 (the same rule, per flow), §11.6: in one package the flow with a `block` input has `mx_gain_params`, `mx_gain_params_default` and the `params` of `mx_gain_process`, the two flows with none have no `mx_half_params` and no
/// `mx_quarter_params` and their `process` takes none; the program that calls each in its own form compiles in C99 and C++11, and `gain` called with no `params` and `half` called with one do not.
#[test]
fn a_package_with_flows_of_both_kinds_gives_each_the_form_of_its_signature() {
    let d = mix("params_mixed");
    let header = read(&d, "src", "mx_mix.h");
    for declared in ["mx_gain_params_default(", "mx_gain_process(", "mx_half_process(", "mx_quarter_process("] {
        assert!(header.contains(declared), "mx_mix.h declares {declared}:\n{header}");
    }
    for absent in ["mx_half_params", "mx_quarter_params"] {
        assert!(!header.contains(absent), "{absent} is in mx_mix.h:\n{header}");
    }
    compiles_in_c99_and_cpp11(&d, "src", CALL_MIX);
    for (what, from, to) in [
        ("gain with no params", "mx_gain_process((mx_gain*)g, &p, in,", "mx_gain_process((mx_gain*)g, in,"),
        ("half with an argument for params", "mx_half_process((mx_half*)h, in,", "mx_half_process((mx_half*)h, 0, in,"),
    ] {
        rejected_in_c99(&d, what, &changed(CALL_MIX, from, to));
    }
}

/// §11.7 ("`block` の入力に `@host(<種類>)` を付けると、export でも `@param` が要らず"; "C の `<p>_params_default` は `@host` の欄を既定の値にし"; `tempo` is `F64` and 120.0 by default), §14.2: a flow whose only `block` input is a
/// `@host` has `<p>_params` with the field `bpm`, `<p>_params_default` that writes 120.0 into it, and a `process` that takes `params`. `x * bpm / 120.0` of 1, 2, 3, 4 at `bpm` 60 is 0.5, 1, 1.5, 2 (exact).
#[test]
#[ignore = "W10-08: `@host` (the attribute and the defaults of its fields; with W10-02 U2a the Params of a flow whose only block input is a @host) (§11.7, §14.2)"]
fn a_flow_with_only_a_host_block_input_has_params_and_process_takes_them() {
    let flow = "@export\npub flow follow(x: F64 at sample, @host(tempo) bpm: F64 at block) -> F64 at sample { x * bpm / 120.0 }\n";
    let d = package("params_host", &manifest("hosty", Some("hy_"), SRC_TARGET), &[("main.onsa", flow)]);
    built(&d, "src");
    let header = read(&d, "src", "hy_hosty.h");
    for declared in ["hy_follow_params", "hy_follow_params_default(", "hy_follow_process("] {
        assert!(header.contains(declared), "hy_hosty.h declares {declared}:\n{header}");
    }
    let call = "#include <stdio.h>
#include \"hy_hosty.h\"
int main(void) {
  static union { double align; unsigned char bytes[HY_FOLLOW_SIZE]; } mem;
  hy_follow* s = (hy_follow*)mem.bytes;
  hy_follow_params p;
  double in[4] = {1.0, 2.0, 3.0, 4.0}, out[4];
  hy_follow_params_default(&p);
  if (p.bpm != 120.0) return 1;
  p.bpm = 60.0;
  if (hy_follow_init(s, 0, 48000.0f) != 0) return 2;
  if (hy_follow_process(s, &p, in, out, 4) != 0) return 3;
  printf(\"%g %g %g %g\\n\", out[0], out[1], out[2], out[3]);
  return 0;
}
";
    compiles_in_c99_and_cpp11(&d, "src", call);
    assert_eq!(run_c(&d, "hy_hosty", call), "0.5 1 1.5 2");
}

/// A flow `t` with no `block` input and the exported functions `t_params` and `t_params_default`.
const T_AND_FNS: &str = "@export\npub flow t(x: F32 at sample) -> F32 at sample { x }\n\n@export\npub fn t_params() -> U32 { 1 }\n\n@export\npub fn t_params_default() -> U32 { 2 }\n";

/// §14.2 (the table: the flow `t` with no `block` input does not make `pk_t_params` or `pk_t_params_default`; "パッケージの中で、この表から作る全ての名前と export した関数の名前のどれかが重なると、ビルドで E1011"): the
/// build of `t` beside the functions with those names is no E1011 and reports nothing, and its header reads in C99 and C++11 (the names are the functions of the package only).
#[test]
fn a_function_named_like_the_params_of_a_flow_with_no_block_input_is_no_clash() {
    let d = package("params_no_clash", &manifest("pk", Some("pk_"), SRC_TARGET), &[("main.onsa", T_AND_FNS)]);
    built(&d, "src");
    let header = read(&d, "src", "pk_pk.h");
    for declared in ["pk_t_process(", "pk_t_params(", "pk_t_params_default("] {
        assert!(header.contains(declared), "pk_pk.h declares {declared}:\n{header}");
    }
    compiles_in_c99_and_cpp11(&d, "src", "#include \"pk_pk.h\"\n#include \"pk_pk.h\"\nint main(void) { return 0; }\n");
}

/// §14.2 (the same table and E1011): the names that a flow does make are still E1011 against a function of that name. The flow `u` has a `block` input (`pk_u_params`, `pk_u_params_default`), `t` has none
/// (`pk_t_init` and the other names of a flow are made for every flow): each build ends with exit code 1 and the one E1011.
#[test]
fn a_function_named_like_a_name_the_flow_makes_is_an_e1011() {
    let u = "@export\npub flow u(x: F32 at sample, @param(min: 0.0, max: 1.0, default: 0.5) k: F32 at block) -> F32 at sample { x * k }\n";
    let t = "@export\npub flow t(x: F32 at sample) -> F32 at sample { x }\n";
    for (tag, flow, function) in
        [("u_params", u, "u_params"), ("u_params_default", u, "u_params_default"), ("t_init", t, "t_init")]
    {
        let src = format!("{flow}\n@export\npub fn {function}() -> U32 {{ 1 }}\n");
        let d = package(&format!("clash_{tag}"), &manifest("pk", Some("pk_"), SRC_TARGET), &[("main.onsa", &src)]);
        let out = build(&d, "src");
        assert_eq!(out.code, 1, "{tag}: {}{}", out.stdout, out.stderr);
        assert_eq!(codes_of(&out), ["E1011"], "{tag}: {}{}", out.stdout, out.stderr);
    }
}
