//! Packages that one host links together, and what `panic = "reset"` does (spec §14.2 "C の名前は `prefix` と名前の最後の要素をつなげたもの", the table of the hooks "`void onsa_reset_hook(void)`" and
//! "`ONSA_PANIC_HANDLER`", "生成するファイルの名前は `<prefix><package>` を幹にする"; §9.2 table of `panic`; §15.3; R-121, R-107, S-95, S-92; W10-03 U3/t2). By hand from the text, in the form after W10-03 U3: an exported
//! function returns the status and writes the result to the last `T* out`. Not written, because the spec does not fix it: the C type of a scalar other than `uint32_t` and `float`, and the words of what the host prints
//! for a message. A `trap` and a `halt` are not run here.

use std::process::{Command, Output};

use crate::package_header_files::{built, manifest, package};
use crate::test_support::Dir;

/// A package that has the function `version` (the result `v`) and the flow `gain` (the input times `k`), the target `lib` of the host (a static library) with `extra` in its table.
fn lib_package(tag: &str, name: &str, prefix: &str, extra: &str, source: &str) -> Dir {
    let target = format!("\n[targets.lib]\nkind = \"staticlib\"\nplatform = \"host\"\n{extra}");
    let d = package(tag, &manifest(name, Some(prefix), &target), &[("main.onsa", source)]);
    built(&d, "lib");
    d
}

fn versioned(v: u32, k: &str) -> String {
    format!(
        "@export\npub fn version() -> U32 {{ {v} }}\n\n@export\npub flow gain(x: F32 at sample) -> F32 at sample {{ x * {k} }}\n"
    )
}

/// Compiles `text` as C11 with `-Wall -Wextra -Werror -pedantic`, the include paths `includes`, the files `inputs` and the flags `extra`, runs it: what it did.
fn compile_and_run(host: &Dir, text: &str, includes: &[String], inputs: &[String], extra: &[&str]) -> Output {
    let (src, exe) = (host.file("host.c", text), host.path("host"));
    let mut cc = Command::new("clang");
    cc.args(["-std=c11", "-O0", "-Wall", "-Wextra", "-Werror", "-pedantic"]).args(extra);
    for dir in includes {
        cc.arg("-I").arg(dir);
    }
    let made =
        cc.arg(&src).args(inputs).arg("-o").arg(&exe).output().unwrap_or_else(|e| panic!("clang is needed: {e}"));
    assert!(made.status.success(), "clang: {}", String::from_utf8_lossy(&made.stderr));
    Command::new(&exe).output().expect("run the host program")
}

/// One host: the headers of `pa` and `pb` (both with the function `version` and the flow `gain`) and of `rt` (the functions `reset_hook` and `param_info`, `panic = "reset"`), the type `onsa_param_info`
/// of `onsa.h` and the host's own `onsa_reset_hook`.
const LINKED_HOST: &str = r##"#include <stdio.h>
#include <stdlib.h>
#include "pa_pa.h"
#include "pb_pb.h"
#include "rt_rt.h"
void onsa_reset_hook(void) { _Exit(9); }
int main(void) {
  static union { double d; void* p; unsigned char b[PA_GAIN_SIZE + 1]; } ma;
  static union { double d; void* p; unsigned char b[PB_GAIN_SIZE + 1]; } mb;
  const onsa_param_info* kind_of_table = 0;
  float in[2] = { 2.0f, 4.0f }, oa[2] = { 0.0f, 0.0f }, ob[2] = { 0.0f, 0.0f };
  uint32_t a = 0, b = 0, h = 0, p = 0;
  int sa = pa_version(&a), sb = pb_version(&b), sh = rt_reset_hook(&h), sp = rt_param_info(&p);
  int ia = pa_gain_init((pa_gain*)ma.b, 0, 48000.0f), ib = pb_gain_init((pb_gain*)mb.b, 0, 48000.0f);
  int ra = pa_gain_process((pa_gain*)ma.b, in, oa, 2), rb = pb_gain_process((pb_gain*)mb.b, in, ob, 2);
  (void)kind_of_table;
  printf("pa %d %u\npb %d %u\nrt %d %u %d %u\n", sa, (unsigned)a, sb, (unsigned)b, sh, (unsigned)h, sp, (unsigned)p);
  printf("gain %d %d %g %g %d %d %g %g\n", ia, ra, (double)oa[0], (double)oa[1], ib, rb, (double)ob[0], (double)ob[1]);
  return 0;
}
"##;

/// R-121 (the two packages `pa` and `pb` of the default `onsa_` made one name), §14.2 ("生成するファイルの名前は `<prefix><package>` を幹にする": `pa_pa.h`, `libpa_pa.a`; "C の名前は `prefix` と…"), S-95: the packages
/// `pa` (`prefix = "pa_"`) and `pb` (`"pb_"`) have the same function and flow names; one host reads both headers and links both archives and calls both (`pa_version` 1, `pb_version` 2; the flows give the input times 0.5
/// and 2). The package `rt` (`"rt_"`, `panic = "reset"`) exports `reset_hook` and `param_info`: its names are `rt_reset_hook` and `rt_param_info`, which meet neither the type `onsa_param_info` nor the hook
/// `onsa_reset_hook` that the host defines. The calls return the status 0 and the results.
#[test]
fn packages_with_different_prefixes_link_into_one_host_and_the_runtime_names_do_not_meet_theirs() {
    let pa = lib_package("link_pa", "pa", "pa_", "", &versioned(1, "0.5"));
    let pb = lib_package("link_pb", "pb", "pb_", "", &versioned(2, "2.0"));
    let functions = "@export\npub fn reset_hook() -> U32 { 1 }\n\n@export\npub fn param_info() -> U32 { 2 }\n";
    let rt = lib_package("link_rt", "rt", "rt_", "panic = \"reset\"\n", functions);
    let host = Dir::bare("link_host");
    let includes: Vec<String> = [&pa, &pb, &rt].iter().map(|d| d.path("target/lib")).collect();
    let archives =
        [pa.path("target/lib/libpa_pa.a"), pb.path("target/lib/libpb_pb.a"), rt.path("target/lib/librt_rt.a")];
    let ran = compile_and_run(&host, LINKED_HOST, &includes, &archives, &[]);
    assert_eq!(ran.status.code(), Some(0), "{ran:?}");
    let want = "pa 0 1\npb 0 2\nrt 0 1 0 2\ngain 0 0 1 2 0 0 4 8\n";
    assert_eq!(String::from_utf8_lossy(&ran.stdout), want);
}

/// The host of `panic = "reset"`: the handler says `handler`, the hook says `reset` and ends the process with 7 (`_Exit`: nothing returns).
const RESET_HOST: &str = r##"#include <stdio.h>
#include <stdlib.h>
#include "fw_fw.h"
void host_panic(const char* msg, const char* file, uint32_t line) {
  (void)msg; (void)file; (void)line;
  fputs("handler\n", stdout);
  fflush(stdout);
}
void onsa_reset_hook(void) {
  fputs("reset\n", stdout);
  fflush(stdout);
  _Exit(7);
}
int main(void) {
  uint32_t r = 5u;
  int st = fw_boom(0u, &r);
  printf("boom0 %d %u\n", st, (unsigned)r);
  fflush(stdout);
  st = fw_boom(1u, &r);
  printf("returned %d\n", st);
  return 0;
}
"##;

/// §9.2 (the table of `panic`: `"reset"` "ファームウェアが用意する `onsa_reset_hook()` を呼んで機器をリセットする"), §14.2 (the table of the hooks: `ONSA_PANIC_HANDLER` is called at a panic, "その後で `panic` 設定の動作をする"), R-107, S-92:
/// with `panic = "reset"` an exported function that does not panic returns 0 and writes its result, and the call that panics calls the handler and then the hook (which ends the process with 7): the output is
/// `boom0 0 4294967295`, `handler`, `reset`, and the exit code is 7 (the call does not return).
#[test]
fn a_panic_with_the_reset_setting_calls_the_handler_and_then_the_hook() {
    let target = "\n[targets.src]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\npanic = \"reset\"\n";
    let source = "@export\npub fn boom(x: U32) -> U32 { x + 4294967295 }\n";
    let d = package("reset_order", &manifest("fw", Some("fw_"), target), &[("main.onsa", source)]);
    built(&d, "src");
    let host = Dir::bare("reset_order_host");
    let ran = compile_and_run(
        &host,
        RESET_HOST,
        &[d.path("target/src")],
        &[d.path("target/src/fw_fw.c")],
        &["-DONSA_PANIC_HANDLER=host_panic"],
    );
    assert_eq!(ran.status.code(), Some(7), "{ran:?}");
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "boom0 0 4294967295\nhandler\nreset\n");
}
