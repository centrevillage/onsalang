//! State storage in generated C (§13.4, §14.2, §17.5, R-109).
//! By hand from the text: `acc` (`s = prev~(^s) + x`) on 1 2 3 4, 5 6 7 8 gives 1 3 6 10, 15 21 28 36; `echo` adds `delay~(x, 2)` (0 0, then the input 2 samples back): 1 3 7 12, 18 25 33 42; `pair` is two `echo~` (a nested state with a bulk
//! region in it) added: twice that. After `reset` on 1 1 1 1: 1 2 3 4, 1 2 4 5, 2 4 8 10; after a second `init` on 1 1: 1 2, 1 2, 2 4.

use std::process::Command;

use crate::package_header_files::{built, manifest, package};
use crate::test_support::Dir;

/// §13.4: the flags the generated C needs, and every warning of `-Wall -Wextra -pedantic` an error.
const FLAGS: [&str; 7] =
    ["-std=c11", "-ffp-contract=off", "-fno-fast-math", "-Wall", "-Wextra", "-pedantic", "-Werror"];

/// `host` compiled by `cc` with the flags of the promise, `extra` and the build directory of `target` on the include path, run: what it printed. A warning, or a run that does not end with 0, fails.
pub fn compile_and_run(d: &Dir, target: &str, cc: &str, extra: &[&str], host: &str) -> String {
    let tag = format!("{target}_{cc}");
    let (src, exe, dir) =
        (d.file(&format!("host_{tag}.c"), host), d.path(&format!("host_{tag}")), d.path(&format!("target/{target}")));
    let out = Command::new(cc).args(FLAGS).args(extra).args(["-I", &dir, &src, "-o", &exe]).output();
    let out = out.unwrap_or_else(|e| panic!("the C compiler `{cc}` is needed: {e}"));
    assert!(
        out.status.success(),
        "{cc} {extra:?} ({target}):\n{}",
        String::from_utf8_lossy(&out.stderr).chars().take(1500).collect::<String>()
    );
    let ran = Command::new(&exe).output().expect("run the host program");
    assert_eq!(ran.status.code(), Some(0), "{cc} ({target}): {ran:?}");
    String::from_utf8_lossy(&ran.stdout).into_owned()
}

const TARGETS: &str = "\n[targets.plain]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\n\n\
[targets.bulk]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\n\n[targets.bulk.memory]\nbulk = true\n";
const FLOWS: &str = "@export
pub flow acc(x: F32 at sample) -> F32 at sample {\n  let s = prev~(^s) + x\n  s\n}

@export
pub flow echo(x: F32 at sample) -> F32 at sample {\n  let s = prev~(^s) + x\n  @mem(bulk) let d = delay~(x, 2)\n  s + d\n}\n\n@export\npub flow pair(x: F32 at sample) -> F32 at sample {\n  let a = echo~(x)\n  let b = echo~(x)\n  a + b\n}\n";

/// Both states in `uint8_t` arrays (the bulk array has a byte more: no zero-sized array where `BULK_SIZE` is 0), filled with 0xAA before each `init`.
const HOST: &str = r#"#include <stdio.h>
#include <string.h>
#include "al_pkg.c"
static _Alignas(AL_ACC_ALIGN) uint8_t acc_mem[AL_ACC_SIZE];
static _Alignas(AL_ECHO_ALIGN) uint8_t echo_mem[AL_ECHO_SIZE];
static _Alignas(AL_ECHO_BULK_ALIGN) uint8_t echo_bulk[AL_ECHO_BULK_SIZE + 1];
static _Alignas(AL_PAIR_ALIGN) uint8_t pair_mem[AL_PAIR_SIZE];
static _Alignas(AL_PAIR_BULK_ALIGN) uint8_t pair_bulk[AL_PAIR_BULK_SIZE + 1];
static float y[4];
static al_acc* acc = (al_acc*)acc_mem;
static al_echo* echo = (al_echo*)echo_mem;
static al_pair* pair = (al_pair*)pair_mem;
#define RUN(p, in, n) do { \
  int st = al_##p##_process(p, in, y, n); \
  printf(#p " %d:", st); \
  for (uint32_t i = 0; i < n; i++) printf(" %g", (double)y[i]); \
  printf("\n"); \
} while (0)
static void start(void) {
  memset(acc_mem, 0xAA, sizeof acc_mem);
  memset(echo_mem, 0xAA, sizeof echo_mem);
  memset(echo_bulk, 0xAA, sizeof echo_bulk);
  memset(pair_mem, 0xAA, sizeof pair_mem);
  memset(pair_bulk, 0xAA, sizeof pair_bulk);
  printf("init %d %d %d\n", al_acc_init(acc, NULL, 48000.0f), al_echo_init(echo, echo_bulk, 48000.0f),
         al_pair_init(pair, pair_bulk, 48000.0f));
}
int main(void) {
  const float a[4] = {1, 2, 3, 4}, b[4] = {5, 6, 7, 8}, c[4] = {1, 1, 1, 1};
  start();
  RUN(acc, a, 4); RUN(echo, a, 4); RUN(pair, a, 4); RUN(acc, b, 4); RUN(echo, b, 4); RUN(pair, b, 4);
  al_acc_reset(acc); al_echo_reset(echo); al_pair_reset(pair);
  RUN(acc, c, 4); RUN(echo, c, 4); RUN(pair, c, 4);
  start();
  RUN(acc, c, 2); RUN(echo, c, 2); RUN(pair, c, 2);
  return 0;
}
"#;
const WANT: &str = "init 0 0 0\nacc 0: 1 3 6 10\necho 0: 1 3 7 12\npair 0: 2 6 14 24\nacc 0: 15 21 28 36\necho 0: 18 25 33 42\n\
pair 0: 36 50 66 84\nacc 0: 1 2 3 4\necho 0: 1 2 4 5\npair 0: 2 4 8 10\ninit 0 0 0\nacc 0: 1 2\necho 0: 1 2\npair 0: 2 4\n";

fn alias_package(tag: &str) -> Dir {
    package(tag, &manifest("pkg", Some("al_"), TARGETS), &[("main.onsa", FLOWS)])
}

/// §13.4, §14.2, §17.5, R-109: a host with the states in `uint8_t` arrays, in a target with no bulk region (`echo` holds its delay) and in one with (`echo` splits it into the bulk array, `acc` has none),
/// runs `init`, `process`, `reset` and a second `init` at `-O2` with the values above, and the generated C and the host have no warning (clang, gcc-15).
#[test]
fn a_state_in_a_uint8_array_runs_with_and_without_a_bulk_region_at_o2() {
    let d = alias_package("alias_storage");
    for target in ["plain", "bulk"] {
        built(&d, target);
        for cc in ["clang", "gcc-15"] {
            assert_eq!(compile_and_run(&d, target, cc, &["-O2"], HOST), WANT, "{cc} ({target})");
        }
    }
}

/// §13.4, §14.2: enumerate the API table, including any new entry that takes state.
#[test]
fn public_state_accesses_are_fenced() {
    use onsa_core::export::{ApiName::*, ExportNames, plan};
    use onsa_driver::{Loaded, ManifestForm, ManifestSource, PackageInput, analyze_loaded, build_analyzed};

    // The address as an input and `memory` make the fence: no run of a host in the contract tells the first.
    let runtime = include_str!("../../../../runtime/c/onsa__runtime.h");
    assert!(runtime.contains("#define ONSA__FENCE(p) __asm__ volatile(\"\" : : \"r\"(p) : \"memory\")\n"));

    let src = format!(
        "{FLOWS}
@export
@latency(samples: 3)
pub flow big(m: U32 at event) -> U32 at event {{
  if m > 5 {{ Some(m) }} else {{ None }}
}}
"
    );
    for mode in ["poison", "trap"] {
        let targets = TARGETS.replace(
            "platform = \"host\"",
            &format!("platform = \"host\"\npanic = \"{mode}\"\nprovides = [\"Alloc\"]"),
        );
        let input = PackageInput {
            manifest: Some(ManifestSource {
                path: "onsa.toml".into(),
                text: manifest("pkg", Some("al_"), &targets),
                form: ManifestForm::File,
            }),
            ..PackageInput::single_file("main.onsa", &src)
        };
        let mut loaded = Loaded::from_input(input).unwrap();
        let analyzed = analyze_loaded(&mut loaded).unwrap();
        let out = build_analyzed(&loaded, &analyzed, "bulk").unwrap();
        let mut errors = vec![];
        let names = ExportNames::checked(&analyzed.analysis, out.prefix.as_deref(), true, &mut errors);
        assert!(errors.is_empty());
        let api = plan(&out.module, out.settings.panic, names);
        let c = &out.unit.source;
        let h = &out.unit.headers[0].1;
        let mut total = 0;
        for flow in &api.flows {
            let state = format!("{}* s", flow.name(State));
            for name in flow.names() {
                let call = format!(" {name}(");
                if !h.lines().any(|l| l.contains(&call) && l.contains(&state)) {
                    continue;
                }
                let body = c.split_once(&call).unwrap().1.split_once('{').unwrap().1;
                let end = if body.starts_with('\n') { "\n}" } else { "}" };
                let body = body.split_once(end).unwrap().0.trim();
                if name == flow.name(Free) {
                    // It reads the bulk address only, and the state ends here.
                    let reads = usize::from(flow.bulk.is_some());
                    assert_eq!(body.matches("s->").count(), reads, "{name}: {body}");
                    assert_eq!(body.matches("ONSA__FENCE(s);\n  free(s->").count(), reads, "{name}: {body}");
                    total += reads;
                    continue;
                }
                if name == flow.name(Latency) && flow.latency.is_none() {
                    continue;
                }
                let bulk = name == flow.name(Init) && flow.bulk.is_some();
                let fence = if bulk { "ONSA__FENCE(s); ONSA__FENCE(bulk);" } else { "ONSA__FENCE(s);" };
                assert!(body.starts_with(fence), "{name}: {body}");
                let mut exits = 0;
                for (at, _) in body.match_indices("return") {
                    assert!(body[..at].trim_end().ends_with(fence), "{name}: {body}");
                    exits += 1;
                }
                if name == flow.name(Reset) {
                    assert!(body.ends_with(fence), "{name}: {body}");
                    exits += 1;
                }
                assert!(exits > 0, "{name}");
                total += exits + 1;
            }
        }
        // Four flows, one with latency, two whose `_free` reads the bulk address.
        // Poison adds init and process failure exits.
        assert_eq!(total, 4 * (8 + 2 * usize::from(mode == "poison")) + 2 + 2);
        assert_eq!(c.matches("ONSA__FENCE(s)").count(), total);
        assert_eq!(c.matches("ONSA__FENCE(bulk)").count(), if mode == "poison" { 6 } else { 4 });
    }
}
