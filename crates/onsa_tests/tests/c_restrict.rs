//! Run when changing the C compiler or its version (§9.2, §13.4, §14.2):
//! cargo test -p onsa_tests --test c_restrict -- --ignored --nocapture
//! The benches cover `.down~(4)` in `downdelays` and `.up~(4)` in `upchain`.

use onsa_driver::{BuildOutput, Loaded, analyze_loaded, build_analyzed};
use onsa_tests::host::{Outcome, compare, driver, plan};
use onsa_tests::{c, case};
use std::path::Path;

fn build(mut loaded: Loaded) -> BuildOutput {
    let analyzed = analyze_loaded(&mut loaded).unwrap();
    let out = build_analyzed(&loaded, &analyzed, "host").unwrap();
    assert!(out.unit.source.contains("ONSA__RESTRICT"));
    out
}

// Use the bench's inputs, state and calls, but record every sample and status.
// Start with zero and one frame, then blocks of 63 and a short tail.
const BENCH: &str = r#"
#define main timed_main
#include "main.c"
#undef main
int main(void) {
    setup();
    if (start() != 0) return 1;
    for (uint32_t at = 0, n = 0; at < FRAMES; at += n, n = n ? 63 : 1) {
        if (at + n > FRAMES) n = FRAMES - at;
        int status = step(at, n);
        if (fwrite(&status, sizeof status, 1, stdout) != 1 || status) return 2;
    }
    return fwrite(bench_out, sizeof bench_out, 1, stdout) != 1;
}
"#;

fn check(name: &str, out: &BuildOutput, source: &str, plans: &[plan::SeqPlan]) -> usize {
    let dir = c::scratch_dir("onsa_test", "restrict");
    c::write_files(&dir, &out.files).unwrap();
    let main = dir.join("driver.c");
    std::fs::write(&main, source).unwrap();
    let exe = dir.join("run");
    let mut compared = 0;
    for item in ["c-clang", "c-gcc"] {
        let c::Check::Unit(tool) = c::item(item).unwrap().check else { unreachable!() };
        let mut baseline = Vec::new();
        for level in ["-O0", "-O2", "-O3", "-Os"] {
            let mut cmd = c::command(&tool, &out.settings.platform.cflags, &dir);
            if item == "c-gcc" {
                cmd.arg("-Wrestrict");
            }
            if level == "-O0" {
                cmd.arg("-DONSA__RESTRICT=");
            }
            if plans.is_empty() {
                cmd.arg("-I").arg(case::repo_root().join("tools/run_c").join(name));
            } else {
                cmd.arg(format!("-DONSA_PANIC_HANDLER={}", driver::PANIC_HANDLER));
            }
            cmd.arg(level).arg(dir.join(&out.files.last().unwrap().0)).arg(&main).arg("-o").arg(&exe).arg("-lm");
            let what = format!("{name} {item} {level}");
            c::compile(&mut cmd, &what).unwrap();
            let bytes = run(&exe, plans, tool.runner);
            assert!(!bytes.is_empty(), "{what}");
            if level == "-O0" {
                baseline = bytes;
            } else {
                assert_eq!(bytes.len(), baseline.len(), "{what}");
                if let Some(i) = bytes.iter().zip(&baseline).position(|(a, b)| a != b) {
                    panic!("{what} byte {i}: {} != {}", bytes[i], baseline[i]);
                }
                compared += bytes.len();
            }
        }
    }
    c::keep_or_remove(&dir, name);
    compared
}

fn run(exe: &Path, plans: &[plan::SeqPlan], runner: c::Runner) -> Vec<u8> {
    if plans.is_empty() {
        let done = c::run_program(exe, &[], runner, vec![], c::RUN_TIMEOUT).unwrap();
        assert!(done.status.unwrap().success(), "{}", done.stderr);
        return done.stdout;
    }
    let mut bytes = Vec::new();
    for (i, p) in plans.iter().enumerate() {
        let input = plan::input_bytes(p, p.steps.len());
        let done = c::run_program(exe, &[i.to_string()], runner, input, c::RUN_TIMEOUT).unwrap();
        let outcome = compare::outcome(p, &done, None).unwrap();
        assert!(matches!(outcome, Outcome::Passed { .. }), "{}: {outcome:?}", p.name);
        bytes.extend(done.stdout);
    }
    bytes
}

#[test]
#[ignore = "heavy: compare generated C across optimization levels and compilers"]
fn heavy_restrict() {
    onsa_diag::stack::run(|| {
        let root = case::repo_root();
        let mut compared = 0;
        for name in ["bulkdelays", "delays", "downdelays", "filters", "pardelays", "upchain", "voices", "whendelays"] {
            let out = build(onsa_driver::load(Some(&root.join("tools/run_c").join(name))).unwrap());
            if name == "bulkdelays" {
                let m = &out.module;
                assert!(m.flows.iter().any(|f| m.bulk_of(m.fn_(f.fns.init).ret).is_some()));
            }
            compared += check(name, &out, BENCH, &[]);
        }
        let paths = [
            "tests/host/poison.onsa",
            "tests/host/event_api_out_c.onsa",
            "tests/spec/flow_semantics/export_overlap_place.onsa",
        ];
        let (cases, errors) = case::collect_files(&root, &|p| paths.contains(&p));
        assert!(errors.is_empty(), "{errors:?}");
        assert_eq!(cases.len(), paths.len());
        for case in cases {
            let setup = case.setup.unwrap();
            let out = build(Loaded::from_input(setup.input).unwrap());
            let plans: Vec<_> = setup.test.host.iter().map(|s| plan::plan(s, &out.module).unwrap()).collect();
            assert!(!plans.is_empty());
            let program = driver::program(&out, &plans).unwrap();
            assert!(program.seqs.iter().all(Option::is_none));
            compared += check(&case.name, &out, &program.source, &plans);
        }
        assert!(compared > 0);
        eprintln!("heavy_restrict: {compared} bytes compared");
    });
}

// §13.4, §14.2, R-109. A state of zero bytes (never initialized) takes the
// early exits of `process` and `reset`. Restore a good snapshot after them.
// The word copy is a compiler regression probe outside the host contract.
// Struct assignment is within it (the restore itself: S-1429).
const RESTORE: &str = r#"
#ifdef ONE
#include "al_al.c"
#else
#include "al_al.h"
#endif
#include <stdio.h>
#include <string.h>
struct app { uint32_t n; _Alignas(AL_MIX_ALIGN) uint8_t m[AL_MIX_SIZE]; };
static struct app live, saved;
static struct app *volatile vl = &live, *volatile vs = &saved;
static void record(int status, const float *out) {
    printf("%d %g %g %g %g\n", status, out[0], out[1], out[2], out[3]);
}
int main(void) {
    float in[8] = {1,2,3,4,5,6,7,8}, out[8];
    struct app *x = vl, *y = vs;
    al_mix *s = (al_mix*)(void*)x->m, *t = (al_mix*)(void*)y->m;
    if (al_mix_init(t, NULL, 48000) || al_mix_process(t, in, out, 8)) return 1;
    record(al_mix_process(s, in, out, 4), out);
    *x = *y;
    record(al_mix_process(s, in, out, 4), out);
    memset(x, 0, sizeof *x);
    al_mix_reset(s);
    *x = *y;
    al_mix_reset(s);
    record(al_mix_process(s, in, out, 4), out);
    uint32_t *w = (uint32_t*)(void*)x->m, *v = (uint32_t*)(void*)y->m;
    memset(x, 0, sizeof *x);
    al_mix_reset(s);
    for (size_t i = 0; i < sizeof x->m / sizeof *w; i++) w[i] = v[i];
    al_mix_reset(s);
    record(al_mix_process(s, in, out, 4), out);

    struct snapshot { uint32_t n; _Alignas(AL_LAT_ALIGN) uint8_t m[AL_LAT_SIZE]; };
    static struct snapshot a, b;
    al_lat *p = (al_lat*)(void*)a.m, *q = (al_lat*)(void*)b.m;
    if (al_lat_init(p, NULL, 3) || al_lat_init(q, NULL, 11)) return 2;
    uint32_t first = al_lat_latency(p);
    a = b;
    printf("%u %u\n", first, al_lat_latency(p));
    return 0;
}
"#;

#[test]
#[ignore = "heavy: compare state restores in one translation unit and with LTO"]
fn heavy_state_fences() {
    use onsa_driver::{ManifestForm, ManifestSource, PackageInput};
    let src = "@export
pub flow mix(x: F32 at sample) -> F32 at sample {
  let n: U32 = prev~(^n) +% 1
  let y = x + (delay~(^y, 5) * 0.5) + (F32.from(n % 4) * 0.25)
  y
}
@export
@latency(seconds: 1.0)
pub flow lat(x: F32 at sample) -> F32 at sample { x }
";
    let manifest = ManifestSource {
        path: "onsa.toml".into(),
        form: ManifestForm::File,
        text: "[package]\nname = \"al\"\nedition = \"2026\"\n[export]\nprefix = \"al_\"\n\
               [targets.host]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\npanic = \"poison\"\n"
            .into(),
    };
    let input = PackageInput { manifest: Some(manifest), ..PackageInput::single_file("al.onsa", src) };
    let out = build(Loaded::from_input(input).unwrap());
    let dir = c::scratch_dir("onsa_test", "fences");
    c::write_files(&dir, &out.files).unwrap();
    let host = dir.join("host.c");
    std::fs::write(&host, RESTORE).unwrap();
    let exe = dir.join("run");
    for item in ["c-clang", "c-gcc"] {
        let c::Check::Unit(tool) = c::item(item).unwrap().check else { unreachable!() };
        let compile = |level: &str, lto: bool| {
            let mut cmd = c::command(&tool, &out.settings.platform.cflags, &dir);
            if lto {
                cmd.arg("-flto").arg(dir.join("al_al.c"));
            } else {
                cmd.arg("-DONE");
            }
            cmd.arg(level).arg(&host).arg("-o").arg(&exe).arg("-lm");
            c::compile(&mut cmd, item).unwrap();
            String::from_utf8(run(&exe, &[], tool.runner)).unwrap()
        };
        let baseline = compile("-O0", false);
        assert!(baseline.ends_with("3 11\n"), "{baseline}");
        for level in ["-O2", "-O3"] {
            for lto in [false, true] {
                assert_eq!(compile(level, lto), baseline, "{item} {level} lto={lto}");
            }
        }
    }
    c::keep_or_remove(&dir, "fences");
}
