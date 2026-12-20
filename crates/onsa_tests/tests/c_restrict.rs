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
            let plans: Vec<_> = setup.test.host.iter().map(|s| plan::plan(s, &out).unwrap()).collect();
            assert!(!plans.is_empty());
            let program = driver::program(&out, &plans);
            assert!(program.seqs.iter().all(Option::is_none));
            compared += check(&case.name, &out, &program.source, &plans);
        }
        assert!(compared > 0);
        eprintln!("heavy_restrict: {compared} bytes compared");
    });
}
