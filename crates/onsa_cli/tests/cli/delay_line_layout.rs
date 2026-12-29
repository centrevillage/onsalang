//! `std.dsp.DelayLine` seen from the commands (M11-04 U1/t; S-1519, S-1543; spec §12.4, §12.7, `spec/tools.md` §4; the doc comment of `DelayLine`).
//! The values are checked by tests/spec/std_parts/delay_line.onsa.
//!
//! - The shapes the doc comment does not call "may copy" (it names two: a reading of `old` written after the `push`, and an array of lines pushed at once) get no copy note
//!   from `onsa build` in the hand-written source: the plain form, the feedback loop, `tap` / `read` / `read4` of one line, a push in an arm of `if` and of `match`,
//!   one line per channel in a `par`, and the two forms with `@mem(bulk)`. One flow with a copy of 2 KiB every sample is the control: its note shows that notes are printed.
//! - The two forms of the doc comment with `@mem(bulk)` put the line in the bulk region (`onsa interface --target`): the fields are `tape.prev_0` (the `prev~` inside the
//!   `let`, spec §11.6) and `old`. The size of a `DelayLine` is not fixed by the doc, so only a bound is asked: bulk holds at least the 48000 `F32` of the line.

use crate::test_support::{Dir, run};

const MANIFEST: &str = "[package]
name = \"lines\"
edition = \"2026\"

[export]
prefix = \"dl_\"

[targets.c]
kind = \"source\"
lang = \"c\"
platform = \"host\"

[targets.bulk]
kind = \"source\"
lang = \"c\"
platform = \"thumbv7em-none-eabihf\"

[targets.bulk.memory]
bulk = true
";

const SOURCE: &str = "use std.dsp.DelayLine

const ROW: [F32; 512] = [1.0; 512]

rt fn row(x: U32) -> F32 {
  let a = ROW // control
  a[x % 512]
}

@export
pub flow control(x: U32 at sample) -> F32 at sample {
  row(x)
}

@export
pub flow plain(x: F32 at sample, @param(min: 1.0, max: 40000.0, default: 100.0) d1: F32 at param, @param(min: 1.0, max: 40000.0, default: 100.0) d2: F32 at param) -> F32 at sample {
  let tape: DelayLine[F32, 48000] = prev~(^tape).push(x)
  0.5 * tape.read(d1) + 0.5 * tape.read(d2)
}

@export
pub flow feedback(x: F32 at sample, @param(min: 1.0, max: 40000.0, default: 100.0) d: F32 at param) -> F32 at sample {
  let old: DelayLine[F32, 48000] = prev~(^tape)
  let y = old.read(d - 1.0)
  let tape = old.push(x + 0.5 * y)
  y
}

@export
pub flow many(x: F32 at sample, @param(min: 1.0, max: 40000.0, default: 100.0) d: F32 at param) -> F32 at sample {
  let tape: DelayLine[F32, 48000] = prev~(^tape).push(x)
  tape.tap(100) + tape.tap(200) + tape.read4(d) + tape.read4(d + 1.0) + tape.read((d as F64) * 2.0)
}

@export
pub flow frozen(x: F32 at sample, hold: Bool at sample, @param(min: 1.0, max: 40000.0, default: 100.0) d: F32 at param) -> F32 at sample {
  let old: DelayLine[F32, 48000] = prev~(^tape)
  let tape = if hold { old } else { old.push(x) }
  tape.read(d)
}

@export
pub flow chosen(x: F32 at sample, mode: U32 at sample, @param(min: 1.0, max: 40000.0, default: 100.0) d: F32 at param) -> F32 at sample {
  let old: DelayLine[F32, 48000] = prev~(^tape)
  let tape = match mode {
    0 => old.push(x),
    1 => old.push(-x),
    _ => old,
  }
  tape.read(d)
}

flow channel(x: F32 at sample, d: F32 at param) -> F32 at sample {
  let tape: DelayLine[F32, 48000] = prev~(^tape).push(x)
  tape.read(d)
}

@export
pub flow channels(x: F32 at sample, @param(min: 1.0, max: 40000.0, default: 100.0) d: F32 at param) -> [F32; 2] at sample {
  par i in 0 ..< 2 { channel~(x * (1.0 + F32.from(i)), d) }
}

@export
pub flow bulk_plain(x: F32 at sample, @param(min: 1.0, max: 40000.0, default: 100.0) d1: F32 at param, @param(min: 1.0, max: 40000.0, default: 100.0) d2: F32 at param) -> F32 at sample {
  @mem(bulk) let tape: DelayLine[F32, 48000] = prev~(^tape).push(x)
  0.5 * tape.read(d1) + 0.5 * tape.read(d2)
}

@export
pub flow bulk_feedback(x: F32 at sample, @param(min: 1.0, max: 40000.0, default: 100.0) d: F32 at param) -> F32 at sample {
  @mem(bulk) let old: DelayLine[F32, 48000] = prev~(^tape)
  let y = old.read(d - 1.0)
  let tape = old.push(x + 0.5 * y)
  y
}
";

fn package(name: &str) -> Dir {
    let d = Dir::bare(name);
    d.write("onsa.toml", MANIFEST);
    d.write("lines.onsa", SOURCE);
    d
}

/// The only note that names a source line is that of the control, for both targets.
#[test]
fn the_shapes_the_doc_does_not_call_may_copy_get_no_copy_note() {
    let d = package("delay_line_notes");
    let line = SOURCE.lines().position(|l| l.ends_with("// control")).expect("the control") + 1;
    let at = format!("note: lines.onsa:{line}:");
    for target in ["c", "bulk"] {
        let out = run(d.root(), &["build", "--target", target, "--out", &d.path(target), &d.arg()]);
        assert_eq!(out.code, 0, "{target}: {}{}", out.stdout, out.stderr);
        let notes: Vec<&str> = out.stdout.lines().filter(|l| l.starts_with("note:") && l.contains(".onsa:")).collect();
        assert_eq!(notes.len(), 1, "{target}: {notes:#?}");
        assert!(notes[0].starts_with(&at), "{target}: {notes:#?}");
    }
}

/// The number after `key ` in the line of a state.
fn number(line: &str, key: &str) -> u32 {
    let rest = line.split(&format!("{key} ")).nth(1).unwrap_or_else(|| panic!("no `{key}`: {line}"));
    rest.chars()
        .take_while(char::is_ascii_digit)
        .collect::<String>()
        .parse()
        .unwrap_or_else(|_| panic!("`{key}`: {line}"))
}

#[test]
fn the_bulk_forms_of_the_doc_put_the_line_in_bulk_memory() {
    let d = package("delay_line_bulk");
    let out = run(d.root(), &["interface", "--target", "bulk"]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    for (flow, field) in [("bulk_plain", "tape.prev_0"), ("bulk_feedback", "old")] {
        let head = format!("struct {flow}.State  //");
        let mut lines =
            out.stdout.lines().skip_while(|l| !l.trim_start().trim_start_matches("pub ").starts_with(&head));
        let state = lines.next().unwrap_or_else(|| panic!("no state of `{flow}`:\n{}", out.stdout));
        assert!(number(state, ", bulk") >= 48000 * 4, "{state}");
        assert!(number(state, "; size") <= 64, "{state}");
        let name = format!("{field}: ");
        let fields: Vec<&str> =
            lines.take_while(|l| l.starts_with("    ")).filter(|l| l.trim_start().starts_with(&name)).collect();
        assert_eq!(fields.len(), 1, "{flow}: one field `{field}`:\n{}", out.stdout);
        assert!(fields[0].contains("// bulk"), "{flow}: {}", fields[0]);
    }
}
