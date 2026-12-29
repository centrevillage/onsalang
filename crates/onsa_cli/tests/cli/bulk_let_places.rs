//! What `@mem(bulk)` moves, seen in `onsa interface --target` (M11-04 U0/t; spec §12.4, §11.6, §12.7; S-1543). The program is
//! tests/spec/flow_semantics/mem_bulk_let_places.onsa (its values are checked there) and a two-module one below. By hand (§12.4: `_bulk` (a pointer, 4 bytes here) first if the bulk region is not empty, the
//! fields at their natural alignment, two flags, rounded to 4; bulk is the aggregate fields named or qualified by a marked `let`, modifiers' fields included, a called flow's `State` and the hoists not):
//! block: bulk line.buf 36 + old 16 + table 32 + h.held 16 = 100; size 4 + line.w 4 + big.State 20 + 2 = 30 -> 32; with no bulk 36 + 4 + 16 + 32 + 20 + 16 + 2 = 126 -> 128.
//! when_prev: bulk w 8 + w.held 8; size 4 + _ran 1 + 2 = 7 -> 8. when_line: bulk l.buf 8 (its size has a Bool between fields of no fixed order, so only the bulk size). in_expression, with_at: 16 and 4 + w 4 + 2 -> 12.
//! mixed: the array of `prev~` 8, the scalar one stays: 4 + 4 + 2 -> 12. hoisted: delay 8, 4 + w 4 + hoist 32 + 2 = 42 -> 44. param_table, tabled: 32 and 4 + 2 -> 8. replicas: 2 * 8 and 4 + 2 * 4 + 2 -> 16.
//! nested: 4 * 8 and 4 + 4 * 4 + 2 -> 24. destructured: 8 + 8 and 4 + 4 + 2 -> 12. built_at_init: 16 + 12 and 8. slow_table (the held value, 16) and gather (the ring, whose length is not stated) have a phase counter
//! whose owner is not stated, so no size. embeds_at_init: the child (`tabled.State[g: init]`) is 4 + 2 -> 8 and its table moves too: 4 + 8 + 2 = 14 -> 16, bulk 32 (with no bulk 36 and 40). hist: old 16, 4 + 2 -> 8; outer: 4 + 8 + 2 -> 16 (with no bulk 20 and 24).

use crate::test_support;

use test_support::*;

const PLACES: &str = include_str!("../../../../tests/spec/flow_semantics/mem_bulk_let_places.onsa");
const LIB: &str = "pub flow hist(x: F32 at sample) -> F32 at sample {
  @mem(bulk) let old: [F32; 4] = prev~(^now)
  let now: [F32; 4] = [x, old[0], old[1], old[2]]
  old[3]
}
";
const OUTER: &str = "use lib.hist

@export
pub flow outer(x: F32 at sample) -> F32 at sample {
  let a = hist~(x)
  a
}
";

const MANIFEST: &str = "[package]
name = \"places\"
edition = \"2026\"

[export]
prefix = \"mbl_\"

[targets.bulk]
kind = \"source\"
lang = \"c\"
platform = \"thumbv7em-none-eabihf\"

[targets.bulk.memory]
bulk = true

[targets.off]
kind = \"source\"
lang = \"c\"
platform = \"thumbv7em-none-eabihf\"
";

fn interface(target: &str) -> String {
    let d = Dir::bare("bulk_let_places");
    d.write("onsa.toml", MANIFEST);
    d.write("places.onsa", PLACES);
    d.write("lib.onsa", LIB);
    d.write("outer.onsa", OUTER);
    let out = run(d.root(), &["interface", "--target", target]);
    assert_eq!(out.code, 0, "{target}: {}{}", out.stdout, out.stderr);
    out.stdout
}

/// The line of `<flow>.State` and the lines of its fields.
fn state<'a>(text: &'a str, flow: &str) -> (&'a str, Vec<&'a str>) {
    let head = format!("struct {flow}.State  //");
    let mut lines = text.lines().skip_while(|l| !l.trim_start().trim_start_matches("pub ").starts_with(&head));
    let line = lines.next().unwrap_or_else(|| panic!("no state of `{flow}`:\n{text}"));
    (line, lines.take_while(|l| l.starts_with("    ")).collect())
}

fn assert_sizes(text: &str, flow: &str, size: Option<u32>, bulk: u32) {
    let (line, _) = state(text, flow);
    assert!(line.contains(&format!(", bulk {bulk}, ")), "{flow}: bulk {bulk}: {line}");
    if let Some(size) = size {
        assert!(line.contains(&format!("; size {size}, ")), "{flow}: size {size}: {line}");
    }
}

/// The one line of the field `name` of `flow` is in the bulk region (`true`) or not.
fn assert_region(text: &str, flow: &str, name: &str, bulk: bool) {
    let (_, fields) = state(text, flow);
    let head = format!("{name}: ");
    let found: Vec<&&str> = fields.iter().filter(|l| l.trim_start().starts_with(&head)).collect();
    assert_eq!(found.len(), 1, "{flow}: one field `{name}`: {fields:#?}");
    assert_eq!(found[0].contains("// bulk"), bulk, "{flow}: {}", found[0]);
}

#[test]
fn named_prev_fields_move_to_bulk() {
    let d = Dir::bare("bulk_let_types");
    d.write("onsa.toml", MANIFEST);
    d.write(
        "types.onsa",
        "struct DelayLine { data: [F32; 2], pos: U32 }

pub flow history(x: F32 at sample) -> F32 at sample {
  @mem(bulk) let line = prev~(DelayLine { data: [x; 2], pos: 1 }, DelayLine { data: [0.0; 2], pos: 0 })
  @mem(bulk) let old = prev~(Some(x), None)
  match old {
    Some(v) => v,
    None => line.data[line.pos],
  }
}
",
    );
    let out = run(d.root(), &["interface", "--target", "bulk"]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    assert_region(&out.stdout, "history", "line", true);
    assert_region(&out.stdout, "history", "old", true);
}

#[test]
fn a_table_past_the_const_depth_limit_is_still_constant_for_placement() {
    let d = Dir::bare("bulk_let_deep");
    d.write("onsa.toml", MANIFEST);
    d.write(
        "deep.onsa",
        "fn dive(n: U32) -> U32 { if n == 0 { 0 } else { 1 + dive(n - 1) } }

pub flow deep(k: U32 at sample) -> U32 at sample {
  @mem(bulk) let table = [dive(128), 2]
  table[k % 2]
}
",
    );
    let out = run(d.root(), &["interface", "--target", "bulk"]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    assert!(out.stdout.contains("error[E0818]"), "{}", out.stdout);
    assert!(out.stdout.contains("this value is constant and has no state field"), "{}", out.stdout);
}

#[test]
fn hot_on_a_let_without_a_field_is_an_attribute_error() {
    let d = Dir::bare("hot_let");
    d.write(
        "hot.onsa",
        "pub flow f(x: F32 at sample) -> F32 at sample {\n  @mem(hot) let y = x * 2.0\n  y\n}\n\
         pub fn g(x: F32) -> F32 {\n  @mem(hot) let y = x * 2.0\n  y\n}\n",
    );
    let doc = doc_of(&run(d.root(), &["check", "--json", "hot.onsa"]));
    assert_eq!(diagnostics(&doc).len(), 2, "{doc}");
    for error in diagnostics(&doc) {
        assert_eq!(error["code"], "E0818");
        assert_eq!(error["found"], "@mem(hot)");
        assert!(str_of(error, "message").contains("@mem(hot)"), "{error}");
        assert!(notes_of(error).is_empty(), "{error}");
    }
}

#[test]
fn the_sizes_of_the_two_regions() {
    let text = interface("bulk");
    for (flow, size, bulk) in [
        ("block", Some(32), 100),
        ("when_prev", Some(8), 16),
        ("when_line", None, 8),
        ("in_expression", Some(12), 16),
        ("with_at", Some(12), 16),
        ("mixed", Some(12), 8),
        ("hoisted", Some(44), 8),
        ("tabled", Some(8), 32),
        ("param_table", Some(8), 32),
        ("slow_table", None, 16),
        ("replicas", Some(16), 16),
        ("nested", Some(24), 32),
        ("destructured", Some(12), 16),
        ("built_at_init", Some(8), 28),
        ("embeds_at_init", Some(16), 32),
        ("hist", Some(8), 16),
        ("outer", Some(16), 16),
    ] {
        assert_sizes(&text, flow, size, bulk);
    }
}

#[test]
fn the_region_of_each_field() {
    let text = interface("bulk");
    for (flow, name, bulk) in [
        ("block", "line.buf", true),
        ("block", "line.w", false),
        ("block", "old", true),
        ("block", "table", true),
        ("block", "h", false),
        ("block", "h.held", true),
        ("when_prev", "w", true),
        ("when_prev", "w.held", true),
        ("when_prev", "w._ran", false),
        ("when_line", "l.buf", true),
        ("when_line", "l.w", false),
        ("when_line", "l.held", false),
        ("when_line", "l._ran", false),
        ("mixed", "s.prev_0", true),
        ("mixed", "s.prev_1", false),
        ("hoisted", "y.delay_0.buf", true),
        ("hoisted", "y.delay_0.w", false),
        ("hoisted", "y._hoist_0", false),
        ("slow_table", "lf", true),
        ("slow_table", "lf.ramp4_0", false),
        ("gather", "g", false),
        ("gather", "g.frame4_0", false),
        ("gather", "g.frame4_0._gather_0_0", true),
        ("destructured", "a.delay_0.buf", true),
        ("destructured", "a.delay_0.w", false),
        ("destructured", "a.prev_0", true),
        ("embeds_at_init", "_out.tabled_0", false),
        ("hist", "old", true),
        ("outer", "a", false),
    ] {
        assert_region(&text, flow, name, bulk);
    }
}

#[test]
fn with_no_bulk_memory_every_field_is_in_the_fast_region() {
    let text = interface("off");
    assert!(!text.contains("// bulk"), "{text}");
    for (flow, size) in [("block", 128), ("embeds_at_init", 40), ("hist", 20), ("outer", 24)] {
        assert_sizes(&text, flow, Some(size), 0);
    }
}
