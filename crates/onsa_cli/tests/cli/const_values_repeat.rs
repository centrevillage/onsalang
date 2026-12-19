//! The lines of the evaluated `const`s in `onsa dump --core` (W9-13 C1c, spec §6.6): a constant whose array has the same value in every
//! element (length 2 or more) is written as the repetition `[x; n]` (the form of the `Repeat` of an expression, as `let a = [0; 4]` in a body), whatever the
//! element is (a scalar, a struct, an array: a nested one repeats at each level) and however the constant is made (a literal list, a repetition,
//! a call of a function, a read of another constant). The other values keep their text: an array with one element that differs, a length 1
//! (nothing repeats), `0.0` and `-0.0` in one array (two values, §3.4: the bits tell them apart), an empty array, and the expressions of a function body.
//!
//! The package is the one source below; every test reads the one `dump --core` of it (one run, one directory) and compares the line of a constant.
//! - `the_arrays_of_one_value_are_written_as_a_repetition`: the scalar, struct, nested, length 2 and computed rows.
//! - `an_array_of_one_value_in_another_value_is_a_repetition`: a struct field, an enum, a tuple, a NaN (the same rule at the other places).
//! - `the_other_values_keep_their_text`: the control rows, which are the same before and after.

use std::sync::OnceLock;

use crate::test_support::{Dir, run};

const SRC: &str = "pub struct Pt {
  x: I32,
  y: I32,
}

pub struct Frame {
  a: [U8; 3],
  k: U8,
}

pub enum Mode {
  Off,
  On(U8),
}

pub const S_SAME: [F32; 4] = [1.5, 1.5, 1.5, 1.5]
pub const S_ONE_OFF: [F32; 4] = [1.5, 1.5, 2.5, 1.5]
pub const S_LEN1: [F32; 1] = [1.5]
pub const S_LEN2: [U8; 2] = [7, 7]
pub const S_ZEROS: [F32; 3] = [0.0, -0.0, 0.0]
pub const S_NEGZ: [F32; 3] = [-0.0, -0.0, -0.0]
pub const S_PT: [Pt; 3] = [Pt { x: 1, y: 2 }, Pt { x: 1, y: 2 }, Pt { x: 1, y: 2 }]
pub const S_PT_OFF: [Pt; 3] = [Pt { x: 1, y: 2 }, Pt { x: 1, y: 3 }, Pt { x: 1, y: 2 }]
pub const S_NEST: [[U8; 2]; 3] = [[1, 2], [1, 2], [1, 2]]
pub const S_NEST_ROWS: [[U8; 3]; 2] = [[5, 5, 5], [5, 5, 5]]
pub const S_NEST_OFF: [[U8; 2]; 2] = [[5, 5], [5, 6]]
pub const S_REP: [U8; 5] = [9; 5]
pub const S_REP_INNER: [[U8; 2]; 2] = [[3; 2]; 2]
pub const S_COMP: [U32; 4] = make4()
pub const S_COMP_OFF: [U32; 4] = make_off()
pub const S_READ: [U8; 2] = S_LEN2
pub const S_BOOL: [Bool; 3] = [true, true, true]
pub const S_EMPTY: [F32; 0] = []

pub const NAN3: [F32; 3] = [F32.NAN, F32.NAN, F32.NAN]
pub const NAN_OFF: [F32; 2] = [F32.NAN, 0.0]
pub const FRAME: Frame = Frame { a: [1, 1, 1], k: 1 }
pub const FRAMES: [Frame; 2] = [Frame { a: [1, 1, 1], k: 1 }, Frame { a: [1, 1, 1], k: 1 }]
pub const MODES: [Mode; 3] = [Mode.On(4), Mode.On(4), Mode.On(4)]
pub const OFFS: [Mode; 2] = [Mode.Off, Mode.Off]
pub const TUPS: [(U8, Bool); 3] = [(1, true), (1, true), (1, true)]

fn make4() -> [U32; 4] {
  var a = [0; 4]
  for i in 0 ..< 4 {
    a[i] = 6
  }
  a
}

fn make_off() -> [U32; 4] {
  var a = [0; 4]
  for i in 0 ..< 4 {
    a[i] = 6
  }
  a[3] = 7
  a
}

pub fn lit() -> [U8; 3] {
  [4, 4, 4]
}

pub fn rep() -> [U8; 3] {
  [4; 3]
}
";

const MANIFEST: &str = "[package]\nname = \"demo\"\nedition = \"2026\"\n";

/// The text of `onsa dump --core` of the package, made once.
fn dump() -> &'static str {
    static DUMP: OnceLock<String> = OnceLock::new();
    DUMP.get_or_init(|| {
        let d = Dir::bare("const_values_repeat");
        d.write("onsa.toml", MANIFEST);
        d.write("m.onsa", SRC);
        let out = run(d.root(), &["dump", "--core", "."]);
        assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
        out.stdout
    })
    .as_str()
}

/// The line of the constant `m.<name>` (its text from `const m.<name>: ` to the end of the line).
fn line_of(name: &str) -> &'static str {
    let head = format!("const m.{name}: ");
    let found: Vec<&str> = dump().lines().filter(|l| l.starts_with(&head)).collect();
    assert_eq!(found.len(), 1, "the line of `{name}` in the dump: {found:?}");
    found[0]
}

/// The lines of the function `m.<name>` (from its head to the line before its closing `}`).
fn body_of(name: &str) -> Vec<&'static str> {
    let head = format!("fn m.{name}() ");
    let lines: Vec<&'static str> = dump().lines().collect();
    let at =
        lines.iter().position(|l| l.starts_with(&head)).unwrap_or_else(|| panic!("the function {name} in the dump"));
    lines[at..].iter().copied().take_while(|l| *l != "}").collect()
}

fn expect(rows: &[(&str, &str)]) {
    for (name, line) in rows {
        assert_eq!(line_of(name), *line, "the line of `{name}`");
    }
}

#[test]
fn the_arrays_of_one_value_are_written_as_a_repetition() {
    expect(&[
        // a scalar element, and a length 2
        ("S_SAME", "const m.S_SAME: [F32; 4] = [1.5:F32; 4]"),
        ("S_LEN2", "const m.S_LEN2: [U8; 2] = [7:U8; 2]"),
        ("S_BOOL", "const m.S_BOOL: [Bool; 3] = [true; 3]"),
        // -0.0 in every element is one value (the same bits)
        ("S_NEGZ", "const m.S_NEGZ: [F32; 3] = [-0.0:F32; 3]"),
        // a struct element
        ("S_PT", "const m.S_PT: [m.Pt; 3] = [m.Pt { x: 1:I32, y: 2:I32 }; 3]"),
        // a nested array: the rows are equal (the outer repeats), and a row of one value (the inner repeats)
        ("S_NEST", "const m.S_NEST: [[U8; 2]; 3] = [[1:U8, 2:U8]; 3]"),
        ("S_NEST_ROWS", "const m.S_NEST_ROWS: [[U8; 3]; 2] = [[5:U8; 3]; 2]"),
        // written as a repetition in the source: the same text
        ("S_REP", "const m.S_REP: [U8; 5] = [9:U8; 5]"),
        ("S_REP_INNER", "const m.S_REP_INNER: [[U8; 2]; 2] = [[3:U8; 2]; 2]"),
        // made by a call of a function, and read from another constant
        ("S_COMP", "const m.S_COMP: [U32; 4] = [6:U32; 4]"),
        ("S_READ", "const m.S_READ: [U8; 2] = [7:U8; 2]"),
    ]);
}

#[test]
fn an_array_of_one_value_in_another_value_is_a_repetition() {
    expect(&[
        // an array in a field of a struct, and the struct as an element of an array
        ("FRAME", "const m.FRAME: m.Frame = m.Frame { a: [1:U8; 3], k: 1:U8 }"),
        ("FRAMES", "const m.FRAMES: [m.Frame; 2] = [m.Frame { a: [1:U8; 3], k: 1:U8 }; 2]"),
        // an enum and a tuple as the element
        ("MODES", "const m.MODES: [m.Mode; 3] = [m.Mode.On(4:U8); 3]"),
        ("OFFS", "const m.OFFS: [m.Mode; 2] = [m.Mode.Off; 2]"),
        ("TUPS", "const m.TUPS: [(U8, Bool); 3] = [(1:U8, true); 3]"),
        // a NaN is one value (§3.4: any NaN behaves the same)
        ("NAN3", "const m.NAN3: [F32; 3] = [NaN:F32; 3]"),
    ]);
}

#[test]
fn the_other_values_keep_their_text() {
    expect(&[
        // one element differs: at the end of a scalar array, in a struct, in the second row
        ("S_ONE_OFF", "const m.S_ONE_OFF: [F32; 4] = [1.5:F32, 1.5:F32, 2.5:F32, 1.5:F32]"),
        (
            "S_PT_OFF",
            "const m.S_PT_OFF: [m.Pt; 3] = [m.Pt { x: 1:I32, y: 2:I32 }, m.Pt { x: 1:I32, y: 3:I32 }, m.Pt { x: 1:I32, y: 2:I32 }]",
        ),
        ("S_NEST_OFF", "const m.S_NEST_OFF: [[U8; 2]; 2] = [[5:U8; 2], [5:U8, 6:U8]]"),
        ("S_COMP_OFF", "const m.S_COMP_OFF: [U32; 4] = [6:U32, 6:U32, 6:U32, 7:U32]"),
        ("NAN_OFF", "const m.NAN_OFF: [F32; 2] = [NaN:F32, 0.0:F32]"),
        // a length 1 has nothing to repeat, and an empty array has no element
        ("S_LEN1", "const m.S_LEN1: [F32; 1] = [1.5:F32]"),
        ("S_EMPTY", "const m.S_EMPTY: [F32; 0] = []"),
        // 0.0 and -0.0 are two values
        ("S_ZEROS", "const m.S_ZEROS: [F32; 3] = [0.0:F32, -0.0:F32, 0.0:F32]"),
    ]);
}

/// The expressions of a function body are not values: a list of equal elements stays a list, and `[x; n]` stays a repetition.
#[test]
fn the_expressions_of_a_function_body_keep_their_text() {
    assert_eq!(body_of("lit"), ["fn m.lit() -> [U8; 3] sret {", "  [4:U8, 4:U8, 4:U8]"]);
    assert_eq!(body_of("rep"), ["fn m.rep() -> [U8; 3] sret {", "  [4:U8; 3]"]);
    assert_eq!(
        body_of("make4"),
        [
            "fn m.make4() -> [U32; 4] sret a {",
            "  no_fill a",
            "  let a: [U32; 4] = [0:U32; 4]",
            "  for i in 0:U32..4:U32 {",
            "    a[known i] = 6:U32",
            "  }",
            "  a"
        ]
    );
}
