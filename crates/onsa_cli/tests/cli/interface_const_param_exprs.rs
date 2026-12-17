//! `onsa interface` prints a length or a const argument that is an expression of const parameters in its normal form (W9-08 U4, S-1303; the new §4.5: "診断と `onsa interface` にもその形で出す。
//! 項は次数の高い順、同じ次数は名前を宣言の順に並べた列の順で、累乗は積、係数は名前の後に書く"), and the text it prints, written back as the heading of a function, is the same type.

use crate::test_support::{Dir, ONSA};
use std::process::Command;

const SOURCE: &str = "pub fn dbl[const N: U32](a: [F32; N + N]) -> [F32; 2 * N] { a }
pub fn mix[const N: U32, const M: U32](a: [F32; 1 + M * N]) -> [F32; N * M + 1] { a }
pub fn squared[const N: U32](a: [F32; (N + 1) * (N + 1)]) -> [F32; N * N + N * 2 + 1] { a }
pub fn cube[const N: U32](a: [F32; N * N * N]) -> [F32; N * N * N] { a }
pub fn three[const N: U32, const M: U32, const K: U32](a: [F32; K * M + M * N + N * K + K + M * 2 + N * 3 + 5]) -> [F32; N * M + N * K + M * K + N * 3 + M * 2 + K + 5] { a }

pub struct Frame[const N: U32] {
  data: [F32; N * 2],
}

impl[const N: U32] Frame[N] {
  pub fn doubled(self) -> [F32; N * 4] {
    par i in 0 ..< N * 4 { self.data[i / 2] }
  }
}
";

const WANT: [&str; 6] = [
    "pub fn dbl[const N: U32](a: [F32; N * 2]) -> [F32; N * 2]",
    "pub fn mix[const N: U32, const M: U32](a: [F32; N * M + 1]) -> [F32; N * M + 1]",
    "pub fn squared[const N: U32](a: [F32; N * N + N * 2 + 1]) -> [F32; N * N + N * 2 + 1]",
    "pub fn cube[const N: U32](a: [F32; N * N * N]) -> [F32; N * N * N]",
    "pub fn three[const N: U32, const M: U32, const K: U32](a: [F32; N * M + N * K + M * K + N * 3 + M * 2 + K + 5]) -> [F32; N * M + N * K + M * K + N * 3 + M * 2 + K + 5]",
    "pub fn doubled(self) -> [F32; N * 4]",
];

fn printed_signatures(dir: &Dir) -> Vec<String> {
    let path = dir.0.join("g.onsa");
    std::fs::write(&path, SOURCE).unwrap();
    let out = Command::new(ONSA).arg("interface").arg(&path).output().expect("run onsa");
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let text = String::from_utf8(out.stdout).unwrap();
    text.lines().map(str::trim).filter(|l| l.starts_with("pub fn ")).map(String::from).collect()
}

#[test]
fn an_expression_of_const_parameters_is_printed_in_the_normal_form() {
    let dir = Dir::bare("interface_const_param_exprs");
    assert_eq!(printed_signatures(&dir), WANT);
}

#[test]
fn the_printed_signatures_read_back_as_the_same_types() {
    let dir = Dir::bare("interface_const_param_exprs_read_back");
    let lines = printed_signatures(&dir);
    // The five functions, each with its printed heading and the body `a`: the parameter and the result are one type.
    let source: String = lines[..5].iter().map(|l| format!("{l} {{ a }}\n\n")).collect();
    let path = dir.0.join("echo.onsa");
    std::fs::write(&path, source).unwrap();
    let out = Command::new(ONSA).arg("check").arg(&path).output().expect("run onsa");
    assert_eq!(out.status.code(), Some(0), "{out:?}");
}
