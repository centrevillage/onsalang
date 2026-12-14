pub struct P { a: f32, b: u32 }
pub enum E { A, B }
#[no_mangle] pub extern "C" fn f1(p: P) -> f32 { p.a }
#[no_mangle] pub extern "C" fn f2(e: E) -> u32 { match e { E::A => 0, E::B => 1 } }
#[no_mangle] pub extern "C" fn f3(t: (f32, f32)) -> f32 { t.0 }
#[no_mangle] pub extern "C" fn f4(a: [f32; 2]) -> f32 { a[0] }
#[no_mangle] pub extern "C" fn f5(s: &[f32]) -> f32 { s[0] }
#[no_mangle] pub extern "C" fn f6(s: &str) -> usize { s.len() }
#[no_mangle] pub extern "C" fn f7(c: char) -> u32 { c as u32 }
