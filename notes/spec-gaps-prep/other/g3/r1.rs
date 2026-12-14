pub struct P { a: f32, b: f32 }
#[repr(C)] pub struct R { a: f32, b: f32 }
pub enum E { A, B }
#[no_mangle] pub extern "C" fn f_struct(p: P) -> f32 { p.a }
#[no_mangle] pub extern "C" fn f_repr(p: R) -> f32 { p.a }
#[no_mangle] pub extern "C" fn f_enum(e: E) -> u32 { match e { E::A => 0, E::B => 1 } }
#[no_mangle] pub extern "C" fn f_tuple(x: f32) -> (f32, f32) { (x, x) }
#[no_mangle] pub extern "C" fn f_arr(x: [f32; 2]) -> f32 { x[0] }
#[no_mangle] pub extern "C" fn f_slice(x: &[f32]) -> f32 { x[0] }
#[no_mangle] pub extern "C" fn f_str(x: &str) -> u32 { x.len() as u32 }
#[no_mangle] pub extern "C" fn f_gen<T>(x: T) -> T { x }
#[no_mangle] pub extern "C" fn f_i64(x: i64) -> i64 { x }
#[no_mangle] pub extern "C" fn f_char(x: char) -> char { x }
