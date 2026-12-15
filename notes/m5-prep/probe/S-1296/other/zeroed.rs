// S-1296: `vec![T::default(); n]` and `std::mem::zeroed` in Rust.
#![allow(dead_code)]

#[derive(Clone, Copy, Debug, PartialEq)]
enum Mode { Off, Low, High }
impl Default for Mode { fn default() -> Mode { Mode::High } }

#[derive(Clone, Copy, Debug, PartialEq)]
#[repr(u8)]
enum Odd { A = 1, B = 2 }

#[derive(Clone, Copy, Debug, Default, PartialEq)]
struct Mix { gain: f32, on: bool, n: i32 }

fn inc(x: u32) -> u32 { x + 1 }

fn main() {
    let v = vec![Mode::default(); 2];
    println!("vec![Mode::default(); 2] = {:?}", v);
    let v: Vec<Mix> = vec![Mix::default(); 2];
    println!("vec![Mix::default(); 2] = {:?}", v);
    // char has no zero-free problem but implements Default ('\0').
    println!("char::default() = {:?}", char::default());
    // Option<u8>: Default is None.
    println!("Option::<u8>::default() = {:?}", Option::<u8>::default());

    unsafe {
        let m: Mode = std::mem::zeroed();
        println!("zeroed::<Mode>() = {:?}", m);
        let c: char = std::mem::zeroed();
        println!("zeroed::<char>() = {:?}", c);
        let o: Option<u8> = std::mem::zeroed();
        println!("zeroed::<Option<u8>>() = {:?}", o);
    }
    let case = std::env::args().nth(1).unwrap_or_default();
    unsafe {
        match case.as_str() {
            "fn" => { let f: fn(u32) -> u32 = std::mem::zeroed(); println!("fn returned {}", f as usize); }
            "ref" => { let f: &u32 = std::mem::zeroed(); println!("ref returned {:p}", f); }
            "optfn" => { let f: Option<fn(u32) -> u32> = std::mem::zeroed(); println!("Option<fn> = None: {}", f.is_none()); }
            "odd" => { let f: Odd = std::mem::zeroed(); println!("Odd returned {}", f as u8); }
            _ => {}
        }
    }
    let _ = inc;
}
