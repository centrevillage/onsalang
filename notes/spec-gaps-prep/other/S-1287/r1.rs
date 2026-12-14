#[derive(Debug, Clone, Copy)]
struct Env { attack: f32, release: f32 }
impl Default for Env { fn default() -> Self { Env { attack: 0.01, release: 0.1 } } }
fn env(gate: f32, e: Env) -> f32 { gate * e.attack + e.release }
fn main() {
    let a = env(1.0, Env { release: 0.2, attack: 0.05 });   // 順を入れ替えてよい
    let b = env(1.0, Env { attack: 0.05, ..Default::default() });
    let f: fn(f32, Env) -> f32 = env;                       // 関数値の型に名前は入らない
    println!("{a} {b} {}", f(1.0, Env::default()));
}
