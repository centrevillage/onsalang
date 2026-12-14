fn env(gate: f32, attack: f32, release: f32) -> f32 { gate * attack + release }
fn main() { println!("{}", env(gate: 1.0, attack: 0.1, release: 0.2)); }
