// S-1344 probe: Rust's next_up / next_down at 0 and MAX (no ULP distance in std)
fn main() {
    println!("0.0f32.next_up() = {:e} ({:#x})", 0.0f32.next_up(), 0.0f32.next_up().to_bits());
    println!("(-0.0f32).next_up() = {:e}", (-0.0f32).next_up());
    println!("0.0f32.next_down() = {:e} ({:#x})", 0.0f32.next_down(), 0.0f32.next_down().to_bits());
    println!("f32::MAX.next_up() = {}", f32::MAX.next_up());
    println!("bits(0.0) - bits(-0.0) as i64 = {}", (0.0f32.to_bits() as i64 - (-0.0f32).to_bits() as i64).abs());
}
