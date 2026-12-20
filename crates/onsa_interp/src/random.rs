//! One deterministic stream per test (§11.8). The sequence and distribution
//! are unspecified. Give each endpoint a chance even in very wide ranges.

use crate::FpMode;

#[derive(Clone, Copy)]
pub struct Rng(pub u64);

impl Rng {
    // SplitMix64.
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ (x >> 31)
    }

    pub fn u32_in(&mut self, lo: u32, hi: u32) -> u32 {
        let r = self.next();
        match r & 15 {
            0 => lo,
            1 => hi,
            _ => {
                let width = u64::from(hi - lo) + 1;
                lo + (((r >> 32) * width) >> 32) as u32
            }
        }
    }

    pub fn f32_in(&mut self, lo: f32, hi: f32, fp: FpMode) -> f32 {
        let r = self.next();
        match r & 15 {
            0 => lo,
            1 => hi,
            _ => {
                let u = (r >> 11) as f64 / (1u64 << 53) as f64;
                fp.narrow(lo as f64 + u * (hi as f64 - lo as f64)).clamp(lo, hi)
            }
        }
    }
}
