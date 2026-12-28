//! Scenes shared by the order and backward-reference tests.

/// A scene: `init` with `n` (when `frames` is `None`), or `init` then a `process` of `frames` frames of `k` and `ki`.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Scene {
    n: u32,
    k: u32,
    ki: i32,
    frames: Option<usize>,
}

impl Scene {
    pub fn name(&self) -> String {
        match self.frames {
            None => format!("n{}_init", self.n),
            Some(f) => format!("n{}_k{}_ki{}_f{f}", self.n, self.k, self.ki),
        }
    }

    pub fn text(&self, xs: &str) -> String {
        let init = format!("fa.init(fa.Config {{ n: {} }}, 8.0)", self.n);
        let Some(f) = self.frames else { return format!("test \"{}\" {{\n  let _ = {init}\n}}\n", self.name()) };
        let params = format!("fa.Params {{ k: {}, ki: {} }}", self.k, self.ki);
        format!(
            "test \"{}\" {{\n  let xs: [F32; 2] = {xs}\n  var o: [F32; 2] = [0.0; 2]\n  var st = {init}\n  fa.process(inout st, {params}, xs.slice(0, {f}), inout o.slice(0, {f}))\n}}\n",
            self.name()
        )
    }
}

/// The scenes of `frames` (3 of `init` alone, and a `process` of each number of frames).
pub fn scenes(frames: &[usize]) -> Vec<Scene> {
    let mut all: Vec<_> = (0..3).map(|n| Scene { n, k: 0, ki: 0, frames: None }).collect();
    for (n, k, ki, f) in (0..3)
        .flat_map(|n| [0, 1, 3].map(|k| (n, k)))
        .flat_map(|(n, k)| [0, 2].map(|ki| (n, k, ki)))
        .flat_map(|(n, k, ki)| frames.iter().map(move |f| (n, k, ki, *f)))
    {
        all.push(Scene { n, k, ki, frames: Some(f) });
    }
    all
}
