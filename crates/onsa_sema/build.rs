//! Generates the table of the embedded std from the files under `std/`
//! (R-80 (4)): a file added to `std/` is a module with no other registration.
//!
//! The files are collected by the rule of spec §15.1 (`src/package_tree.rs`,
//! unit-tested on scratch trees); the module path is the parts of the file's
//! path under `std/`, the last without `.onsa` (S-313). An item that §15.1 makes an
//! error (a `.onsa` link, an unreadable directory) stops the build. The
//! driver's tests check the table against the driver's own reading of the
//! directory (`read_sources`).
//!
//! With it, the hash of the table, which the head of the bytes of a base
//! holds (`src/base.rs`): FNV-1a of 64 bits over each part with its length,
//! so that every host and target has the one value.

#[path = "src/package_tree.rs"]
#[allow(dead_code)] // the names the driver uses besides `onsa_files`
mod package_tree;

use std::path::PathBuf;

fn main() {
    let manifest_dir = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR"));
    let root = manifest_dir.join("../../std");
    println!("cargo:rerun-if-changed=../../std");
    let files = package_tree::onsa_files(&root).unwrap_or_else(|e| panic!("the std tree: {e}"));
    let mut out = String::from("&[\n");
    let mut hash = Fnv(0xcbf2_9ce4_8422_2325);
    for rel in &files {
        let parts: Vec<&str> = rel.components().map(|c| c.as_os_str().to_str().expect("UTF-8 name")).collect();
        let file = parts.join("/");
        let mut segments = parts.clone();
        let last = segments.pop().expect("a file").strip_suffix(".onsa").expect(".onsa");
        segments.push(last);
        let abs = root.join(rel);
        let abs = abs.to_str().expect("UTF-8 path");
        let text = std::fs::read(abs).unwrap_or_else(|e| panic!("{abs}: {e}"));
        hash.add(&(segments.len() as u64).to_le_bytes());
        for part in segments.iter().chain([&file.as_str()]) {
            hash.part(part.as_bytes());
        }
        hash.part(&text);
        out.push_str(&format!(
            "    StdModule {{ segments: &{segments:?}, file: {file:?}, text: include_str!({abs:?}) }},\n"
        ));
    }
    out.push_str("]\n");
    let dest = PathBuf::from(std::env::var("OUT_DIR").expect("OUT_DIR")).join("std_modules.rs");
    std::fs::write(&dest, out).expect("write the std table");
    let dest = PathBuf::from(std::env::var("OUT_DIR").expect("OUT_DIR")).join("std_hash.rs");
    std::fs::write(&dest, format!("{:#x}", hash.0)).expect("write the hash of std");
}

/// The hash of FNV-1a, 64 bits.
struct Fnv(u64);

impl Fnv {
    fn add(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0 ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3);
        }
    }

    /// `bytes` after their length, so that the parts do not run together.
    fn part(&mut self, bytes: &[u8]) {
        self.add(&(bytes.len() as u64).to_le_bytes());
        self.add(bytes);
    }
}
