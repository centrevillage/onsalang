//! The public wasm32 module (§14.4).
use crate::build::{Artifacts, build_error, joined, prepare};
use crate::{Analyzed, BuildError, Loaded, LowerError, TargetSettings, guard};
use onsa_core::InterpRoots;

pub(crate) fn build(
    loaded: &Loaded,
    analyzed: &Analyzed,
    settings: &TargetSettings,
    html: bool,
) -> Result<Artifacts, BuildError> {
    guard(|| {
        let (module, plan, _) = prepare(loaded, analyzed, settings, InterpRoots::ConstsAndExports)?;
        let Some(prefix) = &plan.export_prefix else {
            return Ok((None, Vec::new(), joined(crate::build::evaluation_notes(&module, &loaded.sources))));
        };
        let bytes = onsa_backend_wasm::emit(&module, &plan, &loaded.sources)
            .map_err(|ds| build_error(loaded, LowerError::reported(ds)))?;
        let stem = onsa_backend_c::CUnit::stem(prefix, &loaded.name);
        let (js, notes) = onsa_backend_wasm::worklet(&module, &plan);
        let page = html.then(|| page(&stem, &js, &bytes));
        let mut files = vec![(format!("{stem}.wasm"), bytes), (format!("{stem}.js"), js.into_bytes())];
        if let Some(page) = page {
            files.push((format!("{stem}.html"), page.into_bytes()));
        }
        let copies = crate::build::evaluation_notes(&module, &loaded.sources);
        Ok((plan.export_prefix, files, joined(notes.into_iter().chain(copies))))
    })
    .map_err(|e| build_error(loaded, LowerError::Internal(e)))?
}

fn page(stem: &str, js: &str, wasm: &[u8]) -> String {
    // Insert the source last. No literal '<' in the string, even in labels like "</script>".
    let source = serde_json::to_string(js).unwrap().replace('<', "\\u003c");
    include_str!("../../../runtime/js/onsa_page.html")
        .replace("@@TITLE@@", &stem.replace('&', "&amp;").replace('<', "&lt;"))
        .replace("@@WASM@@", &base64(wasm))
        .replace("@@JS@@", &source)
}

fn base64(bytes: &[u8]) -> String {
    const DIGITS: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
    for chunk in bytes.chunks(3) {
        let mut block = [0; 4];
        block[1..=chunk.len()].copy_from_slice(chunk);
        let bits = u32::from_be_bytes(block);
        for i in 0..4 {
            let digit = (bits >> (18 - i * 6)) & 63;
            out.push(if i <= chunk.len() { DIGITS[digit as usize] as char } else { '=' });
        }
    }
    out
}
