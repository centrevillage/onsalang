//! Stateless checks and requests of open documents (§15.1, §18.1, S-1505).

use std::collections::BTreeMap;
use std::fmt::Write;
use std::path::{Path, PathBuf};

use lsp_types::{
    Diagnostic, DiagnosticRelatedInformation, DiagnosticSeverity, Location, NumberOrString, Position, Range, Uri,
};
use onsa_diag::{FileId, SourceMap, Span};
use onsa_driver::{Loaded, command_error, overlay_path, read_overlay};

#[expect(clippy::mutable_key_type, reason = "lsp_types::Uri orders and compares only its immutable string")]
mod request;
pub use request::{Documents, handle, messages, texts};

/// A local, absolute file URI. Decode once, without letting escapes create path separators.
pub fn to_path(uri: &Uri) -> Option<PathBuf> {
    if !uri.scheme()?.as_str().eq_ignore_ascii_case("file")
        || uri.authority().is_some_and(|a| !a.as_str().is_empty() && !a.as_str().eq_ignore_ascii_case("localhost"))
        || uri.query().is_some()
        || uri.fragment().is_some()
    {
        return None;
    }
    let mut bytes = uri.path().as_str().bytes();
    let mut path = Vec::new();
    while let Some(b) = bytes.next() {
        if b == b'%' {
            let mut digit = || (bytes.next()? as char).to_digit(16);
            let b = (digit()? * 16 + digit()?) as u8;
            if b == 0 || std::path::is_separator(b as char) {
                return None;
            }
            path.push(b);
        } else {
            path.push(b);
        }
    }
    let path = PathBuf::from(String::from_utf8(path).ok()?);
    // wasm32-unknown-unknown has no absolute OS paths. The browser tree is rooted at /.
    let absolute = if cfg!(target_arch = "wasm32") { path.has_root() } else { path.is_absolute() };
    absolute.then_some(path)
}

/// Encode the UTF-8 path of a file without an editor-supplied URI.
pub fn to_uri(path: &Path) -> Uri {
    let mut uri = String::from("file://");
    for b in onsa_driver::slash_path(path).bytes() {
        if b.is_ascii_alphanumeric() || b"/-._~".contains(&b) {
            uri.push(b as char);
        } else {
            write!(uri, "%{b:02X}").unwrap();
        }
    }
    uri.parse().expect("encoded file URI")
}

#[derive(Default)]
pub struct Check {
    /// None keeps the previous diagnostics on internal error. Some([]) clears them.
    pub files: BTreeMap<Uri, Option<Vec<Diagnostic>>>,
    pub failure: Option<String>,
}

/// Check the package of one document against the current texts, retaining the editor's URI spelling.
pub fn check(open: &[(Uri, &str)], document: &Uri) -> Check {
    let Some(path) = to_path(document) else { return Check::default() };
    diagnostics(overlay(open, document, &path), document)
}

type Input = Result<(Loaded, BTreeMap<PathBuf, Uri>), String>;

fn diagnostics(input: Input, document: &Uri) -> Check {
    check_file(input, document, |result, sources, d, uri| {
        let list = result.files.entry(uri(d.span.file)).or_default();
        list.get_or_insert_with(Vec::new).push(diagnostic(sources, d, uri));
    })
    .unwrap_or_else(|e| Check { failure: Some(command_error(e)), ..Check::default() })
}

fn overlay(open: &[(Uri, &str)], document: &Uri, path: &Path) -> Input {
    let mut texts = BTreeMap::new();
    let mut uris = BTreeMap::new();
    for (uri, text) in open {
        let Some(file) = to_path(uri) else { continue };
        let real = match overlay_path(&file) {
            Ok(real) => real,
            Err(e) if uri == document => return Err(e),
            // An inaccessible document elsewhere reports its failure on its own check.
            Err(_) => continue,
        };
        uris.insert(real.clone(), uri.clone());
        texts.insert(real, *text);
    }
    let loaded = Loaded::from_input(read_overlay(&texts, path)?)?;
    // The manifest can be a link. It belongs to its directory, even when its text lives elsewhere.
    if let (Some(root), Some(id)) = (&loaded.root, loaded.toml_file()) {
        let manifest = root.join(loaded.sources.file(id).name());
        if manifest.is_symlink() {
            if let Some(uri) = uris.get(&overlay_path(&manifest)?) {
                uris.insert(manifest, uri.clone());
            }
        }
    }
    Ok((loaded, uris))
}

const EMBEDDED_URI: &str = "onsa:///";

fn source_uri(loaded: &Loaded, uris: &BTreeMap<PathBuf, Uri>, document: &Uri, id: FileId) -> Uri {
    let name = loaded.sources.file(id).name();
    if id.is_shared() {
        return format!("{EMBEDDED_URI}{name}").parse().expect("embedded std URI");
    }
    let Some(root) = &loaded.root else { return document.clone() };
    let file = root.join(name);
    uris.get(&file).cloned().unwrap_or_else(|| to_uri(&file))
}

fn check_file(
    input: Input,
    document: &Uri,
    mut emit: impl FnMut(&mut Check, &SourceMap, &onsa_diag::Diagnostic, &dyn Fn(FileId) -> Uri),
) -> Result<Check, String> {
    let (mut loaded, uris) = input?;
    let checked = match loaded.select(None) {
        Ok(_) => onsa_driver::check_loaded(&mut loaded).map(|result| result.diagnostics),
        Err(onsa_driver::BuildError::Manifest { diagnostics, .. }) => Ok(diagnostics),
        Err(_) => unreachable!("select without a target only checks the manifest"),
    };
    let sources = &loaded.sources;
    let uri = |id| source_uri(&loaded, &uris, document, id);
    let mut result = Check::default();
    let ids = loaded.modules.iter().map(|m| m.0).chain(loaded.root_tests.iter().copied()).chain(loaded.toml_file());
    for file in ids {
        if loaded.focus.is_none_or(|focus| focus == file) {
            result.files.insert(uri(file), checked.is_ok().then(Vec::new));
        }
    }
    match checked {
        Ok(ds) => {
            for i in onsa_diag::printed_order(sources, &ds) {
                emit(&mut result, sources, &ds[i], &uri);
            }
        }
        Err(e) => result.failure = Some(command_error(e.render(sources))),
    }
    Ok(result)
}

fn range(sources: &SourceMap, span: Span) -> Range {
    let position = |offset| {
        let (line, column) = sources.file(span.file).utf16_position(offset);
        Position::new(line, column)
    };
    Range::new(position(span.start), position(span.end))
}

fn diagnostic(sources: &SourceMap, d: &onsa_diag::Diagnostic, uri: impl Fn(FileId) -> Uri) -> Diagnostic {
    let mut message = d.message.clone();
    let mut related = Vec::new();
    for note in &d.notes {
        if let Some(span) = note.span {
            related.push(DiagnosticRelatedInformation {
                location: Location::new(uri(span.file), range(sources, span)),
                message: note.message.clone(),
            });
        } else {
            message.push('\n');
            message.push_str(&note.message);
        }
    }
    Diagnostic {
        range: range(sources, d.span),
        severity: Some(DiagnosticSeverity::ERROR),
        code: Some(NumberOrString::String(d.code.as_str().into())),
        source: Some("onsa".into()),
        message,
        related_information: (!related.is_empty()).then_some(related),
        ..Default::default()
    }
}
