//! The analysis of std alone, made once and continued by the analyses of the
//! packages that depend on it (W5-18): a copy of it, each stage run on what
//! is after its part ([`Start`]). A continued analysis is the fresh one of
//! the package, as std's part is the same whatever is after it, but where a
//! package writes in std's tables (an `impl` of a builtin type or of a std
//! type): there it falls back to the fresh one ([`Fallback`]).

use std::sync::{Arc, Mutex, PoisonError};

use onsa_diag::hash::with_seed;
use onsa_diag::timing::{Phase, phase};
use onsa_diag::{FileId, SharedFiles, Span};
use serde::{Deserialize, Serialize};

use crate::chunk::Chunk;
use crate::{
    Analysis, Def, DefId, Defs, LazyAst, ModId, Module, Package, PackageRole, STD_PACKAGE, analyze, flatten,
    parse_file, run, std_modules,
};

/// The packages of this turn and the first module and def of it.
/// After the last turn, the range of the whole run, for the readers of
/// the analysis (including held definitions and rename candidates).
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub(crate) struct Start {
    pub(crate) pkgs: std::ops::Range<usize>,
    mods: u32,
    defs: u32,
    pub(crate) specials: u32,
}

impl Start {
    pub(crate) fn through(a: &Analysis, end: usize) -> Self {
        Self {
            pkgs: a.modules.roots.len()..end,
            mods: a.modules.mods.len() as u32,
            defs: a.defs.len() as u32,
            specials: a.flows.instance_count(),
        }
    }
}

/// A continued analysis met a package that writes in std's tables: it is
/// dropped for the fresh one.
#[derive(Debug)]
pub(crate) struct Fallback;

impl Analysis {
    /// The packages of `flat` (the order of [`flatten`]) the stages run on.
    pub(crate) fn new_pkgs<'f, 'p>(
        &self,
        flat: &'f [&'p Package],
    ) -> impl Iterator<Item = (usize, &'p Package)> + use<'f, 'p> {
        self.start.pkgs.clone().map(move |i| (i, flat[i]))
    }

    /// The modules the stages run on.
    pub(crate) fn new_mods(&self) -> impl Iterator<Item = ModId> + use<> {
        (self.start.mods..self.modules.mods.len() as u32).map(ModId)
    }

    /// The defs the stages run on, those there now.
    pub(crate) fn new_defs(&self) -> impl Iterator<Item = DefId> + use<> {
        (self.start.defs..self.defs.len() as u32).map(DefId)
    }

    /// Whether the stages run on `d`.
    pub(crate) fn is_new(&self, d: DefId) -> bool {
        d.0 >= self.start.defs
    }

    /// Whether this analysis continued a base (it did not fall back).
    pub fn continues(&self) -> bool {
        self.start.pkgs.start > 0
    }
}

/// Why a base was not written or read back.
#[derive(Debug)]
pub enum BaseError {
    /// The package is not the embedded std, the one package read back.
    NotEmbedded,
    /// A computed constant would require another round of analysis.
    Pending(Span),
    /// std alone has a diagnostic: a fresh analysis reports it, which reads
    /// the tree a std read back has not ([`Module::tree`]).
    Unusable,
    /// The format's: a value that does not write, or bytes that do not read.
    Format(postcard::Error),
    /// Bytes are left after the base.
    Trailing(usize),
    /// The modules read are not those of the embedded std.
    OtherModules,
    /// The head of the bytes is not this compiler's.
    OtherHead,
}

/// The version of the form of the bytes, raised when what [`Base::encode`]
/// writes changes other than through the derived `Serialize` of its types.
const FORMAT: u32 = 4;

/// The hash of the table of the embedded std ([`std_modules`]), made by the
/// build script with one value on every host and target.
const STD_HASH: u64 = include!(concat!(env!("OUT_DIR"), "/std_hash.rs"));

/// What the bytes of a base begin with: the compiler that wrote them, as far
/// as a reader can tell. A build writes them with the code and the std it
/// compiles, so that another head is an error of the build.
#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
struct Head {
    format: u32,
    /// The hash of the embedded std ([`STD_HASH`]).
    std: u64,
}

impl Head {
    fn now() -> Head {
        Head { format: FORMAT, std: STD_HASH }
    }
}

/// Where a chunk is among those after the analysis: its start and its length.
type At = (usize, usize);

/// What the bytes hold of a module before the analysis: its path, its file,
/// where its AST is ([`At`]) and [`LazyAst::places`].
type Written<S> = (S, FileId, At, usize);

/// A flow and its generated definitions, by original id (including
/// absent members and the later definitions of attribute values).
type FlowChunk = (ModId, Vec<DefId>, At);

/// What the bytes hold after the head and before the chunks ([`Base::encode`]).
type Before = (Vec<Written<Vec<String>>>, Vec<At>, Vec<Def>, Vec<FlowChunk>, Analysis);

/// std analyzed alone, which the analyses of the packages that depend on it
/// continue ([`analyze_on`]). Empty when std alone has a diagnostic: every
/// analysis is then fresh.
#[derive(Debug)]
pub struct Base {
    pub(crate) std: Arc<Package>,
    pub(crate) analysis: Option<Analysis>,
}

impl Base {
    /// The base of `std`.
    pub fn new(std: Arc<Package>) -> Base {
        Self::checked(std).unwrap_or_else(|at| onsa_diag::internal::bug(Some(at), "std needs a computed constant"))
    }

    fn checked(std: Arc<Package>) -> Result<Base, Span> {
        let mut a = analyze(&std);
        // Both fresh_std and the driver's build (std_bytes) come through here,
        // before a diagnostic can discard the analysis.
        if let Some(n) = a.needs.first() {
            return Err(a.def(n.by).span);
        }
        a.known.summaries.get_mut().clear();
        // No E0320 of a package renames a declaration of std (`crate::rename_fixes`).
        a.uses.get_mut().clear();
        a.share_tables();
        a.defs.share();
        let clean = std.modules.iter().all(|m| m.parsed.diagnostics.is_empty())
            && a.diagnostics.is_empty()
            && a.path_diagnostics.is_empty();
        Ok(Base { std, analysis: clean.then_some(a) })
    }

    /// The bytes [`Base::decode`] reads: a head, each module but its text,
    /// its tree and its AST ([`Written`]), where the chunk of the tables of
    /// each [`ModId`] is, the analysis but those tables, and then the chunks:
    /// the definitions of each flow (read together on first use),
    /// the AST of each module, which a check reads when it first reads the
    /// module's AST ([`LazyAst`]), and the entries of the tables of the
    /// bodies of the defs of each [`ModId`], which a check reads when it
    /// first reads one of them ([`crate::DefTable`]). A table is written in
    /// the order of its entries, so the bytes are the same from tables of the
    /// same seed ([`onsa_diag::hash::with_seed`]), and another seed reads them.
    pub fn encode(&self) -> Result<Vec<u8>, BaseError> {
        self.encode_with(std_modules())
    }

    pub(crate) fn encode_with(&self, table: &[crate::StdModule]) -> Result<Vec<u8>, BaseError> {
        if !is_embedded(&self.std, table) {
            return Err(BaseError::NotEmbedded);
        }
        let Some(analysis) = &self.analysis else { return Err(BaseError::Unusable) };
        let Some(tables) = analysis.std_tables() else {
            onsa_diag::internal::bug(None, "a base whose tables are not std's layer (`Base::new`)")
        };
        let (mut modules, mut chunks) = (Vec::new(), Vec::new());
        let mut put = |chunk: Vec<u8>| {
            let at = (chunks.len(), chunk.len());
            chunks.extend(chunk);
            at
        };
        let (plain, flows) = encode_defs(&analysis.defs, &mut put)?;
        for m in &self.std.modules {
            let at = put(postcard::to_stdvec(&*m.parsed).map_err(BaseError::Format)?);
            modules.push((&m.segments, m.file, at, m.parsed.places()));
        }
        let tables: Vec<At> = tables.encode()?.into_iter().map(put).collect();
        let mut bytes =
            postcard::to_stdvec(&(Head::now(), modules, tables, plain, flows, analysis)).map_err(BaseError::Format)?;
        bytes.extend(chunks);
        Ok(bytes)
    }

    /// The bytes that say std alone gives no base, a head alone:
    /// [`Base::decode`] answers [`BaseError::Unusable`] to them.
    pub fn unusable_bytes() -> Result<Vec<u8>, BaseError> {
        postcard::to_stdvec(&Head::now()).map_err(BaseError::Format)
    }

    /// The base [`Base::encode`] wrote and its std, the texts of the modules
    /// taken from [`std_modules`]. The tables are made again with this
    /// thread's seed. Its std is the one analyses continue it from
    /// ([`Base::copy_for`]). The AST of a module is read back from `bytes`
    /// when first read: a chunk that does not read is an internal error there.
    pub fn decode(bytes: &'static [u8]) -> Result<(Arc<Package>, Base), BaseError> {
        Self::decode_with(bytes, std_modules())
    }

    pub(crate) fn decode_with(
        bytes: &'static [u8],
        table: &[crate::StdModule],
    ) -> Result<(Arc<Package>, Base), BaseError> {
        let (head, written): (Head, _) = postcard::take_from_bytes(bytes).map_err(BaseError::Format)?;
        if head != Head::now() {
            return Err(BaseError::OtherHead);
        }
        if written.is_empty() {
            return Err(BaseError::Unusable);
        }
        let ((parts, tables, plain, flows, mut analysis), chunks): (Before, _) =
            postcard::take_from_bytes(written).map_err(BaseError::Format)?;
        // The chunks one after the other, to the end of the bytes.
        let mut end = 0;
        for &(start, len) in flows.iter().map(|f| &f.2).chain(parts.iter().map(|p| &p.2)).chain(&tables) {
            if start != end {
                return Err(BaseError::Format(postcard::Error::DeserializeBadEncoding));
            }
            if chunks.len() - end < len {
                return Err(BaseError::Format(postcard::Error::DeserializeUnexpectedEnd));
            }
            end += len;
        }
        if end != chunks.len() {
            return Err(BaseError::Trailing(chunks.len() - end));
        }
        if plain.iter().any(|d| d.module.0 as usize >= analysis.modules.mods.len()) {
            return Err(BaseError::Format(postcard::Error::DeserializeBadEncoding));
        }
        let mut groups = Vec::with_capacity(flows.len());
        for (module, ids, (start, len)) in flows {
            let Some(info) = analysis.modules.mods.get(module.0 as usize) else {
                return Err(BaseError::Format(postcard::Error::DeserializeBadEncoding));
            };
            groups.push((module, ids, Chunk::of_bytes(&chunks[start..start + len], info.file)));
        }
        analysis.defs = Defs::from_chunks(plain, groups)?;
        analysis.read_tables(tables.into_iter().map(|(start, len)| &chunks[start..start + len]).collect())?;
        if parts.len() != table.len() || parts.iter().zip(table).any(|(p, m)| p.0 != m.segments) {
            return Err(BaseError::OtherModules);
        }
        let modules = parts
            .into_iter()
            .zip(table)
            .map(|((segments, file, (start, len), places), m)| Module {
                segments,
                file,
                text: m.text.to_string(),
                parsed: LazyAst::chunk(&chunks[start..start + len], file, places),
                tree: None,
                words: Default::default(),
            })
            .collect();
        let std = Arc::new(Package::std(modules));
        Ok((std.clone(), Base { std, analysis: Some(analysis) }))
    }

    /// Whether analyses continue it (std alone has no diagnostic).
    pub fn usable(&self) -> bool {
        self.analysis.is_some()
    }

    /// The paths of the modules whose chunk of the tables of the bodies was
    /// read back ([`crate::DefTable`]), for the tests.
    #[doc(hidden)]
    pub fn tables_read_back(&self) -> Vec<String> {
        let Some((a, tables)) = self.analysis.as_ref().and_then(|a| Some((a, a.std_tables()?))) else {
            return Vec::new();
        };
        let mods = a.modules.mods.iter().enumerate();
        mods.filter(|&(m, _)| tables.read_back(ModId(m as u32))).map(|(_, info)| info.path.clone()).collect()
    }

    /// The flows whose definitions were read back, for the tests.
    #[doc(hidden)]
    pub fn flow_defs_read_back(&self) -> Vec<String> {
        self.analysis.as_ref().map(|a| a.defs.flows_read_back()).unwrap_or_default()
    }

    /// A copy of the base to continue with `pkg`, whose first package is its
    /// std (the same value): none for another package.
    fn copy_for(&self, pkg: &Package) -> Option<Analysis> {
        let base = self.analysis.as_ref()?;
        if !std::ptr::eq(*flatten(pkg).first()?, &*self.std) {
            return None;
        }
        Some(base.clone())
    }
}

/// In definition order, a flow precedes everything it owns. Keep its
/// group number for later members, without depending on their names.
fn encode_defs(defs: &Defs, mut put: impl FnMut(Vec<u8>) -> At) -> Result<(Vec<&Def>, Vec<FlowChunk>), BaseError> {
    let mut group = vec![None; defs.len()];
    let mut ids: Vec<Vec<DefId>> = Vec::new();
    let mut plain = Vec::new();
    for (i, d) in defs.read_all().enumerate() {
        let id = DefId(i as u32);
        if d.as_flow().is_some() {
            group[i] = Some(ids.len());
            ids.push(vec![id]);
        } else if let Some(k) = d.owner.and_then(|o| group[o.0 as usize]) {
            ids[k].push(id);
        } else {
            plain.push(d);
        }
    }
    let mut flows = Vec::with_capacity(ids.len());
    for members in ids {
        let values: Vec<_> = members.iter().map(|id| &defs[id.0 as usize]).collect();
        let at = put(postcard::to_stdvec(&values).map_err(BaseError::Format)?);
        flows.push((values[0].module, members, at));
    }
    Ok((plain, flows))
}

/// The files of the embedded std, the same in every analysis of a process.
/// The ids in a base are theirs: [`SharedFiles::new`] numbers them in the
/// order of [`std_modules`].
pub fn std_files() -> SharedFiles {
    SharedFiles::new(std_modules().iter().map(|m| (format!("{STD_PACKAGE}/{}", m.file), m.text.into())))
}

/// The embedded std of `files` parsed, and its base.
pub fn fresh_std(files: &SharedFiles) -> (Arc<Package>, Base) {
    let std = parse_std(files);
    (std.clone(), Base::new(std))
}

fn parse_std(files: &SharedFiles) -> Arc<Package> {
    let modules = files
        .files()
        .zip(std_modules())
        .map(|((file, f), m)| {
            let segments = m.segments.iter().map(|s| s.to_string()).collect();
            Module::new(segments, file, m.text.to_string(), parse_file(file, f.text()))
        })
        .collect();
    Arc::new(Package::std(modules))
}

/// The bytes a build embeds in the compiler (the build script of
/// `onsa_driver`): those of the base of the embedded std. The seed 0 makes
/// them the same in every build, and [`read_std`] reads them with any seed.
pub fn std_bytes() -> Result<Vec<u8>, BaseError> {
    with_seed(0, || Base::checked(parse_std(&std_files())).map_err(BaseError::Pending)?.encode())
}

/// The std embedded in the compiler and its base, from the bytes of a build
/// ([`std_bytes`], [`Base::unusable_bytes`]). None when they say that std
/// gives no base. Bytes of another build or that do not read are an internal
/// error: [`fresh_std`] would work, and the compiler would stay wrong.
pub fn read_std(bytes: &'static [u8]) -> Option<(Arc<Package>, Base)> {
    let _base = phase(Phase::Base);
    match Base::decode(bytes) {
        Ok(read) => Some(read),
        Err(BaseError::Unusable) => None,
        Err(e) => unreadable(None, e),
    }
}

/// The internal error of embedded bytes that do not read (at the file of the
/// module of a chunk, [`LazyAst`]).
pub(crate) fn unreadable(at: Option<Span>, e: BaseError) -> ! {
    onsa_diag::internal::bug(at, format!("the std embedded in the compiler does not read: {e:?}"))
}

/// Whether `pkg` is the embedded std: what [`Base::decode`] makes from the
/// bytes and [`std_modules`] is `pkg`.
fn is_embedded(pkg: &Package, table: &[crate::StdModule]) -> bool {
    pkg.role == PackageRole::Std
        && pkg.deps.is_empty()
        && pkg.modules.len() == table.len()
        && pkg.modules.iter().zip(table).all(|(m, t)| m.segments == t.segments && m.text == t.text)
}

/// Analyze `pkg` continuing `base`: the same as [`analyze`], which it falls
/// back to for a package with another std or that writes in std's tables.
/// The lock is held while the base is copied.
pub fn analyze_on(pkg: &Package, base: &Mutex<Base>) -> Analysis {
    analyze_on_with(pkg, base, &crate::ConstInputs::default())
}

/// Continue the base with the values already known for type positions.
/// A fresh analysis after a fallback reads the same inputs.
pub fn analyze_on_with(pkg: &Package, base: &Mutex<Base>, inputs: &crate::ConstInputs) -> Analysis {
    // Poisoned when a copy panicked: nothing writes the base under the lock,
    // so it is whole.
    let copy = base.lock().unwrap_or_else(PoisonError::into_inner).copy_for(pkg);
    match copy.map(|a| run(pkg, a, inputs)) {
        Some(Ok(a)) => a,
        Some(Err(Fallback)) | None => crate::fresh(pkg, inputs),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_flow_index_is_checked_at_startup_and_its_bytes_on_first_use() {
        let bytes = std_bytes().unwrap();
        let (head, rest): (Head, _) = postcard::take_from_bytes(&bytes).unwrap();
        let (mut before, chunks): (Before, _) = postcard::take_from_bytes(rest).unwrap();
        let (module, ids, (start, len)) = &before.3[0];
        let file = before.4.modules.get(*module).file.unwrap();
        let id = *ids.last().unwrap();
        let first = ids[0];
        assert_ne!(id, ids[0], "read a generated definition first");
        let mut bad = bytes.clone();
        let offset = bytes.len() - chunks.len() + start;
        bad[offset..offset + len].fill(0xff);
        let (_, base) = Base::decode(bad.leak()).unwrap();
        let defs = &base.analysis.as_ref().unwrap().defs;
        assert!(base.flow_defs_read_back().is_empty());
        let payload = std::panic::catch_unwind(|| &defs[id.0 as usize]).expect_err("unreadable flow");
        let bug = payload.downcast::<onsa_diag::internal::InternalBug>().unwrap();
        assert_eq!(bug.span, Some(Span::empty(file, 0)));
        assert!(bug.message.contains("does not read"));

        let malformed = |before: &Before| {
            let mut bad = postcard::to_stdvec(&(&head, before)).unwrap();
            bad.extend(chunks);
            assert!(matches!(Base::decode(bad.leak()), Err(BaseError::Format(_))));
        };
        before.3[0].2.0 += 1;
        malformed(&before);
        before.3[0].2.0 -= 1;
        before.3[0].1[0] = id;
        malformed(&before);
        before.3[0].1[0] = first;
        before.2[0].module = ModId(u32::MAX);
        malformed(&before);

        // The index keeps the module of each definition without opening it.
        let (_, good) = Base::decode(bytes.leak()).unwrap();
        let defs = &good.analysis.as_ref().unwrap().defs;
        assert!((0..defs.len()).all(|i| defs.module(i) == defs[i].module));
    }
}
