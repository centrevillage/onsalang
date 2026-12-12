//! The tables of the bodies of an analysis ([`Analysis::bodies`],
//! `Analysis::names`, [`Analysis::const_values`]) in two layers (W9-10):
//! std's, made by the base ([`crate::Base`]) and shared with each analysis
//! that continues it, a chunk of each module read back when first read; and
//! the layer the stages write, all of a fresh analysis. The defs before the
//! first after std's are std's ([`crate::Analysis::is_new`] answers the same).
//! A reader that walks a table names its range: the new layer, or all of it,
//! which reads every chunk of std.

use std::fmt;
use std::ops::Index;
use std::sync::Arc;

use onsa_diag::hash::HashMap;
use serde::{Deserialize, Serialize};

use crate::chunk::Chunk;
use crate::names::body::BodyNames;
use crate::{Analysis, BaseError, BodyInfo, ConstValue, DefId, ModId};

/// The entries of the three tables of the defs of a module, each in the
/// order of the defs: a chunk of std's layer.
#[derive(Debug, Default, Serialize, Deserialize)]
pub(crate) struct ModTables {
    bodies: Vec<(DefId, BodyInfo)>,
    names: Vec<(DefId, BodyNames)>,
    const_values: Vec<(DefId, ConstValue)>,
}

/// std's layer of the three tables: the module of each def of std, and the
/// chunk of each module ([`ModId`]).
pub(crate) struct StdTables {
    of: Vec<ModId>,
    chunks: Vec<Chunk<ModTables>>,
}

/// The entries of one table in a chunk.
type Part<V> = fn(&ModTables) -> &[(DefId, V)];

fn bodies(t: &ModTables) -> &[(DefId, BodyInfo)] {
    &t.bodies
}

fn names(t: &ModTables) -> &[(DefId, BodyNames)] {
    &t.names
}

fn const_values(t: &ModTables) -> &[(DefId, ConstValue)] {
    &t.const_values
}

/// A table of the defs of an analysis in two layers (the head of this
/// module). A write is of the new layer: one of a def of std is an internal
/// error, as a package that writes in std's tables falls back to a fresh
/// analysis before (`crate::base::Fallback`).
pub struct DefTable<V> {
    std: Option<(Arc<StdTables>, Part<V>)>,
    new: HashMap<DefId, V>,
}

impl<V> DefTable<V> {
    /// The entries of the module of `d` in std's layer, when `d` is std's.
    fn std_entries(&self, d: DefId) -> Option<&[(DefId, V)]> {
        let (std, part) = self.std.as_ref()?;
        let m = std.of.get(d.0 as usize)?;
        Some(part(std.chunks[m.0 as usize].get()))
    }

    pub fn get(&self, d: &DefId) -> Option<&V> {
        match self.std_entries(*d) {
            Some(entries) => entries.binary_search_by_key(d, |e| e.0).ok().map(|i| &entries[i].1),
            None => self.new.get(d),
        }
    }

    pub fn contains_key(&self, d: &DefId) -> bool {
        self.get(d).is_some()
    }

    /// The new layer, where `d` is: a def of std is an internal error.
    fn new_layer(&mut self, d: DefId) -> &mut HashMap<DefId, V> {
        if self.std.as_ref().is_some_and(|(std, _)| (d.0 as usize) < std.of.len()) {
            onsa_diag::internal::bug(None, format!("a write of {d:?}, a def of std, in a table of the bodies"));
        }
        &mut self.new
    }

    pub fn get_mut(&mut self, d: &DefId) -> Option<&mut V> {
        self.new_layer(*d).get_mut(d)
    }

    pub fn insert(&mut self, d: DefId, v: V) -> Option<V> {
        self.new_layer(d).insert(d, v)
    }

    pub fn remove(&mut self, d: &DefId) -> Option<V> {
        self.new_layer(*d).remove(d)
    }

    /// The defs of the new layer, those the stages run on (the order of the table).
    pub fn new_keys(&self) -> impl Iterator<Item = DefId> + '_ {
        self.new.keys().copied()
    }

    /// The entries of the new layer (the order of the table).
    pub fn new_entries(&self) -> impl Iterator<Item = (&DefId, &V)> {
        self.new.iter()
    }

    /// Every entry, std's in the order of its modules and defs and then the
    /// new layer's: it reads every chunk of std.
    pub fn read_all(&self) -> impl Iterator<Item = (&DefId, &V)> {
        let std = self.std.iter().flat_map(|(std, part)| std.chunks.iter().flat_map(|c| part(c.get())));
        std.map(|(d, v)| (d, v)).chain(&self.new)
    }
}

impl<V> Extend<(DefId, V)> for DefTable<V> {
    fn extend<I: IntoIterator<Item = (DefId, V)>>(&mut self, entries: I) {
        for (d, v) in entries {
            self.insert(d, v);
        }
    }
}

impl<V> Index<&DefId> for DefTable<V> {
    type Output = V;

    fn index(&self, d: &DefId) -> &V {
        self.get(d).unwrap_or_else(|| panic!("no entry of {d:?}"))
    }
}

impl<V> Default for DefTable<V> {
    fn default() -> DefTable<V> {
        DefTable { std: None, new: HashMap::default() }
    }
}

/// A copy shares std's layer.
impl<V: Clone> Clone for DefTable<V> {
    fn clone(&self) -> DefTable<V> {
        DefTable { std: self.std.clone(), new: self.new.clone() }
    }
}

/// The chunks of std there and the new layer; it reads no chunk.
impl<V: fmt::Debug> fmt::Debug for DefTable<V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let chunks = self.std.as_ref().map(|(std, _)| &std.chunks);
        f.debug_struct("DefTable").field("chunks", &chunks).field("new", &self.new).finish()
    }
}

impl StdTables {
    /// Whether the chunk of the module `m` was read back, for the tests.
    pub(crate) fn read_back(&self, m: ModId) -> bool {
        self.chunks[m.0 as usize].read_back()
    }

    /// The bytes of the chunk of each module, in the order of [`ModId`].
    pub(crate) fn encode(&self) -> Result<Vec<Vec<u8>>, BaseError> {
        self.chunks.iter().map(|c| postcard::to_stdvec(c.get()).map_err(BaseError::Format)).collect()
    }
}

impl Analysis {
    /// Move the three tables into std's layer (of a base, [`crate::Base::new`]):
    /// a chunk of each module, there from the start.
    pub(crate) fn share_tables(&mut self) {
        let of: Vec<ModId> = self.defs.iter().map(|d| d.module).collect();
        let mut mods: Vec<ModTables> = self.modules.mods.iter().map(|_| ModTables::default()).collect();
        let at = |d: DefId| of[d.0 as usize].0 as usize;
        self.bodies.new.drain().for_each(|(d, v)| mods[at(d)].bodies.push((d, v)));
        self.names.new.drain().for_each(|(d, v)| mods[at(d)].names.push((d, v)));
        self.const_values.new.drain().for_each(|(d, v)| mods[at(d)].const_values.push((d, v)));
        for m in &mut mods {
            m.bodies.sort_unstable_by_key(|e| e.0);
            m.names.sort_unstable_by_key(|e| e.0);
            m.const_values.sort_unstable_by_key(|e| e.0);
        }
        self.attach(StdTables { of, chunks: mods.into_iter().map(Chunk::new).collect() });
    }

    /// The tables of a base read back: std's layer the chunks of `bytes`,
    /// one of each module, in the order of [`crate::ModId`].
    pub(crate) fn read_tables(&mut self, bytes: Vec<&'static [u8]>) -> Result<(), BaseError> {
        if bytes.len() != self.modules.mods.len() {
            return Err(BaseError::Format(postcard::Error::DeserializeBadEncoding));
        }
        let file = |m: usize| self.modules.mods[m].file;
        let chunks = bytes.into_iter().enumerate().map(|(m, b)| Chunk::of_bytes(b, file(m))).collect();
        self.attach(StdTables { of: self.defs.iter().map(|d| d.module).collect(), chunks });
        Ok(())
    }

    fn attach(&mut self, std: StdTables) {
        let std = Arc::new(std);
        self.bodies.std = Some((std.clone(), bodies));
        self.names.std = Some((std.clone(), names));
        self.const_values.std = Some((std, const_values));
    }

    /// std's layer, of a base.
    pub(crate) fn std_tables(&self) -> Option<&StdTables> {
        self.bodies.std.as_ref().map(|(std, _)| &**std)
    }
}
