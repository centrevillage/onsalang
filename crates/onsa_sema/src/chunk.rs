//! A value of the embedded bytes of std read back when first read (W9-10):
//! the AST of a module ([`crate::LazyAst`]) and the entries of the tables of
//! the bodies of its defs ([`crate::DefTable`]). A check reads the chunks of
//! what it reads, not all of std.

use std::fmt;
use std::sync::OnceLock;

use onsa_diag::timing::{Phase, phase};
use onsa_diag::{FileId, Span};
use serde::de::DeserializeOwned;

use crate::BaseError;

/// A value there from the start, or read back from its bytes when first
/// read, as `std::sync::LazyLock` makes its value. A chunk is read once, and
/// nothing writes its value.
pub(crate) struct Chunk<T> {
    value: OnceLock<T>,
    /// The bytes the value is read back from, with the file of its module
    /// (where an error of them is): none for a value made here.
    bytes: Option<(&'static [u8], Option<FileId>)>,
}

impl<T: DeserializeOwned> Chunk<T> {
    /// A value made here.
    pub(crate) fn new(value: T) -> Chunk<T> {
        Chunk { value: OnceLock::from(value), bytes: None }
    }

    /// The value `bytes`, written by [`crate::Base::encode`], read back when first read.
    pub(crate) fn of_bytes(bytes: &'static [u8], file: Option<FileId>) -> Chunk<T> {
        Chunk { value: OnceLock::new(), bytes: Some((bytes, file)) }
    }

    /// Whether the chunk was read back: the one count of the chunks a run
    /// reads, for the tests. False for a value made here.
    pub(crate) fn read_back(&self) -> bool {
        self.bytes.is_some() && self.value.get().is_some()
    }

    /// The value, read back when first read.
    pub(crate) fn get(&self) -> &T {
        self.value.get_or_init(|| self.read())
    }

    /// The value of the bytes: the derived `Deserialize` of `T` alone, which
    /// reads no other chunk (no read waits on another) and no table of the
    /// analysis (`Types`). Its time is the phase of the base, taken out of
    /// the phase it is read in. Bytes that do not read are the error of the
    /// build, as in `crate::read_std`.
    fn read(&self) -> T {
        let Some((bytes, file)) = self.bytes else { unreachable!("a value made here is there from the start") };
        let _base = phase(Phase::Base);
        let e = match postcard::take_from_bytes::<T>(bytes) {
            Ok((value, [])) => return value,
            Ok((_, rest)) => BaseError::Trailing(rest.len()),
            Err(e) => BaseError::Format(e),
        };
        crate::base::unreadable(file.map(|f| Span::empty(f, 0)), e)
    }
}

/// The value when it is there; it reads no chunk.
impl<T: fmt::Debug> fmt::Debug for Chunk<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.value.get() {
            Some(value) => value.fmt(f),
            None => f.write_str("<not read back>"),
        }
    }
}
