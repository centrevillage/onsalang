//! The AST of a module ([`crate::Module::parsed`]): of a file parsed here,
//! or of a module of a std read back, whose chunk of the embedded bytes is
//! read back when first read (W9-10), as `std::sync::LazyLock` makes its
//! value. A check reads the chunks of the modules it reads, not all of std.

use std::fmt;
use std::ops::Deref;
use std::sync::OnceLock;

use onsa_diag::timing::{Phase, phase};
use onsa_diag::{FileId, Span};
use onsa_syntax::ParsedAst;

use crate::BaseError;

/// The AST of a module, there or read back when first read. No `DerefMut`:
/// nothing writes the AST of a module, and a chunk is read once.
pub struct LazyAst {
    value: OnceLock<ParsedAst>,
    /// The bytes the value is read back from, none for a file parsed here.
    chunk: Option<(&'static [u8], FileId)>,
    /// The expressions and the patterns of the AST, counted when it was
    /// parsed: their sum over a package bounds the tries of lowering
    /// (`onsa_core::lower_with`), with no chunk read.
    places: usize,
}

impl LazyAst {
    /// The AST of a file parsed here.
    pub fn new(parsed: ParsedAst) -> LazyAst {
        let places = parsed.ast.exprs.len() + parsed.ast.pats.len();
        LazyAst { value: OnceLock::from(parsed), chunk: None, places }
    }

    /// The AST that `bytes`, written by [`crate::Base::encode`] for the
    /// module of `file`, read back when first read.
    pub(crate) fn chunk(bytes: &'static [u8], file: FileId, places: usize) -> LazyAst {
        LazyAst { value: OnceLock::new(), chunk: Some((bytes, file)), places }
    }

    /// The expressions and the patterns of the AST ([`LazyAst::places`]'s field).
    pub fn places(&self) -> usize {
        self.places
    }

    /// Whether the chunk was read back: the one count of the chunks a run
    /// reads, for the tests. False for a file parsed here.
    #[doc(hidden)]
    pub fn read_back(&self) -> bool {
        self.chunk.is_some() && self.value.get().is_some()
    }

    /// The value of the chunk: the derived `Deserialize` of [`ParsedAst`]
    /// alone, which reads no other chunk (no read waits on another) and no
    /// table of the analysis (`Types`). Its time is the phase of the base,
    /// taken out of the phase it is read in. Bytes that do not read are the
    /// error of the build, as in `crate::read_std`.
    fn read(&self) -> ParsedAst {
        let Some((bytes, file)) = self.chunk else { unreachable!("a value parsed here is there from the start") };
        let _base = phase(Phase::Base);
        let e = match postcard::take_from_bytes::<ParsedAst>(bytes) {
            Ok((parsed, [])) => return parsed,
            Ok((_, rest)) => BaseError::Trailing(rest.len()),
            Err(e) => BaseError::Format(e),
        };
        crate::base::unreadable(Some(Span::empty(file, 0)), e)
    }
}

impl Deref for LazyAst {
    type Target = ParsedAst;

    fn deref(&self) -> &ParsedAst {
        self.value.get_or_init(|| self.read())
    }
}

/// The value when it is there; it reads no chunk.
impl fmt::Debug for LazyAst {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.value.get() {
            Some(parsed) => parsed.fmt(f),
            None => f.write_str("<not read back>"),
        }
    }
}
