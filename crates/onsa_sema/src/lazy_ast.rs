//! The AST of a module ([`crate::Module::parsed`]): of a file parsed here,
//! or of a module of a std read back, whose chunk of the embedded bytes is
//! read back when first read (W9-10, [`Chunk`]).

use std::fmt;
use std::ops::Deref;

use onsa_diag::FileId;
use onsa_syntax::ParsedAst;

use crate::chunk::Chunk;

/// The AST of a module, there or read back when first read. No `DerefMut`:
/// nothing writes the AST of a module, and a chunk is read once.
pub struct LazyAst {
    chunk: Chunk<ParsedAst>,
    /// The expressions and the patterns of the AST, counted when it was
    /// parsed: their sum over a package bounds the tries of lowering
    /// (`onsa_core::lower_with`), with no chunk read.
    places: usize,
}

impl LazyAst {
    /// The AST of a file parsed here.
    pub fn new(parsed: ParsedAst) -> LazyAst {
        let places = parsed.ast.exprs.len() + parsed.ast.pats.len();
        LazyAst { chunk: Chunk::new(parsed), places }
    }

    /// The AST that `bytes`, written by [`crate::Base::encode`] for the
    /// module of `file`, read back when first read.
    pub(crate) fn chunk(bytes: &'static [u8], file: FileId, places: usize) -> LazyAst {
        LazyAst { chunk: Chunk::of_bytes(bytes, Some(file)), places }
    }

    /// The expressions and the patterns of the AST ([`LazyAst::places`]'s field).
    pub fn places(&self) -> usize {
        self.places
    }

    /// Whether the chunk was read back ([`Chunk::read_back`]), for the tests.
    #[doc(hidden)]
    pub fn read_back(&self) -> bool {
        self.chunk.read_back()
    }
}

impl Deref for LazyAst {
    type Target = ParsedAst;

    fn deref(&self) -> &ParsedAst {
        self.chunk.get()
    }
}

/// The value when it is there; it reads no chunk.
impl fmt::Debug for LazyAst {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.chunk.fmt(f)
    }
}
