//! The parentheses of the expressions of one file as the choice of the one
//! diagnostic of a unit reads the ends of a range (§18.1, S-1317): the copy
//! that [`crate::Diagnostic::place`] looks up, made once from the
//! parentheses of the file's AST (`onsa_syntax::ast::Ast::bare`).

use serde::{Deserialize, Serialize};

use crate::{FileId, Span};

/// From the places of parentheses to the start or the end of the expression
/// in them, by the first ([`Bare`]).
type Table = Vec<(u32, u32)>;

/// From the `(` and the `)` of each expression in parentheses of a file to
/// the start and the end of the expression in it, through parentheses that
/// start or end it (`((a) + b)`: from the first `(` to `a`), by the place
/// of the `(` and of the `)`: as many of each as the expressions in
/// parentheses.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Bare {
    pub(crate) file: Option<FileId>,
    pub(crate) starts: Table,
    pub(crate) ends: Table,
}

impl Bare {
    /// Of the expressions in parentheses `pairs` of one file: the span of
    /// the outermost parentheses of each, and the span of the expression.
    pub fn new(pairs: impl IntoIterator<Item = (Span, Span)>) -> Bare {
        let mut file = None;
        let (mut starts, mut ends): (Table, Table) = (pairs.into_iter())
            .map(|(outer, inner)| {
                file = Some(outer.file);
                ((outer.start, inner.start), (outer.end, inner.end))
            })
            .unzip();
        starts.sort_unstable();
        ends.sort_unstable();
        // The expression in parentheses that starts with another in
        // parentheses starts where that one's starts: from the last `(`,
        // whose expression is the innermost, as an end from the first `)`.
        for k in (0..starts.len()).rev() {
            starts[k].1 = Self::find(&starts, starts[k].1).unwrap_or(starts[k].1);
        }
        for k in 0..ends.len() {
            ends[k].1 = Self::find(&ends, ends[k].1).unwrap_or(ends[k].1);
        }
        Bare { file, starts, ends }
    }

    /// Where the expression whose parentheses are at `at` in `table` starts
    /// or ends; none for a place of no parentheses.
    pub(crate) fn find(table: &[(u32, u32)], at: u32) -> Option<u32> {
        table.binary_search_by_key(&at, |&(k, _)| k).ok().map(|i| table[i].1)
    }
}
