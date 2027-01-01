//! Argument modes, exclusivity, second-class values, borrow bindings and
//! Affine moves (spec §5.2, §5.3, §5.4, §7, §12.2). Runs over
//! the typed tables of [`crate::body::BodyInfo`] and the states of the
//! bindings, for the bodies whose units did not fail before (§18.1), and
//! reports the first diagnostic of each body (P-01).

mod calls;
mod capture;
mod check;
mod consume;
mod deps;
mod drops;
mod exclusive;
mod flow;
mod frozen;
mod marks;
mod place;
mod release;
mod scoped;
mod second;
mod state;
#[cfg(test)]
mod tests;
mod walk;
mod write;

pub(crate) use check::check_all;
pub use place::Proj;
pub(crate) use place::{fields_of, pattern_places};
