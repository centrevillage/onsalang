//! The declaration order of a flow's bindings, shared by all plan tables.

use super::*;

#[derive(Clone, Default, Serialize, Deserialize)]
#[cfg_attr(test, derive(PartialEq))]
#[serde(transparent)]
pub(super) struct Lets(Vec<FlowLet>);

impl std::fmt::Debug for Lets {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

impl FlowBody {
    pub(super) fn let_of_local(&self, lets: &Lets) -> &HashMap<LocalId, usize> {
        // Only a declaration read back from the base lacks the checker's index.
        self.let_of_local.get_or_init(|| {
            lets.all().iter().enumerate().flat_map(|(k, l)| l.locals.iter().map(move |&v| (v, k))).collect()
        })
    }
}

impl FlowInfo {
    pub(super) fn let_of_local(&self) -> &HashMap<LocalId, usize> {
        self.decl.let_of_local(&self.lets)
    }

    /// Every binding in source order. Its index is its number in the plan.
    pub fn all_lets(&self) -> &[FlowLet] {
        self.lets.all()
    }

    /// The top-level initializers to walk, with their original plan numbers.
    pub fn direct_lets(&self) -> impl Iterator<Item = (usize, &FlowLet)> {
        self.all_lets().iter().enumerate()
    }

    pub fn let_at(&self, k: usize) -> &FlowLet {
        &self.lets.0[k]
    }

    pub(super) fn set_lets(&mut self, lets: impl Iterator<Item = FlowLet>) {
        self.lets = Lets(lets.collect());
    }
}

impl Lets {
    pub(super) fn all(&self) -> &[FlowLet] {
        &self.0
    }

    pub(super) fn all_mut(&mut self) -> &mut [FlowLet] {
        &mut self.0
    }
}
