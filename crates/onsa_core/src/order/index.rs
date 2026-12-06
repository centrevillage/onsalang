//! The reads of the earlier children of a node by their places (W8-03 C4b,
//! memo 2.1): a tree of the steps of their paths from the root, in which a
//! write finds the reads it meets (the relation of `paths::meets`) by the
//! nodes of its own steps alone, and takes them out ([`Index::met`]). Each
//! read is put in once and taken out once, and a node cut off is never
//! reached again, so the writes of a node cost a time of their steps and
//! of the reads put in (memo 3).

use std::collections::HashMap;

use onsa_sema::overlap::Meet;

use crate::paths::{Path, Step, meet};

/// What the tree holds of a read: of [`Pending`](super::Pending), the child
/// and the index of the read in `Walk::reads`.
pub(crate) type Entry = (u32, u32);

/// The key of a child of [`Index::by`]: under node 0, a root by its local;
/// else its step (an index any, as [`meet`] parts none).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Key {
    Root(u32),
    Step(Step),
}

/// A node of the tree: the reads whose paths end at it, and its children
/// with the keys of their steps, those of a field apart from the others
/// (a write of a field step meets of them its own alone, found by its key).
#[derive(Debug, Default)]
struct Node {
    at: Vec<Entry>,
    fields: Vec<(Key, u32)>,
    others: Vec<(Key, u32)>,
}

/// The reads put in, by place; a read of no known place apart (`None`, it
/// meets every write).
#[derive(Debug, Default)]
pub(crate) struct Index {
    /// Node 0, when any, is above the roots. A node cut off is left empty.
    nodes: Vec<Node>,
    /// The child of a node by its [`Key`].
    by: HashMap<(u32, Key), u32>,
    unknown: Vec<Entry>,
}

impl Index {
    /// Read `e` of the place `path` put in.
    pub(crate) fn insert(&mut self, path: Option<&Path>, e: Entry) {
        let Some(p) = path else { return self.unknown.push(e) };
        if self.nodes.is_empty() {
            self.nodes.push(Node::default());
        }
        let mut n = self.child(0, Key::Root(p.root.0));
        for &s in &p.steps {
            n = self.child(n, Key::Step(s));
        }
        self.nodes[n as usize].at.push(e);
    }

    /// The child of node `n` by key `k`, made when there is none.
    fn child(&mut self, n: u32, k: Key) -> u32 {
        let next = self.nodes.len() as u32;
        let c = *self.by.entry((n, k)).or_insert(next);
        if c == next {
            self.nodes.push(Node::default());
            let node = &mut self.nodes[n as usize];
            match k {
                Key::Step(Step::Field(_)) => node.fields.push((k, c)),
                _ => node.others.push((k, c)),
            }
        }
        c
    }

    /// The reads that write `w` may meet (`paths::meets`), taken out to
    /// `out`: those of no known place; of `w` of none, all of them, the tree
    /// made anew; else those on the way of its steps (a read a prefix of
    /// `w`, or apart from it only by an index), and below its end (`w` a
    /// prefix of the read), whose nodes are cut off.
    pub(crate) fn met(&mut self, w: Option<&Path>, out: &mut Vec<Entry>) {
        out.append(&mut self.unknown);
        let Some(w) = w else {
            self.nodes.drain(..).for_each(|mut n| out.append(&mut n.at));
            return self.by.clear();
        };
        if let Some(&n) = self.by.get(&(0, Key::Root(w.root.0))) {
            self.down(n, &w.steps, out);
        }
    }

    /// [`Index::met`] from node `n`, where `steps` are left of the write: to
    /// each child its step does not part ([`meet`]), with the rest of the
    /// steps, or none past an over. Of the children by a field, a step of a
    /// field tries its own alone, by its key: the others are apart.
    fn down(&mut self, n: u32, steps: &[Step], out: &mut Vec<Entry>) {
        out.append(&mut self.nodes[n as usize].at);
        let Some((&s, rest)) = steps.split_first() else { return self.cut(n, out) };
        let field = matches!(s, Step::Field(_));
        if field && let Some(&c) = self.by.get(&(n, Key::Step(s))) {
            self.down(c, rest, out);
        }
        let fields = if field { 0 } else { self.nodes[n as usize].fields.len() };
        // The children of `n` are not cut while it is: those of a child are.
        for i in 0..fields + self.nodes[n as usize].others.len() {
            let node = &self.nodes[n as usize];
            let (Key::Step(k), c) = (if i < fields { node.fields[i] } else { node.others[i - fields] }) else {
                continue;
            };
            match meet(s, k) {
                Meet::Apart => {}
                Meet::Next => self.down(c, rest, out),
                Meet::Over => self.down(c, &[], out),
            }
        }
    }

    /// The reads below node `n` (its own taken out already) taken out to
    /// `out`, its children cut off.
    fn cut(&mut self, n: u32, out: &mut Vec<Entry>) {
        if self.nodes[n as usize].fields.is_empty() && self.nodes[n as usize].others.is_empty() {
            return;
        }
        let mut stack = vec![n];
        while let Some(n) = stack.pop() {
            let node = &mut self.nodes[n as usize];
            let kids = std::mem::take(&mut node.fields).into_iter().chain(std::mem::take(&mut node.others));
            for (k, c) in kids {
                self.by.remove(&(n, k));
                out.append(&mut self.nodes[c as usize].at);
                stack.push(c);
            }
        }
    }
}
