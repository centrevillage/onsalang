//! W8-05 U2: the relation of two steps ([`meet`]) over every pair of its
//! kinds of steps: fields of one key and of two (of one kind and of two),
//! an index, a field of one variant, of another field of it, of another
//! variant, and the whole of an enum value (`Payload(None)`).

use crate::overlap::{Key, Meet, Step, meet};

/// A key of a field of two kinds: a name and a number.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum K {
    Name(char),
    Number(u32),
}

impl Key for K {
    fn apart(self, other: K) -> bool {
        match (self, other) {
            (K::Name(a), K::Name(b)) => a != b,
            (K::Number(a), K::Number(b)) => a != b,
            _ => false,
        }
    }
}

/// The relation the table of [`meet`]'s doc gives `a` and `b`, written out
/// pair by pair.
fn table(a: Step<K>, b: Step<K>) -> Meet {
    use Meet::*;
    use Step::*;
    match (a, b) {
        (Payload(None), _) | (_, Payload(None)) => Over,
        (Field(K::Name(x)), Field(K::Name(y))) => {
            if x == y {
                Next
            } else {
                Apart
            }
        }
        (Field(K::Number(x)), Field(K::Number(y))) => {
            if x == y {
                Next
            } else {
                Apart
            }
        }
        (Field(_), Field(_)) => Next,
        (Index, Index) => Next,
        (Field(_), Index) | (Index, Field(_)) => Next,
        (Payload(Some((t, x))), Payload(Some((u, y)))) => {
            if t == u && x != y {
                Apart
            } else {
                Next
            }
        }
        (Payload(Some(_)), Field(_) | Index) | (Field(_) | Index, Payload(Some(_))) => Next,
    }
}

const STEPS: [Step<K>; 9] = [
    Step::Field(K::Name('a')),
    Step::Field(K::Name('b')),
    Step::Field(K::Number(0)),
    Step::Field(K::Number(1)),
    Step::Index,
    Step::Payload(Some((0, 0))),
    Step::Payload(Some((0, 1))),
    Step::Payload(Some((1, 0))),
    Step::Payload(None),
];

#[test]
fn meet_gives_the_table_of_every_pair_of_steps() {
    for a in STEPS {
        for b in STEPS {
            assert_eq!(meet(a, b), table(a, b), "{a:?} {b:?}");
            assert_eq!(meet(a, b), meet(b, a), "symmetric: {a:?} {b:?}");
        }
    }
}

/// A few rows by name, so that the table above is not checked against
/// itself alone.
#[test]
fn meet_parts_different_fields_and_fields_of_one_variant_alone() {
    let n = |x| Step::Field(K::Name(x));
    assert_eq!(meet(n('a'), n('b')), Meet::Apart);
    assert_eq!(meet(n('a'), n('a')), Meet::Next);
    assert_eq!(meet(n('a'), Step::Field(K::Number(0))), Meet::Next, "a name and a number: no typed place");
    assert_eq!(meet(Step::<K>::Payload(Some((0, 0))), Step::Payload(Some((0, 1)))), Meet::Apart);
    assert_eq!(meet(Step::<K>::Payload(Some((0, 0))), Step::Payload(Some((1, 1)))), Meet::Next, "two variants");
    assert_eq!(meet(n('a'), Step::Index), Meet::Next, "a field and an index: no typed place");
    assert_eq!(meet(Step::<K>::Payload(None), Step::Payload(None)), Meet::Over);
    assert_eq!(meet(Step::Field(1u32), Step::Field(2)), Meet::Apart, "of `u32`, Core's");
}
