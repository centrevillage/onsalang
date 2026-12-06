//! The relation of two steps into a value at the same place of their paths
//! (§5.2, S-796, D-03): the one of sema's index of §7 (`modes::deps`) and of
//! Core's paths and its index of the reads, each putting its steps to [`Step`].

/// A step into a value: a field of a struct or an element of a tuple, by
/// its key; an element of an array at any index; a field of a variant, by
/// its tag and field, or (`None`) the whole of the enum value.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Step<K> {
    Field(K),
    Index,
    Payload(Option<(u32, u32)>),
}

/// The key of a field step: two are apart when of one kind and different.
/// Two of different kinds (a name and a number) no typed place has at one
/// step, and are not apart.
pub trait Key: Copy {
    fn apart(self, other: Self) -> bool;
}

impl Key for u32 {
    fn apart(self, other: u32) -> bool {
        self != other
    }
}

/// How two paths go on past a step of each: apart (no storage shared), on
/// to their next steps, or over (sharing storage whatever steps follow).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Meet {
    Apart,
    Next,
    Over,
}

/// The relation of steps `a` and `b`, symmetric (`*`: of a pair no typed
/// place has at one step, so on the side of overlapping):
///
/// | `a` \ `b`          | `Field(y)`        | `Index` | `Payload(Some((u, y)))`        | `Payload(None)` |
/// |--------------------|-------------------|---------|--------------------------------|-----------------|
/// | `Field(x)`         | `Apart` if `x.apart(y)`, else `Next` (`*` of two kinds) | `Next*` | `Next*` | `Over*` |
/// | `Index`            | `Next*`           | `Next`  | `Next*`                        | `Over*`         |
/// | `Payload(Some((t, x)))` | `Next*`      | `Next*` | `Apart` if `t == u && x != y`, else `Next` | `Over*` |
/// | `Payload(None)`    | `Over*`           | `Over*` | `Over*`                        | `Over`          |
///
/// Two variants go on (`Next`): a later step of different fields still
/// parts them, as no place of a payload is written.
pub fn meet<K: Key>(a: Step<K>, b: Step<K>) -> Meet {
    match (a, b) {
        (Step::Payload(None), _) | (_, Step::Payload(None)) => Meet::Over,
        (Step::Field(x), Step::Field(y)) if x.apart(y) => Meet::Apart,
        (Step::Payload(Some((t, x))), Step::Payload(Some((u, y)))) if t == u && x != y => Meet::Apart,
        _ => Meet::Next,
    }
}
