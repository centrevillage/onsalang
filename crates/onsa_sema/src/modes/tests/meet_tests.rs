//! W8-05 U2: the index of §7 reads the relation of two steps
//! ([`crate::overlap::meet`]) alone: over every pair of the steps of a place
//! (two names, two numbers, an index, a payload), two places of one step
//! meet (`Deps::meets`, through `advance`) unless the steps are apart, and
//! two places with different fields after them only when the steps are over.

use crate::body::LocalId;
use crate::modes::deps::Deps;
use crate::modes::place::{Place, Proj};
use crate::overlap::{Meet, meet};

#[test]
fn the_index_of_section_7_meets_by_the_relation_of_steps() {
    let steps =
        [Proj::Field("a".into()), Proj::Field("b".into()), Proj::Elem(0), Proj::Elem(1), Proj::Index, Proj::Payload];
    let place = |proj: &[Proj]| Place { root: LocalId(0), proj: proj.to_vec() };
    let (deps, field) = (Deps::default(), |f: &str| Proj::Field(f.into()));
    for x in &steps {
        for y in &steps {
            let m = meet(x.step(), y.step());
            assert_eq!(
                deps.meets(&place(std::slice::from_ref(x)), &place(std::slice::from_ref(y))),
                m != Meet::Apart,
                "{x:?} {y:?}"
            );
            let (a, b) = (place(&[x.clone(), field("p")]), place(&[y.clone(), field("q")]));
            assert_eq!(deps.meets(&a, &b), m == Meet::Over, "{x:?} {y:?} then two fields");
        }
    }
}
