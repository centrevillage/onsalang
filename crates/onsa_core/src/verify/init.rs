//! V-17 (R-92, W8-07): what the `init` of a flow writes of the place of its
//! result. Each field its record (`FlowMeta::states`) says `Set` is written,
//! at least once, at the top of the body or of the body of a loop over all
//! the replicas: the whole field, or each `Set` field of its replica so,
//! down the same way. The order of the writes is not checked (U5). Linear in
//! the body and the fields, times the depth of the replicas.

use std::collections::{HashMap, HashSet};

use super::*;
use crate::lower::flow::{FlowMeta, StateField};
use onsa_sema::flow::FieldInit;

/// A step of a place written at `init` from its local: a field, or each
/// element of an array, by a loop over all its indices.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Key {
    Field(u32),
    Each,
}

/// Of a loop at the top: its variable, its first value and its count.
type Loop = (LocalId, i128, i128);

/// The records of the types of a state, by type.
type Records<'m> = HashMap<TypeId, &'m [StateField]>;

/// Of the index `i`, the variable of one of `loops` read from its first
/// value, not in `used`, which it then is: the count of its loop.
fn each(i: &Expr, loops: &[Loop], used: &mut Vec<LocalId>) -> Option<i128> {
    let (v, from) = match &i.kind {
        ExprKind::Local(v) => (*v, 0),
        ExprKind::Binary { op: BinOp::Sub, overflow: Overflow::Wrap, lhs, rhs } => match (&lhs.kind, &rhs.kind) {
            (ExprKind::Local(v), ExprKind::Lit(Lit::Int(from))) => (*v, *from),
            _ => return None,
        },
        _ => return None,
    };
    let &(_, _, n) = loops.iter().find(|&&(l, lo, _)| l == v && lo == from)?;
    (!used.contains(&v)).then(|| used.push(v)).map(|()| n)
}

/// The local of the place `init` writes and returns, the one place of it.
fn place(f: &FnDef) -> Option<LocalId> {
    f.result_local()
}

impl<'a> V<'a> {
    /// V-17 of `f`, the `init` of `fl`, of body `body`: its records first.
    pub(super) fn init_sets(&mut self, fl: &'a FlowMeta, f: &FnDef, body: &Block) -> R<()> {
        self.at = Some(f.span);
        let mut records = Records::new();
        for (t, fields) in &fl.states {
            let n = self.struct_fields(*t)?.len();
            if n != fields.len() {
                return Err(self.err(Rule::V17, format!("a record of {} fields of the type of {n}", fields.len())));
            }
            if let Some(k) = fields.iter().position(|x| x.below.is_some() && x.init != FieldInit::Set) {
                return Err(self.err(Rule::V17, format!("the field {k} below a length is not `Set`")));
            }
            records.insert(*t, &fields[..]);
        }
        let Some(s) = place(f) else { return Err(self.err(Rule::V17, "an `init` with no local of its result")) };
        let mut written = HashSet::new();
        self.top_writes(&body.stmts, s, &mut Vec::new(), &mut written)?;
        let mut at = Vec::new();
        if self.covered(&mut at, self.local_ty(s)?, (&written, &records))? {
            return Ok(());
        }
        let path: String =
            at.iter().map(|k| if let Key::Field(k) = k { format!(".{k}") } else { "[*]".into() }).collect();
        Err(self.err(Rule::V17, format!("the field `s{path}` set at `init` is not written at the top")))
    }

    fn struct_fields(&self, t: TypeId) -> R<&'a [(String, CTy)]> {
        match &self.ty(t)?.kind {
            TypeDefKind::Struct { fields } => Ok(fields),
            _ => Err(self.err(Rule::V17, format!("a record of the state of the type {}, not a struct", t.0))),
        }
    }

    /// The places of `s` the statements `stmts` write, each by its keys,
    /// into `out`: of an assignment, and in the bodies of the loops with
    /// literal ends among them, in `loops`.
    fn top_writes(&self, stmts: &[Stmt], s: LocalId, loops: &mut Vec<Loop>, out: &mut HashSet<Vec<Key>>) -> R<()> {
        let int = |e: &Expr| if let ExprKind::Lit(Lit::Int(i)) = e.kind { Some(i) } else { None };
        for st in stmts {
            match &st.kind {
                StmtKind::Assign(p, _) => {
                    if let Some((keys, _)) = self.keys(p, s, loops, &mut Vec::new())? {
                        out.insert(keys);
                    }
                }
                StmtKind::ForRange { local, lo, hi, body, inclusive } => {
                    let (Some(lo), Some(hi)) = (int(lo), int(hi)) else { continue };
                    loops.push((*local, lo, hi - lo + i128::from(*inclusive)));
                    self.top_writes(&body.stmts, s, loops, out)?;
                    loops.pop();
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// The keys of `p` from `s` and its type, `None` of another place: an
    /// index is of each element when it is the variable of one of `loops`
    /// of as many values as the array, not in `used`, read as is of a first
    /// 0 or as `v -% from` of a first `from`.
    fn keys(&self, p: &Place, s: LocalId, loops: &[Loop], used: &mut Vec<LocalId>) -> R<Option<(Vec<Key>, CTy)>> {
        let base = match p {
            Place::Local(l) => return if *l == s { Ok(Some((Vec::new(), self.local_ty(s)?))) } else { Ok(None) },
            Place::Payload(..) | Place::Pick { .. } => return Ok(None),
            Place::Field(b, _) | Place::Index(b, ..) => b,
        };
        let Some((mut keys, t)) = self.keys(base, s, loops, used)? else { return Ok(None) };
        let (key, ty) = match (p, self.kind(t)?) {
            (Place::Field(_, k), TyKind::Struct(id) | TyKind::Ref(id)) => {
                (Key::Field(*k), self.struct_fields(*id)?.get(*k as usize).map(|f| f.1))
            }
            (Place::Index(_, i, ..), &TyKind::Array(e, n)) => {
                (Key::Each, (each(i, loops, used) == Some(i128::from(n))).then_some(e))
            }
            _ => return Ok(None),
        };
        keys.push(key);
        Ok(ty.map(|t| (keys, t)))
    }

    /// Whether the place at the keys `at`, of type `t`, is written (of
    /// `written`): whole, or of a struct of a record each `Set` field, of an
    /// array of them each element; else `at` is left at the first one not.
    fn covered(&self, at: &mut Vec<Key>, t: CTy, (written, records): (&HashSet<Vec<Key>>, &Records)) -> R<bool> {
        let record = |t: CTy| match self.kind(t) {
            Ok(TyKind::Struct(r) | TyKind::Ref(r)) => records.get(r).map(|fields| (*r, *fields)),
            _ => None,
        };
        // Setting the pointer does not initialize the fields it points at.
        if matches!(self.kind(t)?, TyKind::Ref(_)) {
            if !written.contains(at) {
                return Ok(false);
            }
        } else if written.contains(at) {
            return Ok(true);
        }
        let all = match (self.kind(t)?, record(t)) {
            (_, Some((r, fields))) => {
                for (k, (x, f)) in (0u32..).zip(fields.iter().zip(self.struct_fields(r)?)) {
                    at.push(Key::Field(k));
                    if x.init == FieldInit::Set && !self.covered(at, f.1, (written, records))? {
                        return Ok(false);
                    }
                    at.pop();
                }
                return Ok(true);
            }
            (&TyKind::Array(e, _), None) if record(e).is_some() => {
                at.push(Key::Each);
                self.covered(at, e, (written, records))?
            }
            _ => return Ok(false),
        };
        if all {
            at.pop();
        }
        Ok(all)
    }
}
