//! Structural patches are ordered by their Lamport stamp, independently
//! of the order in which the operation log received them.
use super::{DocumentOperation, OperationId, OperationLog, UndoState, structure::Structure};
use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use crate::{catalog::{self, Events, Table}, kind_choice, scan_order::{canonical, stamps}, undo_order};
#[cfg(verus_keep_ghost)]
use vstd::{
    prelude::*,
    std_specs::{btree::{btree_set_wf, increasing_seq}, cmp::OrdSpec, iter::IteratorSpec},
};

type Stamp = (u64, OperationId);
type Log = OperationLog<OperationId, DocumentOperation>;

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn covered(log: &Log, index: Set<Stamp>) -> bool {
    forall|p: Stamp| #[trigger] index.contains(p) ==> log.index().contains_key(p.1)
}

pub(crate) open spec fn sorted(index: Set<Stamp>, rows: Seq<Stamp>) -> bool {
    &&& rows.to_set() == index
    &&& forall|i: int, j: int| 0 <= i < j < rows.len() ==>
        undo_order::later(#[trigger] rows[j], #[trigger] rows[i])
}

pub(crate) open spec fn events(log: &Log, groups: &UndoState, rows: Seq<Stamp>) -> Events {
    rows.map_values(|p: Stamp| {
        let op = log.entries()[log.index()[p.1] as int];
        (op, !groups.inactive(op.id))
    })
}

pub(crate) open spec fn resolved(s: &Structure, init: Table, input: Events, n: int) -> bool {
    let state = catalog::replay(init, input, n);
    let edits = kind_choice::flatten(input, n);
    &&& s.represents(state)
    &&& forall|key: OperationId| #[trigger] kind_choice::observed(state, key) ==
        kind_choice::expected(catalog::seed(init), edits, edits.len() as int, key)
}

pub(crate) open spec fn scanned(
    log: &Log, groups: &UndoState, index: Set<Stamp>, s: &Structure,
) -> bool {
    let rows = stamps(index);
    &&& sorted(index, rows)
    &&& exists|init: Table| {
        &&& catalog::initial(init)
        &&& #[trigger] resolved(s, init, events(log, groups, rows), rows.len() as int)
    }
}

proof fn ordered(index: Set<Stamp>, rows: Seq<&Stamp>)
    requires rows.unref().to_set() == index, increasing_seq(rows),
    ensures sorted(index, rows.unref()),
{
    crate::operation_order::order_laws();
    let xs = rows.unref();
    assert forall|i: int, j: int| 0 <= i < j < xs.len() implies
        undo_order::later(#[trigger] xs[j], #[trigger] xs[i]) by {
        assert(xs[i] == *rows[i] && xs[j] == *rows[j]);
        assert(<&Stamp as OrdSpec>::cmp_spec(&rows[i], &rows[j]) == std::cmp::Ordering::Less);
        undo_order::pair(xs[i], xs[j]);
    }
}

proof fn resolve(s: &Structure, init: Table, input: Events, n: int)
    requires 0 <= n <= input.len(), s.represents(catalog::replay(init, input, n)),
    ensures resolved(s, init, input, n),
{
    let state = catalog::replay(init, input, n);
    let edits = kind_choice::flatten(input, n);
    assert forall|key: OperationId| #[trigger] kind_choice::observed(state, key) ==
        kind_choice::expected(catalog::seed(init), edits, edits.len() as int, key) by {
        kind_choice::catalog_choice(init, input, n, key);
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires log.valid(), groups.well_formed(), btree_set_wf(index),
    ensures r.is_some() == covered(log, index@),
        r matches Some(s) ==> s.valid() && scanned(log, groups, index@, &s),
))]
pub(crate) fn replay(log: &Log, groups: &UndoState, index: &BTreeSet<Stamp>) -> Option<Structure> {
    let mut state = Structure::seeded();
    #[cfg(verus_keep_ghost)]
    proof! { crate::operation_order::order_laws(); }
    let mut iter = index.iter();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost rows = iter.remaining();
        let ghost init = state.kinds@;
        let ghost input = events(log, groups, rows.unref());
        let ghost mut n = 0int;
    }
    #[cfg(verus_keep_ghost)]
    proof! { ordered(index@, rows); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            log.valid(), groups.well_formed(), sorted(index@, rows.unref()),
            0 <= n <= rows.len(), iter.remaining() == rows.skip(n),
            input == events(log, groups, rows.unref()), input.len() == rows.len(),
            catalog::initial(init), state.valid(), state.represents(catalog::replay(init, input, n)),
            forall|i: int| 0 <= i < n ==> log.index().contains_key((#[trigger] rows[i]).1),
        decreases rows.len() - n,
    ))]
    loop {
        let Some((_, id)) = iter.next() else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|p: Stamp| #[trigger] index@.contains(p) implies
                    log.index().contains_key(p.1) by {
                    let i = choose|i: int| 0 <= i < rows.unref().len() && rows.unref()[i] == p;
                    assert(*rows[i] == p);
                }
                resolve(&state, init, input, n);
                canonical(index@, rows.unref());
                assert(scanned(log, groups, index@, &state));
            }
            return Some(state);
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::operation_order::order_laws();
            assert(*id == rows[n].1);
            assert(rows.unref()[n] == *rows[n]);
            assert(rows.unref().contains(*rows[n]));
            assert(index@.contains(*rows[n]));
        }
        let op = log.get(id)?;
        let active = !groups.is_undone(&op.id);
        #[cfg(verus_keep_ghost)]
        proof! { assert(input[n] == (*op, active)); }
        state.apply(op, active);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(state.represents(catalog::applied(catalog::replay(init, input, n), *op, active)));
            assert(iter.remaining() =~= rows.skip(n+1));
            n = n+1;
        }
    }
}
