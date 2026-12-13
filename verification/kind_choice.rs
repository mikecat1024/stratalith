use crate::{
    DocumentEdit, NodeEdit, NodeKind, OperationId,
    catalog::{Events, State, Table, patch, replay, seed, step},
};
use vstd::prelude::*;

verus! {
pub(crate) type Row = (NodeEdit, bool);
pub(crate) type Rows = Seq<Row>;

pub(crate) open spec fn observed(s: State, key: OperationId) -> (Option<NodeKind>, bool) {
    (if s.0.contains_key(key) { Some(s.0[key]) } else { None }, s.1.contains(key))
}

pub(crate) open spec fn definition(key: OperationId, active_only: bool) -> spec_fn(Row) -> Option<NodeKind> {
    |row: Row| match row.0 {
        NodeEdit::Kind { node, kind } if node == key && (!active_only || row.1) => Some(kind),
        _ => None,
    }
}

pub(crate) open spec fn deletion_mark(key: OperationId) -> spec_fn(Row) -> Option<bool> {
    |row: Row| match row.0 {
        NodeEdit::Kind { node, .. } if node == key && row.1 => Some(false),
        NodeEdit::Remove(node) if node == key && row.1 => Some(true),
        _ => None,
    }
}

// Select directly from the input history. An active definition wins even
// if a later removal hides it. Without one, the original kind wins, then
// the first inactive definition, which creates a hidden anchor.
pub(crate) open spec fn expected(s: State, rows: Rows, n: int, key: OperationId)
    -> (Option<NodeKind>, bool)
    recommends 0 <= n <= rows.len(),
{
    let xs = rows.take(n);
    let all = xs.filter_map(definition(key, false));
    let active = xs.filter_map(definition(key, true));
    let marks = xs.filter_map(deletion_mark(key));
    let (original, removed) = observed(s, key);
    let fallback = original.is_none() && all.len() > 0;
    let kind = if active.len() > 0 { Some(active.last()) }
        else if fallback { Some(all[0]) } else { original };
    let hidden = if marks.len() > 0 { marks.last() } else { removed || fallback };
    (kind, hidden)
}

pub(crate) open spec fn fold(s: State, rows: Rows, n: int) -> State
    recommends 0 <= n <= rows.len(),
    decreases n,
{
    if n <= 0 { s }
    else { step(fold(s, rows, n-1), rows[n-1].0, rows[n-1].1) }
}

proof fn grow<T>(rows: Rows, i: int, select: spec_fn(Row) -> Option<T>)
    requires 0 <= i < rows.len(),
    ensures ({
        let before = rows.take(i).filter_map(select);
        rows.take(i+1).filter_map(select) == match select(rows[i]) {
            Some(x) => before.push(x),
            None => before,
        }
    }),
{
    let before = rows.take(i).filter_map(select);
    let after = rows.take(i+1).filter_map(select);
    rows.lemma_filter_map_take_succ(select, i);
    match select(rows[i]) {
        Some(x) => { assert(after =~= before.push(x)); },
        None => { assert(after =~= before); },
    }
}

pub(crate) proof fn mixed(s: State, rows: Rows, n: int, key: OperationId)
    requires 0 <= n <= rows.len(),
    ensures observed(fold(s, rows, n), key) == expected(s, rows, n, key),
        fold(s, rows, n).0.contains_key(key) ==
            (s.0.contains_key(key) || rows.take(n).filter_map(definition(key, false)).len() > 0),
        ({
            let marks = rows.take(n).filter_map(deletion_mark(key));
            marks.len() > 0 && !marks.last() ==> fold(s, rows, n).0.contains_key(key)
        }),
    decreases n,
{
    if n == 0 {
        assert(rows.take(n) =~= seq![]);
        return;
    }
    let i = n-1;
    mixed(s, rows, i, key);
    grow(rows, i, definition(key, false));
    grow(rows, i, definition(key, true));
    grow(rows, i, deletion_mark(key));
    let before = fold(s, rows, i);
    let all = rows.take(i).filter_map(definition(key, false));
    let active = rows.take(i).filter_map(definition(key, true));
    let marks = rows.take(i).filter_map(deletion_mark(key));
    assert(fold(s, rows, n) == step(before, rows[i].0, rows[i].1));
    match rows[i].0 {
        NodeEdit::Kind { node, kind } if node == key => {
            if rows[i].1 {
                assert(active.push(kind).last() == kind);
                assert(!marks.push(false).last());
            } else if !before.0.contains_key(key) {
                assert(all.len() == 0 && active.len() == 0);
                assert(all.push(kind)[0] == kind);
                assert(marks.len() == 0 || marks.last());
            } else if all.len() > 0 {
                assert(all.push(kind)[0] == all[0]);
            } else {
                assert(s.0.contains_key(key));
            }
        },
        NodeEdit::Remove(node) if node == key && rows[i].1 => {
            assert(marks.push(true).last());
        },
        _ => {},
    }
}

pub(crate) open spec fn tagged(edits: Seq<NodeEdit>, active: bool) -> Rows {
    edits.map_values(|edit: NodeEdit| (edit, active))
}

pub(crate) proof fn bridge(s: State, edits: Seq<NodeEdit>, active: bool, n: int)
    requires 0 <= n <= edits.len(),
    ensures fold(s, tagged(edits, active), n) == patch(s, edits, active, n),
    decreases n,
{
    if n > 0 {
        bridge(s, edits, active, n-1);
        assert(tagged(edits, active)[n-1] == (edits[n-1], active));
    }
}

pub(crate) proof fn choice(s: State, edits: Seq<NodeEdit>, active: bool, n: int, key: OperationId)
    requires 0 <= n <= edits.len(),
    ensures observed(patch(s, edits, active, n), key) == expected(s, tagged(edits, active), n, key),
{
    bridge(s, edits, active, n);
    mixed(s, tagged(edits, active), n, key);
}

// An undo record has already contributed to the activity flags. Only its
// target patches supply edits to the ordered stream.
pub(crate) open spec fn flatten(events: Events, n: int) -> Rows
    recommends 0 <= n <= events.len(),
    decreases n,
{
    if n <= 0 { seq![] } else {
        let before = flatten(events, n-1);
        match events[n-1].0.edit {
            DocumentEdit::Patch(edits) => before + tagged(edits@, events[n-1].1),
            DocumentEdit::SetUndone { .. } => before,
        }
    }
}

proof fn split(s: State, a: Rows, b: Rows, n: int)
    requires 0 <= n <= a.len() + b.len(),
    ensures fold(s, a+b, n) == if n <= a.len() {
        fold(s, a, n)
    } else {
        fold(fold(s, a, a.len() as int), b, n-a.len())
    },
    decreases n,
{
    if n > 0 {
        split(s, a, b, n-1);
        if n <= a.len() {
            assert((a+b)[n-1] == a[n-1]);
        } else {
            let mid = fold(s, a, a.len() as int);
            if n-1 == a.len() { assert(fold(mid, b, 0) == mid); }
            assert(fold(s, a+b, n-1) == fold(mid, b, n-1-a.len()));
            assert((a+b)[n-1] == b[n-1-a.len()]);
        }
    }
}

pub(crate) proof fn flattened(kinds: Table, events: Events, n: int)
    requires 0 <= n <= events.len(),
    ensures replay(kinds, events, n) ==
        fold(seed(kinds), flatten(events, n), flatten(events, n).len() as int),
    decreases n,
{
    if n > 0 {
        flattened(kinds, events, n-1);
        let (op, active) = events[n-1];
        if let DocumentEdit::Patch(edits) = op.edit {
            let a = flatten(events, n-1);
            let b = tagged(edits@, active);
            split(seed(kinds), a, b, (a+b).len() as int);
            bridge(replay(kinds, events, n-1), edits@, active, edits.len() as int);
        }
    }
}

pub(crate) proof fn catalog_choice(kinds: Table, events: Events, n: int, key: OperationId)
    requires 0 <= n <= events.len(),
    ensures observed(replay(kinds, events, n), key) ==
        expected(seed(kinds), flatten(events, n), flatten(events, n).len() as int, key),
{
    flattened(kinds, events, n);
    let rows = flatten(events, n);
    mixed(seed(kinds), rows, rows.len() as int, key);
}
}
