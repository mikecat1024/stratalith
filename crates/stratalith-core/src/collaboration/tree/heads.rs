//! Greatest accepted operation per writer, including history operations.
use super::{OperationId, writer::Writer};
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use crate::writer;
#[cfg(verus_keep_ghost)]
use vstd::{
    prelude::*,
    std_specs::{
        btree::{btree_map_wf, increasing_seq, lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq,
            lemma_btree_map_insert_ensures_if_obeys_cmp_concrete_eq},
        cmp::OrdSpec, iter::IteratorSpec,
    },
};

pub(crate) type Heads = BTreeMap<Writer, OperationId>;

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn valid(h: &Heads) -> bool {
    &&& btree_map_wf(h)
    &&& forall|k: Writer| #[trigger] h@.contains_key(k) ==> h@[k].writer == k.0
}

pub(crate) open spec fn updated(
    a: Map<Writer, OperationId>, b: Map<Writer, OperationId>, id: OperationId,
) -> bool {
    let k = Writer(id.writer);
    b == if !a.contains_key(k) || a[k].sequence < id.sequence
            || a[k].sequence == id.sequence && a[k].operation < id.operation {
        a.insert(k, id)
    } else { a }
}

pub(crate) open spec fn dependency_list(h: &Heads, xs: Seq<OperationId>) -> bool {
    &&& xs.len() == h@.dom().len()
    &&& forall|i: int| 0 <= i < xs.len() ==> {
        let id = #[trigger] xs[i];
        h@.contains_key(Writer(id.writer)) && h@[Writer(id.writer)] == id
    }
    &&& forall|w: Writer| #[trigger] h@.contains_key(w) ==> xs.contains(h@[w])
    &&& forall|i: int, j: int| 0 <= i < j < xs.len() ==>
        Writer((#[trigger] xs[i]).writer).cmp_spec(&Writer((#[trigger] xs[j]).writer)) is Less
}

proof fn ordered(h: &Heads, rows: Seq<(&Writer, &OperationId)>, xs: Seq<OperationId>)
    requires
        valid(h), rows.len() == h@.dom().len(), xs.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> {
            let kv = #[trigger] rows[i];
            h@.contains_key(*kv.0) && h@[*kv.0] == *kv.1 && xs[i] == *kv.1
        },
        forall|k: Writer| #[trigger] h@.contains_key(k) ==> rows.contains((&k, &h@[k])),
        increasing_seq(rows.map_values(|kv: (&Writer, &OperationId)| *kv.0)),
    ensures dependency_list(h, xs),
{
    writer::order_laws();
    let keys = rows.map_values(|kv: (&Writer, &OperationId)| *kv.0);
    assert forall|i: int| 0 <= i < xs.len() implies {
        let id = #[trigger] xs[i];
        h@.contains_key(Writer(id.writer)) && h@[Writer(id.writer)] == id
    } by {
        assert(h@.contains_key(*rows[i].0));
        assert(Writer(xs[i].writer) == *rows[i].0);
    }
    assert forall|w: Writer| #[trigger] h@.contains_key(w) implies xs.contains(h@[w]) by {
        let i = rows.index_of((&w, &h@[w]));
        assert(rows[i] == (&w, &h@[w]));
        assert(xs[i] == h@[w]);
    }
    assert forall|i: int, j: int| 0 <= i < j < xs.len() implies
        Writer((#[trigger] xs[i]).writer).cmp_spec(&Writer((#[trigger] xs[j]).writer)) is Less by {
        assert(keys[i] == *rows[i].0 && keys[j] == *rows[j].0);
        assert(keys[i].cmp_spec(&keys[j]) is Less);
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures valid(&r), r@ == Map::empty(),
))]
pub(crate) fn empty() -> Heads {
    BTreeMap::new()
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires valid(old(h)),
    ensures valid(final(h)), updated(old(h)@, final(h)@, id),
))]
pub(crate) fn record(h: &mut Heads, id: OperationId) {
    let k = Writer(id.writer);
    #[cfg(verus_keep_ghost)]
    proof! { writer::order_laws(); }
    let current = h.get(&k);
    #[cfg(verus_keep_ghost)]
    proof! { lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq(h, &k, current); }
    if let Some(head) = current {
        if head.sequence > id.sequence
            || head.sequence == id.sequence && head.operation >= id.operation
        {
            return;
        }
    }
    let _prior = h.insert(k, id);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_btree_map_insert_ensures_if_obeys_cmp_concrete_eq(old(h), h, k, id, _prior);
        assert forall|w: Writer| #[trigger] h@.contains_key(w) implies h@[w].writer == w.0 by {
            if w != k { assert(old(h)@.contains_key(w)); }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires valid(h),
    ensures dependency_list(h, r@), h@ == Map::empty() ==> r@ == seq![],
))]
pub(crate) fn dependencies(h: &Heads) -> Vec<OperationId> {
    #[cfg(verus_keep_ghost)]
    proof! { writer::order_laws(); }
    let mut out = Vec::with_capacity(h.len());
    let mut iter = h.iter();
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost rows = iter.remaining(); }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i: int| 0 <= i < rows.len() implies {
            let kv = #[trigger] rows[i];
            h@.contains_key(*kv.0) && h@[*kv.0] == *kv.1
        } by {
            assert(h@.contains_key(*rows[i].0));
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            valid(h), rows.len() == h@.dom().len(), out@.len() <= rows.len() <= usize::MAX,
            iter.remaining() == rows.skip(out@.len() as int),
            increasing_seq(rows.map_values(|kv: (&Writer, &OperationId)| *kv.0)),
            forall|k: Writer| #[trigger] h@.contains_key(k) ==> rows.contains((&k, &h@[k])),
            forall|i: int| 0 <= i < rows.len() ==> {
                let kv = #[trigger] rows[i];
                h@.contains_key(*kv.0) && h@[*kv.0] == *kv.1
            },
            forall|i: int| 0 <= i < out@.len() ==> #[trigger] out@[i] == *rows[i].1,
        decreases rows.len() - out@.len(),
    ))]
    loop {
        let Some((_, id)) = iter.next() else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(out@.len() == rows.len());
                ordered(h, rows, out@);
                if h@ == Map::empty() { assert(out@ =~= seq![]); }
            }
            return out;
        };
        #[cfg(verus_keep_ghost)]
        proof! { assert(*id == *rows[out@.len() as int].1); }
        out.push(*id);
    }
}

use super::{DocumentEdit, DocumentOperation};

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires valid(h),
    ensures r.id == id, r.edit == edit, dependency_list(h, r.dependencies@),
        h@ == Map::empty() ==> r.dependencies@ == seq![],
))]
pub(crate) fn operation(h: &Heads, id: OperationId, edit: DocumentEdit) -> DocumentOperation {
    DocumentOperation { id, dependencies: dependencies(h), edit }
}
