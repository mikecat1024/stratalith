use crate::{
    Document, DocumentError, Edit, EditError, NodeId, NodeMap, OperationId, dispatch::ChangeSet,
    numbering::{assign, cursor, mapped_parent, number, prefix},
    projection_trace::{consistent, effect, prepare_effect, record_effect, reply, state},
    replay_layout::{Move, generated, replay, walk::{self, Site}},
    remap::Change, replica_write::{Destination, Projection}, reservations::plan,
    structural_width::{budget, fits}, visible_after::{covered, kept, retained}, write_trace::State,
};
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

verus! {
// Restrict the comparison to live nodes. Historical keys remain in the
// projection even when they are absent from the candidate traversal.
pub(crate) open spec fn aligned(a: State, ids: NodeMap) -> bool {
    &&& ids.valid() && ids.covers(a.0)
    &&& forall|id: NodeId| #[trigger] a.0.arena.nodes@.contains_key(id.0) ==> {
        let key = ids.key(id).unwrap();
        &&& ids.back(key) == Some(id)
        &&& a.1.contains_key(key) && a.1[key] == id
    }
}

// The input traversal must include the original keys for surviving
// nodes. Its other keys may be new or may refer to hidden nodes.
pub(crate) open spec fn retains(a: State, xs: Seq<Edit>, keys: Seq<OperationId>) -> bool {
    forall|id: NodeId| #[trigger] kept(a.0, xs, id) ==>
        exists|k: OperationId| #[trigger] a.1.contains_key(k) && a.1[k] == id && keys.contains(k)
}

proof fn survivors(view: Projection, xs: Seq<Edit>, keys: Seq<OperationId>, ids: NodeMap)
    requires retains(state(view), xs, keys), prefix(view, keys, keys.len() as int, ids),
    ensures retained(view.document, xs, ids),
{
    assert forall|id: NodeId| #[trigger] kept(view.document, xs, id)
        implies ids.key(id).is_some() by {
        let a = state(view);
        assert(kept(a.0, xs, id));
        assert(exists|k: OperationId| #[trigger] a.1.contains_key(k)
            && a.1[k] == id && keys.contains(k));
        let k = choose|k: OperationId| #[trigger] a.1.contains_key(k)
            && a.1[k] == id && keys.contains(k);
        assert(keys.contains(k));
        assert(view.known@.contains_key(k) && view.known@[k] == id);
        let i = keys.index_of(k);
        assert(keys[i] == k);
        assert(number(view, keys, i) == id);
        assert(ids.key(number(view, keys, i)) == Some(keys[i]));
    }
}

proof fn agreement(
    view: Projection, b: State, keys: Seq<OperationId>, ids: NodeMap,
    fresh: Map<OperationId, NodeId>,
)
    requires
        consistent(state(view)), consistent(b), prefix(view, keys, keys.len() as int, ids),
        ids.covers(b.0), view.known@.submap_of(b.1),
        b.1 == view.known@.union_prefer_right(fresh),
        forall|k: OperationId| #[trigger] fresh.contains_key(k) ==> ids.key(fresh[k]) == Some(k),
    ensures aligned(b, ids),
{
    assert forall|id: NodeId| #[trigger] b.0.arena.nodes@.contains_key(id.0) implies {
        let k = ids.key(id).unwrap();
        &&& ids.back(k) == Some(id)
        &&& b.1.contains_key(k) && b.1[k] == id
    } by {
        let k = ids.key(id).unwrap();
        ids.inverse(id, k);
        assert(ids.back(k).is_some());
        let i = choose|i: int| 0 <= i < keys.len() && #[trigger] keys[i] == k;
        assert(ids.back(keys[i]) == Some(number(view, keys, i)));
        assert(number(view, keys, i) == id);
        if !view.known@.contains_key(k) {
            assert(view.document.arena.next_id <= id.0);
            let q = choose|q: OperationId| #[trigger] b.1.contains_key(q) && b.1[q] == id;
            if !fresh.contains_key(q) {
                assert(view.known@.contains_key(q) && view.known@[q] == id);
            }
            assert(fresh[q] == id);
            assert(ids.key(id) == Some(q));
            assert(q == k);
        } else {
            assert(view.known@[k] == id);
        }
    }
}

pub(crate) proof fn installed(
    view: Projection, b: State, xs: Seq<Edit>, keys: Seq<OperationId>,
    ids: NodeMap, changes: Option<Seq<Change>>,
)
    requires
        consistent(state(view)), consistent(b), prefix(view, keys, keys.len() as int, ids),
        retains(state(view), xs, keys),
        match changes {
            None => xs.len() == 0 && b == state(view),
            Some(cs) => effect(state(view), b, xs, ids.keys(), Ok(cs)),
        },
    ensures aligned(b, ids),
{
    survivors(view, xs, keys, ids);
    if let Some(cs) = changes {
        covered(state(view), b, xs, ids, cs);
        let next = view.document.arena.next_id;
        let p = plan(next, view.known@, ids.keys(), xs, xs.len() as int);
        assert(p.is_ok());
        let fresh = match p { Ok(f) => f, Err(_) => return };
        assert forall|k: OperationId| #[trigger] fresh.contains_key(k)
            implies ids.key(fresh[k]) == Some(k) by {
            assert((ids.keys())(fresh[k]) == Some(k));
        }
        agreement(view, b, keys, ids, fresh);
    } else {
        assert forall|id: NodeId| #[trigger] b.0.arena.nodes@.contains_key(id.0)
            implies ids.key(id).is_some() by {
            assert(kept(b.0, xs, id));
        }
        assert(view.known@.union_prefer_right(Map::empty()) =~= view.known@);
        agreement(view, b, keys, ids, Map::empty());
    }
}

// Run the allocator and visible-map update used in a structural refresh.
// The traversal and proposed edits are inputs. The proof derives agreement
// with the resulting live tree even for reinsertions and retained nodes.
pub(crate) fn refresh(
    target: &mut Destination<'_>, active: &mut NodeMap, keys: &[OperationId], edits: Vec<Edit>,
    sites: Option<&[Site]>,
) -> (r: Result<Option<ChangeSet>, EditError>)
    requires
        consistent(state(old(target).current())), btree_map_wf(&old(target).current().known),
        aligned(state(old(target).current()), *old(active)),
        fits(old(target).current().document, budget(edits@, 0)),
        keys@.no_duplicates(), retains(state(old(target).current()), edits@, keys@),
        sites.is_some() ==> walk::ordered(sites.unwrap()@) && walk::keys(sites.unwrap()@) == keys@,
    ensures
        final(target).compound() == old(target).compound(),
        final(target).published() == old(target).published(),
        old(target).compound() ==> final(target).owner() == old(target).owner(),
        consistent(state(final(target).current())), final(target).current().can_stage(),
        aligned(state(final(target).current()), *final(active)),
        r.is_err() ==> *final(active) == *old(active),
        r.is_ok() ==> prefix(old(target).current(), keys@, keys@.len() as int, *final(active)),
        r.is_ok() && sites.is_some() ==> forall|i: int| 0 <= i < keys.len() ==>
            #[trigger] mapped_parent(old(target).current(), keys@, sites.unwrap()@, i, *final(active)),
        ({
            let a = state(old(target).current());
            let b = state(final(target).current());
            match r {
                Ok(None) => edits@.len() == 0 && a == b,
                Ok(Some(cs)) => edits@.len() > 0 && effect(a, b, edits@, final(active).keys(), Ok(cs.0@)),
                Err(e) => {
                    &&& a.1 == b.1 && a.0.blocks@ == b.0.blocks@
                    &&& a.0.arena.nodes@ == b.0.arena.nodes@
                    &&& a.0.arena.next_id == b.0.arena.next_id
                    &&& (e == EditError::Document(DocumentError::NodeIdExhausted) && a == b
                        && (exists|i: int| 0 <= i < keys@.len()
                            && #[trigger] cursor(old(target).current(), keys@, i) == u64::MAX
                            && old(target).current().lookup(keys@[i]).is_none())
                        || exists|ids: NodeMap| prefix(old(target).current(), keys@, keys@.len() as int, ids)
                            && #[trigger] effect(a, b, edits@, ids.keys(), Err(e)))
                },
            }
        }),
{
    let ghost view = target.current();
    proof { crate::operation_order::order_laws(); }
    let (ids, numbered) = assign(target.view(), keys, sites);
    if let Err((i, error)) = numbered {
        assert(cursor(view, keys@, i as int) == u64::MAX);
        return Err(EditError::Document(error));
    }
    install(target, active, edits, ids, Ghost(keys@))
}

// The arbitrary-batch proof and the generated diff both use the same
// installation call after assigning the complete visible key sequence.
pub(crate) fn install(
    target: &mut Destination<'_>, active: &mut NodeMap, edits: Vec<Edit>, ids: NodeMap,
    Ghost(keys): Ghost<Seq<OperationId>>,
) -> (r: Result<Option<ChangeSet>, EditError>)
    requires
        consistent(state(old(target).current())), btree_map_wf(&old(target).current().known),
        aligned(state(old(target).current()), *old(active)),
        fits(old(target).current().document, budget(edits@, 0)),
        prefix(old(target).current(), keys, keys.len() as int, ids),
        retains(state(old(target).current()), edits@, keys),
    ensures
        final(target).compound() == old(target).compound(),
        final(target).published() == old(target).published(),
        old(target).compound() ==> final(target).owner() == old(target).owner(),
        consistent(state(final(target).current())), final(target).current().can_stage(),
        aligned(state(final(target).current()), *final(active)),
        *final(active) == if r.is_ok() { ids } else { *old(active) },
        ({
            let a = state(old(target).current());
            let b = state(final(target).current());
            match r {
                Ok(None) => edits@.len() == 0 && a == b,
                Ok(Some(cs)) => edits@.len() > 0 && effect(a, b, edits@, ids.keys(), Ok(cs.0@)),
                Err(e) => {
                    &&& effect(a, b, edits@, ids.keys(), Err(e))
                    &&& a.1 == b.1 && a.0.blocks@ == b.0.blocks@
                    &&& a.0.arena.nodes@ == b.0.arena.nodes@
                    &&& a.0.arena.next_id == b.0.arena.next_id
                },
            }
        }),
{
    let ghost view = target.current();
    let ghost a = state(view);
    proof { crate::operation_order::order_laws(); }
    proof { prepare_effect(view, edits@, ids.keys(), 0); }
    let result = target.install(active, edits, ids);
    let ghost observed = result;
    proof {
        let b = state(target.current());
        if edits@.len() > 0 {
            let answer = match observed { Ok(cs) => Ok(cs.unwrap()), Err(e) => Err(e) };
            record_effect(view, target.current(), edits@, ids.keys(), answer, 0);
            assert(effect(a, b, edits@, ids.keys(), reply(answer)));
        }
        match observed {
            Ok(cs) => installed(view, b, edits@, keys, ids, match cs {
                None => None, Some(changes) => Some(changes.0@),
            }),
            Err(e) => {
                assert(effect(a, b, edits@, ids.keys(), Err(e)));
                assert(a.1 == b.1 && a.0.arena.nodes@ == b.0.arena.nodes@);
                assert(aligned(b, *active));
            },
        }
    }
    result
}

// The seed projection establishes both directions of the initial map.
// The caller only has to name the old keys that the edits will retain.
fn first(
    doc: Document, seed: NodeMap, keys: &[OperationId], edits: Vec<Edit>,
) -> (out: (Projection, NodeMap, Result<Option<ChangeSet>, EditError>, Ghost<Projection>))
    requires
        crate::wrap::sound(doc), seed.valid(), seed.covers(doc), keys@.no_duplicates(),
        fits(doc, budget(edits@, 0)),
        forall|id: NodeId| #[trigger] kept(doc, edits@, id) ==> keys@.contains(seed.key(id).unwrap()),
    ensures ({
        let (view, active, result, start) = out;
        let a = state(start@);
        let b = state(view);
        &&& seed.projected(doc, start@) && aligned(a, seed)
        &&& view.can_stage() && consistent(b) && aligned(b, active)
        &&& result.is_ok() ==> prefix(start@, keys@, keys@.len() as int, active)
        &&& result matches Ok(Some(cs)) ==> effect(a, b, edits@, active.keys(), Ok(cs.0@))
        &&& result == Ok(None) ==> edits@.len() == 0 && a == b
        &&& result.is_err() ==> {
            &&& active == seed && a.1 == b.1
            &&& doc.blocks@ == b.0.blocks@ && doc.arena.nodes@ == b.0.arena.nodes@
            &&& doc.arena.next_id == b.0.arena.next_id
        }
    }),
{
    let mut view = seed.project(doc).unwrap();
    let ghost start = view;
    proof {
        assert forall|id: NodeId| #[trigger] doc.arena.nodes@.contains_key(id.0) implies {
            let k = seed.key(id).unwrap();
            &&& seed.back(k) == Some(id)
            &&& view.known@.contains_key(k) && view.known@[k] == id
        } by {
            seed.inverse(id, seed.key(id).unwrap());
        }
        assert(aligned(state(view), seed));
        assert forall|id: NodeId| #[trigger] kept(doc, edits@, id) implies
            (exists|k: OperationId| #[trigger] view.known@.contains_key(k)
                && view.known@[k] == id && keys@.contains(k)) by {
            assert(view.known@.contains_key(seed.key(id).unwrap()));
        }
    }
    let mut active = seed;
    let mut target = Destination::begin(&mut view, false);
    let result = refresh(&mut target, &mut active, keys, edits, None);
    target.finish(result.is_ok());
    (view, active, result, Ghost(start))
}

// Connect every placement prefix to the numbering and installation calls.
// The caller still owes the correspondence between the generated edit
// batch and the nodes retained by the structural diff.
fn replay_and_install<F: Fn(Site) -> Option<bool>>(
    target: &mut Destination<'_>, active: &mut NodeMap,
    ops: &[Move], accept: F, edits: Vec<Edit>,
) -> (out: (Vec<Site>, bool, Result<Option<ChangeSet>, EditError>))
    requires
        consistent(state(old(target).current())), btree_map_wf(&old(target).current().known),
        aligned(state(old(target).current()), *old(active)),
        fits(old(target).current().document, budget(edits@, 0)),
        forall|s: Site| #[trigger] accept.requires((s,)),
        forall|xs: Seq<Site>, repaired: bool| #[trigger] generated(ops@, accept, xs, repaired)
            ==> retains(state(old(target).current()), edits@, walk::keys(xs)),
    ensures ({
        let (sites, repaired, result) = out;
        let keys = walk::keys(sites@);
        let a = state(old(target).current());
        let b = state(final(target).current());
        &&& generated(ops@, accept, sites@, repaired) && walk::ordered(sites@)
        &&& consistent(b) && aligned(b, *final(active)) && final(target).current().can_stage()
        &&& final(target).published() == old(target).published()
        &&& old(target).compound() ==> final(target).owner() == old(target).owner()
        &&& result.is_ok() ==> prefix(old(target).current(), keys, keys.len() as int, *final(active))
        &&& result.is_ok() ==> forall|i: int| 0 <= i < sites.len() ==>
            #[trigger] mapped_parent(old(target).current(), keys, sites@, i, *final(active))
        &&& result matches Ok(Some(cs)) ==> effect(a, b, edits@, final(active).keys(), Ok(cs.0@))
        &&& result == Ok(None) ==> edits@.len() == 0 && a == b
        &&& result.is_err() ==> {
            &&& *final(active) == *old(active) && a.1 == b.1
            &&& a.0.blocks@ == b.0.blocks@ && a.0.arena.nodes@ == b.0.arena.nodes@
            &&& a.0.arena.next_id == b.0.arena.next_id
        }
    }),
{
    let (sites, repaired) = replay(ops, accept);
    let mut keys = Vec::new();
    let mut i = 0;
    while i < sites.len()
        invariant
            i <= sites.len(), keys@ == walk::keys(sites@).take(i as int),
        decreases sites.len() - i,
    {
        keys.push(sites[i].0);
        assert(keys@ =~= walk::keys(sites@).take(i+1));
        i += 1;
    }
    assert(keys@ =~= walk::keys(sites@));
    let result = refresh(target, active, keys.as_slice(), edits, Some(sites.as_slice()));
    (sites, repaired, result)
}
}
