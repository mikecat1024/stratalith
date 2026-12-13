use crate::element::{ElementId, OperationId};
use crate::run::{Run, valid};
use crate::run_map::{Runs, layout, apart, owner};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn fresh(m: Runs, op: OperationId) -> bool {
    forall|k: ElementId| #[trigger] m.contains_key(k) ==> k.insertion != op
}

// A nonfinal chunk points to the first scalar of the following chunk.
// The target may still be pending during the loop.
pub(crate) open spec fn piece(k: ElementId, r: Run, s: Seq<char>, time: u64) -> bool {
    let begin = k.character as int;
    let end = begin + r.len;
    &&& valid(k, r)
    &&& r.len <= 1024
    &&& end <= s.len()
    &&& r.text@ == s.subrange(begin, end)
    &&& r.timestamp == time
    &&& r.deletions@ == Set::<OperationId>::empty()
    &&& if end == s.len() { r.children@.len() == 0 } else {
        &&& r.len == 1024
        &&& r.children@.len() == 1
        &&& r.children@[0].insertion == k.insertion
        &&& r.children@[0].character == end
    }
}

pub(crate) open spec fn covered(m: Runs, id: ElementId) -> bool {
    exists|k: ElementId| #[trigger] owner(m, k, id)
}

pub(crate) open spec fn prefix(
    old: Runs, m: Runs, op: OperationId, s: Seq<char>, time: u64, n: int,
) -> bool {
    &&& layout(m)
    &&& 0 <= n <= s.len()
    &&& forall|k: ElementId| #[trigger] old.contains_key(k) ==> m.contains_key(k) && m[k] == old[k]
    &&& forall|k: ElementId| #[trigger] m.contains_key(k) ==> {
        if k.insertion == op {
            piece(k, m[k], s, time) && k.character + m[k].len <= n
        } else {
            old.contains_key(k)
        }
    }
    &&& forall|id: ElementId| id.insertion == op && id.character < n ==> #[trigger] covered(m, id)
}

pub(crate) proof fn extend(
    old: Runs, m: Runs, op: OperationId, s: Seq<char>, time: u64,
    k: ElementId, r: Run,
)
    requires fresh(old, op), prefix(old, m, op, s, time, k.character as int),
        k.insertion == op, piece(k, r, s, time),
    ensures !m.contains_key(k), prefix(old, m.insert(k, r), op, s, time, k.character + r.len),
{
    let next = m.insert(k, r);
    if m.contains_key(k) { assert(valid(k, m[k])); assert(false); }
    assert forall|a: ElementId, b: ElementId|
        #[trigger] next.contains_key(a) && #[trigger] next.contains_key(b) && a != b
        implies apart(a, next[a].len, b, next[b].len) by {
        if a != k { assert(m.contains_key(a)); }
        if b != k { assert(m.contains_key(b)); }
    }
    assert(layout(next));
    assert forall|id: ElementId| id.insertion == op && id.character < k.character + r.len
        implies #[trigger] covered(next, id) by {
        if id.character < k.character {
            assert(covered(m, id));
            let a = choose|a: ElementId| #[trigger] owner(m, a, id);
            assert(owner(next, a, id));
        } else {
            assert(owner(next, k, id));
        }
    }
}
}

verus! {
// Coverage concerns all scalars, including those in the middle of a run.
// The first scalar and every successor link must be actual map keys.
pub(crate) open spec fn complete(m: Runs, op: OperationId, s: Seq<char>) -> bool {
    &&& forall|id: ElementId| id.insertion == op ==>
        (#[trigger] covered(m, id) == (id.character < s.len()))
    &&& forall|id: ElementId, k: ElementId| id.insertion == op && #[trigger] owner(m, k, id) ==> {
        &&& id.character < s.len()
        &&& id.character - k.character < m[k].text@.len()
        &&& m[k].text@[id.character - k.character] == s[id.character as int]
        &&& forall|other: ElementId| #[trigger] owner(m, other, id) ==> other == k
    }
    &&& s.len() > 0 ==> m.contains_key(ElementId { insertion: op, character: 0 })
    &&& forall|k: ElementId, i: int| m.contains_key(k) && k.insertion == op
        && 0 <= i < m[k].children@.len() ==> m.contains_key(#[trigger] m[k].children@[i])
}

pub(crate) proof fn finish(old: Runs, m: Runs, op: OperationId, s: Seq<char>, time: u64)
    requires fresh(old, op), prefix(old, m, op, s, time, s.len() as int),
    ensures complete(m, op, s),
{
    assert forall|id: ElementId| id.insertion == op implies
        (#[trigger] covered(m, id) == (id.character < s.len())) by {
        if covered(m, id) {
            let k = choose|k: ElementId| #[trigger] owner(m, k, id);
            assert(piece(k, m[k], s, time));
        }
    }
    assert forall|id: ElementId, k: ElementId| id.insertion == op && #[trigger] owner(m, k, id) implies {
        &&& id.character < s.len()
        &&& id.character - k.character < m[k].text@.len()
        &&& m[k].text@[id.character - k.character] == s[id.character as int]
        &&& forall|other: ElementId| #[trigger] owner(m, other, id) ==> other == k
    } by {
        assert(piece(k, m[k], s, time));
        crate::run_map::unique_owner(m, k, id);
    }
    if s.len() > 0 {
        let first = ElementId { insertion: op, character: 0 };
        assert(covered(m, first));
        let key = choose|key: ElementId| #[trigger] owner(m, key, first);
        assert(key == first);
    }
    assert forall|k: ElementId, i: int| m.contains_key(k) && k.insertion == op
        && 0 <= i < m[k].children@.len() implies m.contains_key(#[trigger] m[k].children@[i]) by {
        assert(piece(k, m[k], s, time));
        assert(i == 0);
        let child = m[k].children@[i];
        assert(covered(m, child));
        let key = choose|key: ElementId| #[trigger] owner(m, key, child);
        assert(key != k);
        assert(apart(k, m[k].len, key, m[key].len));
        assert(key == child);
    }
}
}
