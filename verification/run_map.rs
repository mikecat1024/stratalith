use crate::element::{self, ElementId};
use crate::run::{self, Run, holds, valid};
use std::cmp::Ordering;
use std::collections::BTreeMap;
use vstd::{prelude::*, std_specs::btree::btree_map_wf, std_specs::cmp::OrdSpec};

verus! {
type Runs = Map<ElementId, Run>;

spec fn apart(a: ElementId, n: usize, b: ElementId, m: usize) -> bool {
    a.insertion != b.insertion || a.character + n <= b.character || b.character + m <= a.character
}

spec fn layout(runs: Runs) -> bool {
    &&& forall|k: ElementId| #[trigger] runs.contains_key(k) ==> valid(k, runs[k])
    &&& forall|a: ElementId, b: ElementId|
        #[trigger] runs.contains_key(a) && #[trigger] runs.contains_key(b) && a != b
            ==> apart(a, runs[a].len, b, runs[b].len)
}

spec fn owner(runs: Runs, key: ElementId, id: ElementId) -> bool {
    runs.contains_key(key) && holds(key, runs[key].len, id)
}

// The boundary with BTreeMap::range(..=id).next_back().
spec fn predecessor(runs: Runs, id: ElementId, found: Option<ElementId>) -> bool {
    &&& found.is_some() ==> runs.contains_key(found.unwrap())
        && found.unwrap().cmp_spec(&id) != Ordering::Greater
    &&& forall|k: ElementId| #[trigger] runs.contains_key(k) && k.cmp_spec(&id) != Ordering::Greater
        ==> found.is_some() && k.cmp_spec(&found.unwrap()) != Ordering::Greater
}

proof fn resolve(runs: Runs, id: ElementId, found: Option<ElementId>, key: ElementId)
    requires layout(runs), owner(runs, key, id), predecessor(runs, id, found),
    ensures found == Some(key),
{
    crate::element_order::same_insertion(key, id);
    assert(found.is_some());
    let k = found.unwrap();
    crate::operation_order::pair(key.insertion, k.insertion);
    crate::operation_order::pair(k.insertion, key.insertion);
    assert(key.insertion == k.insertion);
    crate::element_order::same_insertion(k, id);
    crate::element_order::same_insertion(key, k);
    if k != key {
        assert(apart(key, runs[key].len, k, runs[k].len));
        assert(valid(k, runs[k]));
        assert(false);
    }
}
}

verus! {
proof fn preserve(before: Runs, after: Runs, key: ElementId, cut: ElementId)
    requires layout(before), owner(before, key, cut), key.character < cut.character,
        !before.contains_key(cut), after.contains_key(key), after.contains_key(cut),
        run::divided(before[key], after[key], after[cut], cut),
        after == before.insert(key, after[key]).insert(cut, after[cut]),
    ensures layout(after),
        forall|id: ElementId| holds(key, before[key].len, id) <==>
            (holds(key, after[key].len, id) || holds(cut, after[cut].len, id)),
{
    assert(valid(key, before[key]));
    assert forall|k: ElementId| #[trigger] after.contains_key(k) implies valid(k, after[k]) by {
        if k != key && k != cut {
            assert(before.contains_key(k));
        }
    }
    assert forall|a: ElementId, b: ElementId|
        #[trigger] after.contains_key(a) && #[trigger] after.contains_key(b) && a != b
        implies apart(a, after[a].len, b, after[b].len) by {
        let x = if a == cut { key } else { a };
        let y = if b == cut { key } else { b };
        assert(before.contains_key(x) && before.contains_key(y));
        if x != y {
            assert(apart(x, before[x].len, y, before[y].len));
        }
    }
}

// Test the candidate from the ordered map, including a candidate that
// belongs to an entirely different insertion.
fn containing(
    runs: &BTreeMap<ElementId, Run>, id: ElementId, found: Option<ElementId>,
) -> (out: Option<ElementId>)
    requires layout(runs@), btree_map_wf(runs), predecessor(runs@, id, found),
    ensures out.is_some() ==> owner(runs@, out.unwrap(), id),
        forall|k: ElementId| #[trigger] owner(runs@, k, id) ==> out == Some(k),
{
    proof {
        crate::element_order::order_laws();
        assert forall|k: ElementId| #[trigger] owner(runs@, k, id) implies found == Some(k) by {
            resolve(runs@, id, found, k);
        }
    }
    let key = found?;
    let entry = runs.get(&key);
    proof {
        vstd::std_specs::btree::lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq(runs, &key, entry);
    }
    let len = entry.unwrap().len;
    if run::contains(key, len, id) { Some(key) } else { None }
}

spec fn follows(anchor: ElementId, id: ElementId) -> bool {
    anchor.insertion == id.insertion && anchor.character + 1 == id.character
}

fn split_after(
    runs: &mut BTreeMap<ElementId, Run>, anchor: ElementId, parent: Ghost<ElementId>,
    candidate: Option<ElementId>,
)
    requires layout(old(runs)@), btree_map_wf(old(runs)), owner(old(runs)@, parent@, anchor),
        forall|id: ElementId| #[trigger] follows(anchor, id) ==> predecessor(old(runs)@, id, candidate),
    ensures layout(final(runs)@), btree_map_wf(final(runs)), owner(final(runs)@, parent@, anchor),
        parent@.character + final(runs)@[parent@].len == anchor.character + 1,
        forall|found: Option<ElementId>| #[trigger] predecessor(final(runs)@, anchor, found)
            ==> found == Some(parent@),
{
    proof { crate::element_order::order_laws(); }
    if let Some(cut) = element::successor(anchor) {
        proof { assert(follows(anchor, cut)); }
        let found = containing(runs, cut, candidate);
        proof {
            if holds(parent@, runs@[parent@].len, cut) {
                assert(owner(runs@, parent@, cut));
                assert(found == Some(parent@));
            }
        }
        if let Some(key) = found {
            if key.character != cut.character {
                proof {
                    assert(owner(runs@, key, cut));
                    if key != parent@ {
                        assert(apart(parent@, runs@[parent@].len, key, runs@[key].len));
                        assert(false);
                    }
                    if runs@.contains_key(cut) {
                        assert(apart(key, runs@[key].len, cut, runs@[cut].len));
                        assert(valid(cut, runs@[cut]));
                        assert(false);
                    }
                }
                run::split(runs, key, cut);
                proof { preserve(old(runs)@, runs@, key, cut); }
            }
        }
    }
    proof {
        assert(valid(parent@, old(runs)@[parent@]));
        assert(owner(runs@, parent@, anchor));
        assert forall|found: Option<ElementId>| #[trigger] predecessor(runs@, anchor, found)
            implies found == Some(parent@) by {
            resolve(runs@, anchor, found, parent@);
        }
    }
}
}
