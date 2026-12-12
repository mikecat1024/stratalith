use super::element::{self, ElementId, OperationId};
use std::collections::{BTreeMap, BTreeSet};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, laws_cmp::*, std_specs::btree::*, pervasive::obeys_clone_eq};

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) struct Run {
    pub(super) first: ElementId,
    pub(super) text: String,
    pub(super) len: usize,
    pub(super) deletions: BTreeSet<OperationId>,
    pub(super) timestamp: u64,
    pub(super) children: Vec<ElementId>,
}

#[cfg(verus_keep_ghost)]
verus! {
broadcast use vstd::std_specs::btree::lemma_btree_map_get_mut_ensures_if_obeys_cmp_concrete_eq;

pub(super) open spec fn holds(key: ElementId, len: usize, id: ElementId) -> bool {
    key.insertion == id.insertion && key.character <= id.character < key.character + len
}

pub(super) open spec fn valid(key: ElementId, run: Run) -> bool {
    run.first == key && 0 < run.len == run.text@.len()
        && key.character + run.len <= u32::MAX as int + 1
}

pub(super) open spec fn divided(orig: Run, left: Run, right: Run, cut: ElementId) -> bool {
    &&& valid(orig.first, left) && valid(cut, right)
    &&& left.len == cut.character - orig.first.character
    &&& left.len + right.len == orig.len
    &&& left.text@ + right.text@ == orig.text@
    &&& left.children@ == seq![cut] && right.children@ == orig.children@
    &&& left.timestamp == orig.timestamp && right.timestamp == orig.timestamp
    &&& left.deletions@ == orig.deletions@ && right.deletions@ == orig.deletions@
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == holds(key, len, id),
))]
pub(super) fn contains(key: ElementId, len: usize, id: ElementId) -> bool {
    key.insertion == id.insertion && key.character <= id.character
        && ((id.character - key.character) as usize) < len
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires valid(old(left).first, *old(left)), holds(old(left).first, old(left).len, cut),
        old(left).first.character < cut.character,
    ensures divided(*old(left), *final(left), r, cut),
))]
fn divide(left: &mut Run, cut: ElementId) -> Run {
    let (offset, text, len) = element::split_text(&mut left.text, left.len, left.first, cut);
    let right = Run {
        first: cut,
        text,
        len,
        children: element::split_children(&mut left.children, cut),
        timestamp: left.timestamp,
        deletions: left.deletions.clone(),
    };
    left.len = offset;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(left.text@ + right.text@ =~= old(left).text@);
        assert(obeys_clone_eq::<OperationId>());
    }
    right
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        obeys_cmp::<ElementId>(), obeys_cmp_concrete_eq::<ElementId>(),
        btree_map_inv(old(runs)), old(runs)@.contains_key(key), !old(runs)@.contains_key(cut),
        valid(key, old(runs)@[key]), holds(key, old(runs)@[key].len, cut), key.character < cut.character,
    ensures btree_map_inv(final(runs)),
        final(runs)@.contains_key(key), final(runs)@.contains_key(cut),
        divided(old(runs)@[key], final(runs)@[key], final(runs)@[cut], cut),
        final(runs)@ == old(runs)@.insert(key, final(runs)@[key]).insert(cut, final(runs)@[cut]),
))]
pub(super) fn split(runs: &mut BTreeMap<ElementId, Run>, key: ElementId, cut: ElementId) {
    let left = runs.get_mut(&key).unwrap();
    let right = divide(left, cut);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost updated = *runs; }
    let _previous = runs.insert(cut, right);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_btree_map_insert_ensures_if_obeys_cmp_concrete_eq(&updated, runs, cut, right, _previous);
    }
}
