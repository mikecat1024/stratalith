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
        && btree_set_wf(&run.deletions)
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
    requires btree_map_wf(runs), runs@.contains_key(key), ensures *r == runs@[key],
))]
pub(super) fn get(runs: &BTreeMap<ElementId, Run>, key: ElementId) -> &Run {
    let entry = runs.get(&key);
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::element_order::order_laws();
        lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq(runs, &key, entry);
    }
    entry.unwrap()
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == holds(key, len, id),
))]
pub(super) fn contains(key: ElementId, len: usize, id: ElementId) -> bool {
    key.insertion == id.insertion && key.character <= id.character
        && ((id.character - key.character) as usize) < len
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match entry {
        Some((key, len)) => if holds(key, len, id) { Some(key) } else { None },
        None => None,
    },
))]
pub(super) fn containing(entry: Option<(ElementId, usize)>, id: ElementId) -> Option<ElementId> {
    let (key, len) = entry?;
    if contains(key, len, id) { Some(key) } else { None }
}

// A valid predecessor can still refer to a different insertion or a gap.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires btree_map_wf(runs), crate::run_map::layout(runs@), crate::mark_bounds::search(read),
    ensures r == crate::registration::covered(runs@, id),
))]
pub(super) fn covers<F: Fn(&BTreeMap<ElementId, Run>, ElementId) -> Option<(ElementId, usize)>>(
    runs: &BTreeMap<ElementId, Run>, id: ElementId, read: F,
) -> bool {
    let entry = read(runs, id);
    let found = containing(entry, id);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(read.requires((runs, id)));
        assert(read.ensures((runs, id), entry));
        assert(crate::attachment::candidate(runs@, id, entry));
        if crate::registration::covered(runs@, id) { crate::attachment::locate(runs@, id, entry); }
        if let Some(k) = found { assert(crate::run_map::owner(runs@, k, id)); }
    }
    found.is_some()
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

#[cfg(verus_keep_ghost)]
use crate::registration::{complete, extend, finish, fresh, piece, prefix};
#[cfg(verus_keep_ghost)]
use crate::tail_record::{self, recorded, room};

// A tail insertion can index each chunk as it is registered. Other
// insertions rebuild the index after attaching and applying deletions.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires base.character == 0, btree_map_wf(old(runs)), crate::run_map::layout(old(runs)@),
        fresh(old(runs)@, base.insertion), text@.len() <= u32::MAX as int + 1,
        room(old(order)@, tail_visibility, text@.len() as int),
    ensures btree_map_wf(final(runs)),
        recorded(old(order)@, final(order)@, base.insertion, tail_visibility, text@.len() as int, text@.len() as int),
        prefix(old(runs)@, final(runs)@, base.insertion, text@, timestamp, text@.len() as int),
        complete(final(runs)@, base.insertion, text@),
))]
pub(super) fn register(
    runs: &mut BTreeMap<ElementId, Run>, base: ElementId, timestamp: u64, text: &str,
    order: &mut Vec<(ElementId, usize)>, tail_visibility: Option<bool>,
) {
    let mut rest = text;
    let mut start = 0usize;
    #[cfg(verus_keep_ghost)]
    let _bytes = text.as_bytes().len();
    #[cfg(verus_keep_ghost)]
    proof! {
        tail_record::start(order@, base.insertion, tail_visibility, text@.len() as int);
        crate::typing::scalar_bound(text@);
        crate::element_order::order_laws();
        assert(prefix(old(runs)@, runs@, base.insertion, text@, timestamp, 0));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            base.character == 0, btree_map_wf(runs), fresh(old(runs)@, base.insertion),
            obeys_cmp::<ElementId>(), obeys_cmp_concrete_eq::<ElementId>(),
            text@.len() <= usize::MAX, text@.len() <= u32::MAX as int + 1,
            start <= text@.len(), rest@ == text@.skip(start as int),
            room(old(order)@, tail_visibility, text@.len() as int),
            recorded(old(order)@, order@, base.insertion, tail_visibility, start as int, text@.len() as int),
            prefix(old(runs)@, runs@, base.insertion, text@, timestamp, start as int),
        decreases text@.len() - start,
    ))]
    while !rest.is_empty() {
        let part = element::chunk(rest, base, start);
        let key = part.first;
        let mut body = String::new();
        body.push_str(part.text);
        let value = Run {
            first: key,
            len: part.len,
            text: body,
            timestamp,
            children: part.children,
            deletions: BTreeSet::new(),
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prior = *runs; }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(value.text@ =~= text@.subrange(start as int, start + part.len));
            assert(part.rest@ =~= text@.skip(start + part.len));
            assert(piece(key, value, text@, timestamp));
            extend(old(runs)@, runs@, base.insertion, text@, timestamp, key, value);
        }
        let _previous = runs.insert(key, value);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_btree_map_insert_ensures_if_obeys_cmp_concrete_eq(&prior, runs, key, value, _previous);
            assert(_previous.is_none());
        }
        if let Some(visible) = tail_visibility {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost previous = order@; }
            super::visible::append(order, key, part.len, visible);
            #[cfg(verus_keep_ghost)]
            proof! {
                tail_record::append(old(order)@, previous, order@, key, visible,
                    start as int, part.len, text@.len() as int);
            }
        }
        start += part.len;
        rest = part.rest;
    }
    #[cfg(verus_keep_ghost)]
    proof! { finish(old(runs)@, runs@, base.insertion, text@, timestamp); }
}
