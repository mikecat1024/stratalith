use super::element::ElementId;
use super::run::{self, Run};
use super::sibling::{self, Sibling};
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use crate::{
    attachment::{attached, finish, ids, live, pending, position, prepare},
    attachment_order::{ordered, sorted},
    registration::fresh,
    run_map::layout,
};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::*};

#[cfg(verus_keep_ghost)]
verus! {
broadcast use vstd::std_specs::btree::lemma_btree_map_get_mut_ensures_if_obeys_cmp_concrete_eq;
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires btree_map_wf(runs), runs@.contains_key(key), ensures *r == runs@[key],
))]
fn get(runs: &BTreeMap<ElementId, Run>, key: ElementId) -> &Run {
    let entry = runs.get(&key);
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::element_order::order_laws();
        lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq(runs, &key, entry);
    }
    entry.unwrap()
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires btree_map_wf(runs), sorted(runs@, list@),
    ensures position(runs@, list@, new, r),
))]
fn search(runs: &BTreeMap<ElementId, Run>, list: &[ElementId], new: Sibling) -> usize {
    let read = {
        #[cfg_attr(verus_keep_ghost, verus_spec(n =>
            requires btree_map_wf(runs), runs@.contains_key(key),
            ensures n == runs@[key].timestamp,
        ))]
        |key: ElementId| -> u64 { get(runs, key).timestamp }
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i: int| 0 <= i < list.len() implies {
            let k = #[trigger] list@[i];
            &&& read.requires((k,))
            &&& sibling::stamp(read, k) == runs@[k].timestamp
            &&& forall|t: u64| read.ensures((k,), t) ==> sibling::stamp(read, k) == t
        } by {
            let k = list@[i];
            assert(runs@.contains_key(k));
            assert(read.ensures((k,), runs@[k].timestamp));
        }
        assert(sibling::ordered(read, list@));
    }
    let pos = sibling::position(list, new, read);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i: int| 0 <= i < list.len() implies
            (i < pos) == sibling::earlier((#[trigger] list@[i], runs@[list@[i]].timestamp), new) by {
            assert((i < pos) == sibling::earlier(sibling::ranked(read, list@[i]), new));
        }
    }
    pos
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires btree_map_wf(old(runs)), live(old(runs)@, parent),
        pos <= ids(old(runs)@, old(roots)@, parent).len(),
    ensures btree_map_wf(final(runs)),
        pending(old(runs)@, old(roots)@, final(runs)@, final(roots)@, parent, first, pos),
))]
fn link(
    runs: &mut BTreeMap<ElementId, Run>, roots: &mut Vec<ElementId>,
    parent: Option<ElementId>, first: ElementId, pos: usize,
) {
    #[cfg(verus_keep_ghost)]
    proof! { crate::element_order::order_laws(); }
    match parent {
        Some(key) => {
            let run = runs.get_mut(&key).unwrap();
            sibling::link(&mut run.children, pos, first);
        }
        None => sibling::link(roots, pos, first),
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(runs@.dom() =~= old(runs)@.dom()); }
}

// The parent, if any, is the run ending at the insertion anchor.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires btree_map_wf(old(runs)), layout(old(runs)@), live(old(runs)@, parent),
        ordered(old(runs)@, old(roots)@), fresh(old(runs)@, first.insertion),
        first.character == 0, 0 < text@.len() <= u32::MAX as int + 1,
    ensures btree_map_wf(final(runs)), layout(final(runs)@), ordered(final(runs)@, final(roots)@),
        crate::attachment_parent::placed(old(runs)@, old(roots)@)
            ==> crate::attachment_parent::placed(final(runs)@, final(roots)@),
        crate::attachment_rank::acyclic(old(runs)@) ==> crate::attachment_rank::acyclic(final(runs)@),
        exists|pos: usize| #[trigger] attached(old(runs)@, old(roots)@, final(runs)@, final(roots)@,
            parent, first, time, text@, pos),
))]
fn attach(
    runs: &mut BTreeMap<ElementId, Run>, roots: &mut Vec<ElementId>, parent: Option<ElementId>,
    first: ElementId, time: u64, text: &str,
) {
    let siblings = match parent {
        Some(key) => get(runs, key).children.as_slice(),
        None => roots.as_slice(),
    };
    let pos = search(runs, siblings, (first, time));
    link(runs, roots, parent, first, pos);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost linked = runs@; }
    #[cfg(verus_keep_ghost)]
    proof! { prepare(old(runs)@, old(roots)@, linked, roots@, parent, first, pos); }
    run::register(runs, first, time, text);
    #[cfg(verus_keep_ghost)]
    proof! {
        let a = old(runs)@;
        let r = old(roots)@;
        finish(a, r, linked, runs@, roots@, parent, first, time, text@, pos);
        crate::attachment_order::preserve(a, r, runs@, roots@, parent, first, time, text@, pos);
        if crate::attachment_parent::placed(a, r) {
            crate::attachment_parent::preserve(a, r, runs@, roots@, parent, first, time, text@, pos);
        }
        if crate::attachment_rank::acyclic(a) {
            crate::attachment_rank::preserve(a, r, runs@, roots@, parent, first, time, text@, pos);
        }
    }
}

#[cfg(verus_keep_ghost)]
use crate::{
    attachment::{candidate, effect, forest, locate, site},
    attachment_parent::edge,
    registration::{complete, covered},
    run_map::{apart, owner},
};

// The left half keeps the original key. It is still the parent after
// splitting, so a second predecessor search would find the same key.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires btree_map_wf(old(runs)), forest(old(runs)@, old(roots)@),
        fresh(old(runs)@, first.insertion), first.character == 0,
        0 < text@.len() <= u32::MAX as int + 1,
        after.is_some() ==> covered(old(runs)@, after.unwrap())
            && candidate(old(runs)@, after.unwrap(), entry),
    ensures btree_map_wf(final(runs)), forest(final(runs)@, final(roots)@),
        complete(final(runs)@, first.insertion, text@),
        crate::attachment_values::preserves(old(runs)@, final(runs)@),
        forall|k: ElementId| #[trigger] final(runs)@.contains_key(k) && k.insertion == first.insertion
            ==> final(runs)@[k].timestamp == time && final(runs)@[k].deletions@.is_empty(),
        exists|p: Option<ElementId>| site(final(runs)@, after, p)
            && #[trigger] edge(final(runs)@, final(roots)@, p, first),
        forall|id: ElementId| #[trigger] covered(final(runs)@, id) == (covered(old(runs)@, id)
            || (id.insertion == first.insertion && id.character < text@.len())),
        forall|op: super::element::OperationId| #[trigger] fresh(final(runs)@, op)
            == (fresh(old(runs)@, op) && op != first.insertion),
))]
pub(super) fn insert(
    runs: &mut BTreeMap<ElementId, Run>, roots: &mut Vec<ElementId>,
    after: Option<ElementId>, entry: Option<(ElementId, usize)>,
    first: ElementId, time: u64, text: &str,
) {
    let parent = if let Some(anchor) = after {
        #[cfg(verus_keep_ghost)]
        proof! { locate(runs@, anchor, entry); }
        let (key, len) = entry.unwrap();
        assert!(run::contains(key, len, anchor));
        if let Some(cut) = super::element::successor(anchor) {
            if run::contains(key, len, cut) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    crate::element_order::order_laws();
                    assert(owner(runs@, key, cut));
                    if runs@.contains_key(cut) {
                        assert(apart(key, len, cut, runs@[cut].len));
                        assert(crate::run::valid(cut, runs@[cut]));
                        assert(false);
                    }
                }
                run::split(runs, key, cut);
                #[cfg(verus_keep_ghost)]
                proof! {
                    crate::run_map::preserve(old(runs)@, runs@, key, cut);
                    crate::attachment::split(old(runs)@, runs@, roots@, key, cut);
                }
            }
        }
        Some(key)
    } else {
        None
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost prepared = runs@; }
    #[cfg(verus_keep_ghost)]
    proof! { assert(site(prepared, after, parent)); }
    attach(runs, roots, parent, first, time, text);
    #[cfg(verus_keep_ghost)]
    proof! {
        effect(prepared, old(roots)@, runs@, roots@, after, parent, first, time, text@);
        crate::attachment_values::compose(old(runs)@, prepared, runs@);
    }
}
