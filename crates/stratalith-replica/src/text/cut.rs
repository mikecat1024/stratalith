use super::element::ElementId;
use super::run::{self, Run};
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use crate::{
    attachment::{candidate, forest, locate},
    attachment_values::{preserves, retained},
    registration::covered,
    scalar_order::full,
    run_map::{apart, layout, owner},
};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

// If the scalar exists, make it the first scalar of a run.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires btree_map_wf(old(runs)), layout(old(runs)@), candidate(old(runs)@, cut, entry),
    ensures btree_map_wf(final(runs)), layout(final(runs)@),
        preserves(old(runs)@, final(runs)@),
        covered(final(runs)@, cut) ==> final(runs)@.contains_key(cut),
        forall|roots: Seq<ElementId>| #[trigger] forest(old(runs)@, roots) ==>
            forest(final(runs)@, roots) && full(old(runs)@, roots) == full(final(runs)@, roots),
        forall|id: ElementId| #![trigger covered(old(runs)@, id)] #![trigger covered(final(runs)@, id)]
            covered(old(runs)@, id) == covered(final(runs)@, id),
        forall|k: ElementId| #[trigger] old(runs)@.contains_key(k) ==> final(runs)@.contains_key(k),
))]
pub(super) fn split_at(
    runs: &mut BTreeMap<ElementId, Run>, cut: ElementId, entry: Option<(ElementId, usize)>,
) {
    let found = run::containing(entry, cut);
    #[cfg(verus_keep_ghost)]
    proof! {
        if covered(runs@, cut) { locate(runs@, cut, entry); }
        if let Some(k) = found { assert(owner(runs@, k, cut)); }
    }
    if let Some(key) = found {
        if key.character != cut.character {
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::element_order::order_laws();
                if runs@.contains_key(cut) {
                    assert(apart(key, runs@[key].len, cut, runs@[cut].len));
                    assert(run::valid(cut, runs@[cut]));
                    assert(false);
                }
            }
            run::split(runs, key, cut);
            #[cfg(verus_keep_ghost)]
            proof! {
                let a = old(runs)@;
                let b = runs@;
                crate::run_map::preserve(a, b, key, cut);
                crate::attachment_values::split(a, b, key, cut);
                assert forall|roots: Seq<ElementId>| #[trigger] forest(a, roots) implies
                    forest(b, roots) && full(a, roots) == full(b, roots) by {
                    crate::split_order::split(a, b, roots, key, cut);
                    crate::attachment::split(a, b, roots, key, cut);
                }
            }
            return;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let m = runs@;
        assert forall|k: ElementId, id: ElementId| #[trigger] owner(m, k, id) implies
            exists|q: ElementId| #[trigger] retained(m, k, m, q, id) by {
            assert(retained(m, k, m, k, id));
        }
    }
}
