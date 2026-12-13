//! Placement history includes invisible anchors and parents that have not
//! arrived yet. Only the component reachable from the roots is rendered.
use super::{OperationId, ancestry, builtin::{FIRST_TEXT, ROOT_PARAGRAPH}, child_order};
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::*};

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) struct Layout {
    parents: BTreeMap<OperationId, Option<OperationId>>,
    children: BTreeMap<Option<OperationId>, Vec<OperationId>>,
}

#[cfg(verus_keep_ghost)]
verus! {
broadcast use {
    vstd::std_specs::btree::lemma_btree_map_get_mut_ensures_if_obeys_cmp_concrete_eq,
    vstd::std_specs::btree::lemma_btree_map_insert_ensures_if_obeys_cmp_concrete_eq,
};

impl Layout {
    pub(crate) closed spec fn links(&self) -> ancestry::Parents { self.parents@ }

    pub(crate) closed spec fn list(&self, p: Option<OperationId>) -> Seq<OperationId> {
        if self.children@.contains_key(p) { self.children@[p]@ } else { seq![] }
    }

    pub(crate) closed spec fn indexed(&self) -> bool {
        btree_map_wf(&self.parents) && btree_map_wf(&self.children)
    }

    pub(crate) open spec fn valid(&self) -> bool {
        &&& self.indexed()
        &&& ancestry::acyclic(self.links())
        &&& forall|p| #[trigger] self.list(p).no_duplicates()
        &&& forall|p, x| #[trigger] self.list(p).contains(x) ==
            (self.links().contains_key(x) && self.links()[x] == p)
    }

    pub(crate) open spec fn without(&self, p: Option<OperationId>, x: OperationId)
        -> Seq<OperationId>
    {
        let xs = self.list(p);
        if xs.contains(x) { xs.remove(xs.index_of(x)) } else { xs }
    }

    pub(crate) open spec fn transition(
        &self, next: &Layout, node: OperationId, parent: Option<OperationId>,
        after: Option<OperationId>, active: bool, accepted: bool,
    ) -> bool {
        &&& accepted == ((active || !self.links().contains_key(node))
            && ancestry::acyclic(self.links().insert(node, parent)))
        &&& if accepted {
            &&& next.links() == self.links().insert(node, parent)
            &&& child_order::attached(self.without(parent, node), next.list(parent), node, after)
            &&& forall|p| p != parent ==> #[trigger] next.list(p) == self.without(p, node)
        } else { *next == *self }
    }
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl Layout {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.valid(), r.links() == Map::empty(), forall|p| #[trigger] r.list(p) == seq![],
    ))]
    pub(super) fn new() -> Self {
        #[cfg(verus_keep_ghost)]
        proof! {
            let d = |_: OperationId| 0nat;
            assert(ancestry::ranked(Map::empty(), d));
            assert(Seq::<OperationId>::empty().no_duplicates());
        }
        Self { parents: BTreeMap::new(), children: BTreeMap::new() }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r.is_some() == self.links().contains_key(node),
            r.is_some() ==> r.unwrap() == self.links()[node],
    ))]
    pub(super) fn parent(&self, node: OperationId) -> Option<Option<OperationId>> {
        ancestry::lookup(&self.parents, node)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r@ == self.list(parent),
    ))]
    pub(super) fn children(&self, parent: Option<OperationId>) -> &[OperationId] {
        let list = self.children.get(&parent);
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::operation_order::order_laws();
            lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq(&self.children, &parent, list);
        }
        match list {
            Some(ids) => ids.as_slice(),
            None => &[],
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), previous.is_some() == old(self).links().contains_key(node),
            previous.is_some() ==> previous.unwrap() == old(self).links()[node],
        ensures final(self).indexed(), final(self).links() == old(self).links(),
            forall|p| #[trigger] final(self).list(p) == old(self).without(p, node),
            forall|p| #[trigger] final(self).list(p).no_duplicates(),
            forall|p, x| #[trigger] final(self).list(p).contains(x) ==
                (old(self).list(p).contains(x) && x != node),
    ))]
    fn unlink(&mut self, node: OperationId, previous: Option<Option<OperationId>>) {
        if let Some(p) = previous {
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::operation_order::order_laws();
                assert(self.list(p).contains(node));
                assert(self.children@.contains_key(p));
            }
            let list = self.children.get_mut(&p).unwrap();
            child_order::detach(list, node);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|q| #[trigger] self.list(q).no_duplicates() by {
                    if p != q {
                        assert(old(self).list(q).no_duplicates());
                        assert(self.list(q) == old(self).list(q));
                    }
                }
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).indexed(), old(self).list(parent).no_duplicates(),
            !old(self).list(parent).contains(node),
        ensures final(self).indexed(), final(self).links() == old(self).links(),
            child_order::attached(old(self).list(parent), final(self).list(parent), node, after),
            forall|p| p != parent ==> #[trigger] final(self).list(p) == old(self).list(p),
    ))]
    fn link(&mut self, node: OperationId, parent: Option<OperationId>, after: Option<OperationId>) {
        #[cfg(verus_keep_ghost)]
        proof! { crate::operation_order::order_laws(); }
        if let Some(list) = self.children.get_mut(&parent) {
            child_order::attach(list, node, after);
        } else {
            let mut list = Vec::new();
            child_order::attach(&mut list, node, after);
            self.children.insert(parent, list);
        }
    }

    // An inactive placement still provides an anchor for other writers
    // when no preceding placement exists for this key.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(),
        ensures final(self).valid(),
            old(self).transition(final(self), node, parent, after, active, r),
    ))]
    pub(super) fn place(
        &mut self,
        node: OperationId,
        parent: Option<OperationId>,
        after: Option<OperationId>,
        active: bool,
    ) -> bool {
        let previous = self.parent(node);
        if (!active && previous.is_some()) || ancestry::would_cycle(&self.parents, node, parent) {
            return false;
        }
        self.unlink(node, previous);
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost cut = *self; }
        self.link(node, parent, after);
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost joined = *self; }
        #[cfg(verus_keep_ghost)]
        proof! { crate::operation_order::order_laws(); }
        self.parents.insert(node, parent);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|p| p != parent implies #[trigger] self.list(p) == old(self).without(p, node) by {
                assert(self.list(p) == joined.list(p));
                assert(joined.list(p) == cut.list(p));
                assert(cut.list(p) == old(self).without(p, node));
            }
            assert forall|p| #[trigger] self.list(p).no_duplicates() by {
                if p != parent {
                    assert(cut.list(p).no_duplicates());
                    assert(cut.list(p) == self.list(p));
                }
            }
            assert forall|p, x| #[trigger] self.list(p).contains(x) ==
                (self.links().contains_key(x) && self.links()[x] == p) by {
                if p != parent {
                    assert(cut.list(p) == self.list(p));
                } else {
                    assert(self.list(parent).contains(x) == (cut.list(parent).contains(x) || x == node));
                }
                assert(cut.list(p).contains(x) == (old(self).list(p).contains(x) && x != node));
                assert(old(self).list(p).contains(x) ==
                    (old(self).links().contains_key(x) && old(self).links()[x] == p));
            }
        }
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.valid(),
            r.links() == Map::empty().insert(ROOT_PARAGRAPH, None).insert(FIRST_TEXT, Some(ROOT_PARAGRAPH)),
            r.list(None) == seq![ROOT_PARAGRAPH], r.list(Some(ROOT_PARAGRAPH)) == seq![FIRST_TEXT],
    ))]
    pub(super) fn seeded() -> Self {
        let mut layout = Self::new();
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost empty = layout; }
        #[cfg(verus_keep_ghost)]
        proof! { crate::operation_order::order_laws(); }
        layout.parents.insert(ROOT_PARAGRAPH, None);
        layout.parents.insert(FIRST_TEXT, Some(ROOT_PARAGRAPH));
        layout.children.insert(None, vec![ROOT_PARAGRAPH]);
        layout.children.insert(Some(ROOT_PARAGRAPH), vec![FIRST_TEXT]);
        #[cfg(verus_keep_ghost)]
        proof! {
            let d = |x: OperationId| if x == FIRST_TEXT { 1nat } else { 0nat };
            assert(ancestry::ranked(layout.links(), d));
            assert(layout.links() == Map::empty().insert(ROOT_PARAGRAPH, None).insert(FIRST_TEXT, Some(ROOT_PARAGRAPH)));
            assert(layout.list(None) == seq![ROOT_PARAGRAPH]);
            assert(layout.list(Some(ROOT_PARAGRAPH)) == seq![FIRST_TEXT]);
            assert forall|p| p != None && p != Some(ROOT_PARAGRAPH) implies
                #[trigger] layout.list(p) == seq![] by {
                assert(empty.list(p) == seq![]);
            }
            assert forall|p| #[trigger] layout.list(p).no_duplicates() by {
                assert(layout.list(p).len() <= 1);
            }
            assert forall|p, x| #[trigger] layout.list(p).contains(x) ==
                (layout.links().contains_key(x) && layout.links()[x] == p) by {
                let xs = layout.list(p);
                assert(xs.len() <= 1);
                if xs.contains(x) { assert(xs[xs.index_of(x)] == x); assert(x == xs[0]); }
                if xs.len() == 1 { assert(xs.contains(xs[0])); }
            }
        }
        layout
    }
}
