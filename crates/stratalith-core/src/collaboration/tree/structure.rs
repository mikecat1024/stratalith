//! The ordered patch stream records kinds and deletions alongside the
//! layout. Deleted entries can still be parents or insertion anchors.
use super::{
    DocumentEdit, DocumentOperation, NodeEdit, layout::Layout, materialize::Kinds,
    recorded_kind, tombstones::Tombstones,
};
#[cfg(verus_keep_ghost)]
use crate::{catalog::{self, State}, replay_layout};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) struct Structure {
    pub(crate) kinds: Kinds,
    pub(crate) removed: Tombstones,
    pub(crate) layout: Layout,
}

#[cfg(verus_keep_ghost)]
verus! {
impl Structure {
    pub(crate) open spec fn valid(&self) -> bool {
        btree_map_wf(&self.kinds) && self.removed.valid() && self.layout.valid()
    }

    pub(crate) open spec fn represents(&self, s: State) -> bool {
        self.kinds@ == s.0 && self.removed.keys() == s.1
            && replay_layout::describes(s.2, self.layout)
    }
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl Structure {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.valid(), catalog::initial(r.kinds@), r.represents(catalog::seed(r.kinds@)),
    ))]
    pub(super) fn seeded() -> Self {
        let layout = Layout::seeded();
        #[cfg(verus_keep_ghost)]
        proof! { replay_layout::start(layout); }
        Self {
            kinds: recorded_kind::seeded(),
            removed: Tombstones::seeded(),
            layout,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(),
        ensures final(self).valid(),
            forall|s: State| #[trigger] old(self).represents(s)
                ==> final(self).represents(catalog::step(s, *edit, active)),
    ))]
    fn visit(&mut self, edit: &NodeEdit, active: bool) {
        match edit {
            NodeEdit::Kind { node, kind } => {
                if active {
                    recorded_kind::store(&mut self.kinds, *node, kind);
                    self.removed.clear(*node);
                } else if recorded_kind::lookup(&self.kinds, *node).is_none() {
                    recorded_kind::store(&mut self.kinds, *node, kind);
                    self.removed.mark(*node);
                }
            }
            NodeEdit::Place { node, parent, after } => {
                let _accepted = self.layout.place(*node, *parent, *after, active);
                #[cfg(verus_keep_ghost)]
                proof! {
                    let mv = (*node, *parent, *after, active);
                    assert forall|s: State| #[trigger] old(self).represents(s) implies
                        self.represents(catalog::step(s, *edit, active)) by {
                        replay_layout::extend(s.2, old(self).layout, self.layout, mv, _accepted);
                    }
                }
            }
            NodeEdit::Remove(node) => {
                if active {
                    self.removed.mark(*node);
                }
            }
            NodeEdit::Text { .. } | NodeEdit::Relocate { .. } => {}
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(),
        ensures final(self).valid(),
            forall|s: State| #[trigger] old(self).represents(s)
                ==> final(self).represents(catalog::applied(s, *op, active)),
    ))]
    pub(super) fn apply(&mut self, op: &DocumentOperation, active: bool) {
        let DocumentEdit::Patch(edits) = &op.edit else {
            return;
        };
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.valid(), i <= edits.len(),
                forall|s: State| #[trigger] old(self).represents(s) ==>
                    self.represents(catalog::patch(s, edits@, active, i as int)),
            decreases edits.len() - i,
        ))]
        while i < edits.len() {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost before = *self; }
            self.visit(&edits[i], active);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|s: State| #[trigger] old(self).represents(s) implies
                    self.represents(catalog::patch(s, edits@, active, i+1)) by {
                    let prev = catalog::patch(s, edits@, active, i as int);
                    assert(before.represents(prev));
                    assert(self.represents(catalog::step(prev, edits@[i as int], active)));
                }
            }
            i += 1;
        }
    }
}
