use super::{Document, NodeId, placement::DocumentError};
use crate::NodeKind;
#[cfg(verus_keep_ghost)]
use crate::{forest::{forest, roots_match, preserve_child, preserve_root}, placement_invariant as rules};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn sound(doc: Document) -> bool {
    &&& doc.arena.indexed()
    &&& roots_match(doc.arena.nodes@, doc.blocks@)
    &&& exists|d: Map<u64, nat>| #[trigger] forest(doc.arena.nodes@, d)
    &&& rules::valid(doc.arena.nodes@)
}
}

impl Document {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).arena.indexed(),
            roots_match(old(self).arena.nodes@, old(self).blocks@),
            exists|d: Map<u64, nat>| #[trigger] forest(old(self).arena.nodes@, d),
        ensures
            final(self).arena.indexed(), roots_match(final(self).arena.nodes@, final(self).blocks@),
            exists|d: Map<u64, nat>| #[trigger] forest(final(self).arena.nodes@, d),
            rules::valid(old(self).arena.nodes@) ==> rules::valid(final(self).arena.nodes@),
            forall|d: Map<u64, nat>| #[trigger] forest(old(self).arena.nodes@, d) ==>
                r == match super::placement::placement(*old(self), d, parent, index, kind) {
                    Err(err) => Err(err),
                    Ok(()) => if old(self).arena.next_id == u64::MAX {
                        Err(DocumentError::NodeIdExhausted)
                    } else { Ok(NodeId(old(self).arena.next_id)) },
                },
            r.is_err() ==> *final(self) == *old(self),
            r.is_ok() ==> {
                let m = old(self).arena.nodes@;
                let n = final(self).arena.nodes@;
                let id = r.unwrap();
                &&& final(self).arena.next_id == old(self).arena.next_id + 1
                &&& crate::order::order(*final(self)) == crate::order::insert(
                    crate::order::order(*old(self)), parent, index as int, id)
                &&& id.0 == old(self).arena.next_id && !m.contains_key(id.0)
                &&& n.dom() == m.dom().insert(id.0)
                &&& n[id.0].parent == parent && n[id.0].kind == kind
                &&& n[id.0].children@.len() == 0
                &&& rules::retained(m, n)
                &&& crate::kind::block_kind(kind) ==> crate::wrapping::unchanged(m, n)
                &&& super::relocate::siblings(n, final(self).blocks@, parent)
                    == super::relocate::siblings(m, old(self).blocks@, parent).insert(index as int, id)
            },
    ))]
    pub(crate) fn insert_fresh(
        &mut self,
        parent: Option<NodeId>,
        index: usize,
        kind: NodeKind,
    ) -> Result<NodeId, DocumentError> {
        self.validate_node_placement(parent, index, &kind)?;
        let id = match parent {
            None => self.arena.allocate_root(&mut self.blocks, index, kind),
            Some(p) => self.arena.allocate_child(p, index, kind),
        };
        let Some(id) = id else { return Err(DocumentError::NodeIdExhausted) };
        #[cfg(verus_keep_ghost)]
        proof! {
            let m = old(self).arena.nodes@;
            let n = self.arena.nodes@;
            let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
            match parent {
                None => preserve_root(m, n, d, old(self).blocks@, index as int, id),
                Some(p) => preserve_child(m, n, d, old(self).blocks@, p, index as int, id),
            }
            assert(n.dom() =~= m.dom().insert(id.0));
            let expected = crate::order::insert(crate::order::order(*old(self)), parent, index as int, id);
            assert forall|p: Option<NodeId>| #[trigger] crate::order::order(*self)[p] == expected[p] by {
                if let Some(x) = p {
                    if x == id { assert(n[x.0].children@ =~= Seq::<NodeId>::empty()); }
                }
            }
            assert(crate::order::order(*self) =~= expected);
            assert(rules::retained(m, n));
            if crate::kind::block_kind(kind) {
                assert(rules::allowed(m, d, parent, kind));
                assert forall|k: u64| #[trigger] m.contains_key(k) && crate::wrapping::content(m[k].kind) implies
                    n.contains_key(k) && n[k].kind == m[k].kind && n[k].children@ == m[k].children@ by {
                    assert(parent != Some(NodeId(k)));
                }
            }
            if rules::valid(m) {
                rules::after_insertion(*old(self), n, d, id, index);
            }
        }
        Ok(id)
    }
}

use super::relocate::MoveError;
use crate::{kind, ListTarget};

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn inline_block(k: NodeKind) -> bool {
    k is Paragraph || k is Heading
}

// The ancestors of a block are block containers, never paragraphs or headings.
proof fn outside_inline(doc: Document, d: Map<u64, nat>, block: NodeId, container: NodeId, fuel: nat)
    requires
        sound(doc), forest(doc.arena.nodes@, d),
        doc.arena.nodes@.contains_key(block.0), inline_block(doc.arena.nodes@[block.0].kind),
        doc.arena.nodes@.contains_key(container.0), crate::kind::block_kind(doc.arena.nodes@[container.0].kind),
        block != container,
    ensures !crate::forest::under(doc.arena.nodes@, block, container, fuel),
    decreases fuel,
{
    let m = doc.arena.nodes@;
    if fuel > 0 && m[container.0].parent.is_some() {
        let p = m[container.0].parent.unwrap();
        assert(rules::allowed(m, d, Some(p), m[container.0].kind));
        assert(crate::kind::block_kind(m[p.0].kind));
        assert(!inline_block(m[p.0].kind));
        outside_inline(doc, d, block, p, (fuel - 1) as nat);
    }
}
}

impl Document {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires sound(*old(self)), old(self).arena.next_id < u64::MAX,
            old(self).arena.nodes@.contains_key(block.0),
            inline_block(old(self).arena.nodes@[block.0].kind),
            matches!(kind, NodeKind::BlockQuote(_) | NodeKind::List(_)),
        ensures
            sound(*final(self)), r.is_ok(),
            crate::order::order(*final(self)) == crate::order::outer(*old(self), block, r.unwrap()),
            crate::wrapping::unchanged(old(self).arena.nodes@, final(self).arena.nodes@),
            final(self).arena.next_id == old(self).arena.next_id + 1,
            final(self).arena.nodes@.dom() == old(self).arena.nodes@.dom().insert(old(self).arena.next_id),
            r.unwrap().0 == old(self).arena.next_id,
            rules::retained(old(self).arena.nodes@, final(self).arena.nodes@),
            final(self).arena.nodes@.contains_key(r.unwrap().0),
            final(self).arena.nodes@[r.unwrap().0].kind == kind,
            final(self).arena.nodes@[r.unwrap().0].parent == old(self).arena.nodes@[block.0].parent,
            final(self).arena.nodes@[r.unwrap().0].children@.len() == 0,
    ))]
    fn insert_wrapper(&mut self, block: NodeId, kind: NodeKind) -> Result<NodeId, MoveError> {
        let parent = self.arena.get(block).expect("checked inline block").parent;
        #[cfg(verus_keep_ghost)]
        proof! {
            let m = self.arena.nodes@;
            let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
            crate::forest::sibling_membership(m, self.blocks@, d, parent, block);
        }
        let index = self.arena.index_of(self.blocks.as_slice(), block);
        #[cfg(verus_keep_ghost)]
        proof! {
            let m = self.arena.nodes@;
            let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
            assert(rules::allowed(m, d, parent, m[block.0].kind));
            assert(super::placement::placement(*self, d, parent, index, kind).is_ok());
        }
        match self.insert_fresh(parent, index, kind) {
            Ok(id) => Ok(id),
            Err(_) => Err(MoveError::Incompatible),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires sound(*old(self)), old(self).arena.next_id < u64::MAX,
        ensures
            sound(*final(self)),
            crate::wrapping::unchanged(old(self).arena.nodes@, final(self).arena.nodes@),
            r != Err(MoveError::NodeIdExhausted),
            r.is_err() ==> *final(self) == *old(self),
            r.is_ok() ==> {
                let n = final(self).arena.nodes@;
                &&& final(self).arena.next_id == old(self).arena.next_id + 1
                &&& n.dom() == old(self).arena.nodes@.dom().insert(old(self).arena.next_id)
                &&& crate::order::order(*final(self)) == crate::order::item(
                    crate::order::order(*old(self)), list, r.unwrap())
                &&& r.unwrap().0 == old(self).arena.next_id
                &&& rules::retained(old(self).arena.nodes@, n)
                &&& n.contains_key(r.unwrap().0)
                &&& n[r.unwrap().0].kind is ListItem
                &&& n[r.unwrap().0].parent == Some(list)
                &&& n[r.unwrap().0].children@.len() == 0
                &&& n[list.0].children@.last() == r.unwrap()
            },
            r.is_ok() == (old(self).arena.nodes@.contains_key(list.0)
                && old(self).arena.nodes@[list.0].kind is List),
    ))]
    fn append_item(&mut self, list: NodeId) -> Result<NodeId, MoveError> {
        let Some(node) = self.arena.get(list) else { return Err(MoveError::Missing(list)) };
        let index = node.children.len();
        match self.insert_fresh(Some(list), index, NodeKind::ListItem(kind::ListItem)) {
            Ok(id) => Ok(id),
            Err(_) => Err(MoveError::Incompatible),
        }
    }
}

impl Document {
    // None wraps in a quote. A list target creates one item for the block.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires sound(*old(self)),
        ensures
            sound(*final(self)),
            crate::wrapping::unchanged(old(self).arena.nodes@, final(self).arena.nodes@),
            r.is_err() ==> *final(self) == *old(self),
            (r == Err(MoveError::NodeIdExhausted)) == (
                old(self).arena.nodes@.contains_key(block.0)
                && inline_block(old(self).arena.nodes@[block.0].kind)
                && old(self).arena.next_id
                    + (if matches!(target, Some(ListTarget::New(_))) { 2int } else { 1int }) > u64::MAX),
            r.is_ok() == (old(self).arena.nodes@.contains_key(block.0)
                && inline_block(old(self).arena.nodes@[block.0].kind)
                && old(self).arena.next_id
                    + (if matches!(target, Some(ListTarget::New(_))) { 2int } else { 1int }) <= u64::MAX
                && match target {
                    Some(ListTarget::Existing(list)) => old(self).arena.nodes@.contains_key(list.0)
                        && old(self).arena.nodes@[list.0].kind is List,
                    _ => true,
                }),
            r.is_ok() ==> {
                let m = old(self).arena.nodes@;
                let n = final(self).arena.nodes@;
                let p = n[block.0].parent.unwrap();
                &&& crate::mixed::allocated(*old(self), *final(self))
                &&& p.0 + 1 == final(self).arena.next_id
                &&& crate::order::order(*final(self)) == crate::order::moved_block(
                    crate::order::prepared(*old(self), block, target), m[block.0].parent, block, p)
                &&& final(self).arena.next_id == old(self).arena.next_id
                    + (if matches!(target, Some(ListTarget::New(_))) { 2int } else { 1int })
                &&& forall|k: u64| #[trigger] m.contains_key(k) ==> n.contains_key(k)
                    && n[k].kind == m[k].kind && (k != block.0 ==> n[k].parent == m[k].parent)
                &&& n.contains_key(block.0) && n[block.0].parent.is_some()
                &&& n.contains_key(p.0) && n[p.0].children@ == seq![block]
                &&& n[block.0].kind == m[block.0].kind
                &&& match target {
                    None => n[p.0].kind is BlockQuote && n[p.0].parent == m[block.0].parent,
                    Some(ListTarget::Existing(list)) => n[p.0].kind is ListItem && n[p.0].parent == Some(list),
                    Some(ListTarget::New(k)) => {
                        let list = n[p.0].parent.unwrap();
                        &&& n[p.0].kind is ListItem && n[p.0].parent.is_some()
                        &&& list.0 == old(self).arena.next_id
                        &&& n.contains_key(list.0)
                        &&& n[list.0].kind == NodeKind::List(kind::List { kind: k, tight: true })
                        &&& n[list.0].parent == m[block.0].parent
                    },
                }
            },
    ))]
    pub(super) fn wrap_block(&mut self, block: NodeId, target: Option<ListTarget>) -> Result<(), MoveError> {
        let Some(node) = self.arena.get(block) else { return Err(MoveError::Missing(block)) };
        if !matches!(&node.kind, NodeKind::Paragraph(_) | NodeKind::Heading(_)) {
            return Err(MoveError::Incompatible);
        }
        // A new list needs both the list and its first item before the block can move.
        let needed = if matches!(target, Some(ListTarget::New(_))) { 2 } else { 1 };
        if u64::MAX - self.arena.next_id < needed {
            return Err(MoveError::NodeIdExhausted);
        }
        let parent = match target {
            None => self.insert_wrapper(block, NodeKind::BlockQuote(kind::BlockQuote))?,
            Some(ListTarget::Existing(list)) => self.append_item(list)?,
            Some(ListTarget::New(kind)) => {
                let list = self.insert_wrapper(block, NodeKind::List(kind::List { kind, tight: true }))?;
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost middle = self.arena.nodes@; }
                let item = self.append_item(list)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    crate::wrapping::compose(old(self).arena.nodes@, middle, self.arena.nodes@);
                    assert forall|k: u64| #[trigger] old(self).arena.nodes@.contains_key(k) implies
                        self.arena.nodes@.contains_key(k)
                        && self.arena.nodes@[k].kind == old(self).arena.nodes@[k].kind
                        && self.arena.nodes@[k].parent == old(self).arena.nodes@[k].parent by {
                        assert(middle.contains_key(k));
                    }
                }
                item
            }
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = self.arena.nodes@;
            let ghost prior = self.blocks@;
            let ghost staged = *self;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(crate::order::order(staged) == crate::order::prepared(*old(self), block, target));
            assert(rules::retained(old(self).arena.nodes@, before));
            assert(crate::wrapping::unchanged(old(self).arena.nodes@, before));
            assert(before.contains_key(block.0));
            assert(before[block.0].kind == old(self).arena.nodes@[block.0].kind);
            let d = choose|d: Map<u64, nat>| #[trigger] forest(before, d);
            outside_inline(*self, d, block, parent, d[parent.0]);
            assert(crate::forest::edge(before, parent.0, block, d));
            assert(before[block.0].parent != Some(parent));
        }
        self.append_block(parent, block)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = self.arena.nodes@;
            assert forall|k: u64| #[trigger] old(self).arena.nodes@.contains_key(k) implies
                n.contains_key(k) && n[k].kind == old(self).arena.nodes@[k].kind
                && (k != block.0 ==> n[k].parent == old(self).arena.nodes@[k].parent) by {
                assert(before.contains_key(k));
                assert(n[k].parent == if k == block.0 { Some(parent) } else { before[k].parent });
            }
            let d = choose|d: Map<u64, nat>| #[trigger] forest(before, d);
            crate::order::move_order(staged, *self, block, parent);
            crate::wrapping::after_append(before, n, d, prior, self.blocks@, block, parent, 0);
            crate::wrapping::compose(old(self).arena.nodes@, before, n);
            assert forall|k: u64| #[trigger] n.contains_key(k) ==
                (old(self).arena.nodes@.contains_key(k)
                    || old(self).arena.next_id <= k < self.arena.next_id) by {
                assert(n.contains_key(k) == before.contains_key(k));
                if matches!(target, Some(ListTarget::New(_))) {
                    assert(before.dom() == old(self).arena.nodes@.dom().insert(old(self).arena.next_id)
                        .insert((old(self).arena.next_id + 1) as u64));
                } else {
                    assert(before.dom() == old(self).arena.nodes@.dom().insert(old(self).arena.next_id));
                }
            }
            assert(n[block.0].parent == Some(parent));
            assert(n[parent.0].children@ =~= seq![block]);
            assert(n[parent.0].parent == before[parent.0].parent);
        }
        Ok(())
    }
}

#[cfg(verus_keep_ghost)]
use crate::{mutation, mixed::{accepts, maps, pending_empty}, wrapping::{cost, only_wrap, in_bounds}};

// Wrapping has no cursor records. Other edits share the same preparation
// step but may append records to the transaction log.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait EditHandler {
    type Error: std::fmt::Debug;
    fn replace_error(error: super::text::ReplaceError) -> Self::Error;
    fn document_error(error: DocumentError) -> Self::Error;
    fn position_error(error: super::validation::PositionError) -> Self::Error;
    fn wrap_error(error: MoveError) -> Self::Error;
    fn other(doc: &mut Document, edit: crate::Edit, changes: &mut Vec<crate::remap::Change>)
        -> Result<(), Self::Error>;
}

impl super::tree::Staged {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires if mutation::node_edit(edit) {
            mutation::ready(self, crate::structural_width::cost(edit))
        } else {
            ||| edit is ReplaceNodeText && mutation::ready(self, crate::structural_width::cost(edit))
            ||| pending_empty(self) && accepts(self.document, edit)
        },
        ensures
            mutation::node_edit(edit) ==> {
                &&& r.is_ok() == mutation::permitted(self.document, edit)
                &&& r.is_ok() ==> mutation::changed(self, r.unwrap(), edit)
            },
            edit is ReplaceNodeText ==> r.is_ok() == mutation::permitted(self.document, edit),
            !mutation::node_edit(edit) && (!(edit is ReplaceNodeText) || accepts(self.document, edit))
                ==> (r.is_ok() == (if only_wrap(edit) {
                crate::wrapping::eligible(self.document, edit)
                    && self.document.arena.next_id + cost(edit) <= u64::MAX
            } else {
                crate::mixed::offsets_valid(self.document, edit)
            })),
            !mutation::node_edit(edit) && r.is_ok() ==> {
                let next = r.unwrap();
                let delta = next.changes@.skip(self.changes@.len() as int);
                &&& sound(next.document)
                &&& self.removed_blocks.snapshots@.len() == 0 ==> pending_empty(next)
                &&& edit is ReplaceNodeText ==> next.removed_blocks == self.removed_blocks
                &&& crate::mixed::targets(self.document, next.document)
                &&& crate::initial::stable(self.document, next.document)
                &&& next.document.arena.next_id == self.document.arena.next_id + cost(edit)
                &&& next.changes@ == self.changes@ + delta
                &&& maps(self.document, next.document, delta)
                &&& if only_wrap(edit) {
                    &&& crate::mixed::allocated(self.document, next.document)
                    &&& crate::mixed::created(next.document, edit, self.document.arena.next_id as int)
                    &&& crate::order::order(next.document) == crate::order::step(
                        crate::order::order(self.document), crate::mixed::parents(self.document),
                        self.document.arena.next_id as int, edit)
                    &&& crate::mixed::parents(next.document) == crate::mixed::reparent(
                        crate::mixed::parents(self.document), edit, self.document.arena.next_id as int)
                    &&& next.changes@ == self.changes@
                    &&& crate::wrapping::retained_kinds(self.document, next.document)
                    &&& crate::wrapping::unchanged(self.document.arena.nodes@, next.document.arena.nodes@)
                    &&& forall|p: crate::TextBlockPosition| #[trigger] in_bounds(self.document, p)
                        ==> in_bounds(next.document, p)
                } else if let crate::Edit::Delete(span) = edit {
                    crate::mixed::deleted(self.document, next.document, span, delta)
                } else if crate::mixed::can_type(self.document, edit) {
                    crate::mixed::typed(self.document, next.document, edit, delta)
                } else {
                    crate::trace::write_result(self.document, next.document, edit, Some(delta))
                }
            },
    ))]
    pub(crate) fn apply<H: EditHandler>(mut self, edit: crate::Edit) -> Result<Self, H::Error> {
        if matches!(edit, crate::Edit::InsertNode { .. } | crate::Edit::RemoveNode(_)) {
            return match self.apply_node(edit) {
                Ok(staged) => Ok(staged),
                Err(error) => Err(H::document_error(error)),
            };
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let input = edit;
            if let crate::Edit::ReplaceNodeText { node, text } = input {
                if mutation::ready(self, text@.len()) {
                    crate::structural_width::usable(self.document, edit, text@.len());
                    if mutation::permitted(self.document, edit) {
                        crate::structural_width::available(self.document, node, text);
                    }
                }
                if crate::mixed::available(self.document, edit) {
                    let block = choose|b: NodeId|
                        #[trigger] crate::trace::replacement_block(self.document, edit, b);
                    crate::trace::block_fits(self.document, edit, block);
                    assert(mutation::permitted(self.document, edit));
                }
                assert(crate::trace::replacement_fits(self.document, edit));
            }
        }
        self.removed_blocks.prepare(&self.document, &edit, &mut self.changes);
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = self.document; let ghost prior = self.changes@; }
        let result = match edit {
            crate::Edit::WrapInQuote(block) => self.document.wrap_block(block, None),
            crate::Edit::WrapInList { block, list } => self.document.wrap_block(block, Some(list)),
            crate::Edit::ReplaceNodeText { node, text } => {
                if let Err(error) = super::text::replace(&mut self.document.arena, node, text, &mut self.changes) {
                    return Err(H::replace_error(error));
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    crate::mixed::logged_write(before, self.document, node, text,
                        prior, self.changes@);
                }
                return Ok(self);
            }
            crate::Edit::Delete(span) => {
                let handled = self.document.delete_code(span, &mut self.changes);
                #[cfg(verus_keep_ghost)]
                proof! { assert(handled != Ok(false)); }
                match handled {
                    Ok(true) => {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            let tail = self.changes@.skip(prior.len() as int);
                            assert(prior + tail =~= self.changes@);
                            assert(crate::mixed::deleted(before, self.document, span, tail));
                        }
                    }
                    Ok(false) => H::other(&mut self.document, crate::Edit::Delete(span), &mut self.changes)?,
                    Err(error) => return Err(H::position_error(error)),
                }
                return Ok(self);
            }
            other => {
                let handled = self.document.insert_direct(&other, &mut self.changes);
                #[cfg(verus_keep_ghost)]
                proof! { assert(handled != Ok(false)); }
                match handled {
                    Ok(true) => {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            let tail = self.changes@.skip(prior.len() as int);
                            assert(prior + tail =~= self.changes@);
                            assert(crate::mixed::typed(before, self.document, edit, tail));
                        }
                    }
                    Ok(false) => H::other(&mut self.document, other, &mut self.changes)?,
                    Err(error) => return Err(H::position_error(error)),
                }
                return Ok(self);
            }
        };
        if let Err(error) = result {
            return Err(H::wrap_error(error));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::wrapping::preserve_positions(before, self.document);
            let expected = crate::mixed::reparent(crate::mixed::parents(before), edit,
                before.arena.next_id as int);
            let actual = crate::mixed::parents(self.document);
            assert(actual =~= expected) by {
                assert forall|k: u64| #[trigger] actual.contains_key(k) == expected.contains_key(k)
                    && (actual.contains_key(k) ==> actual[k] == expected[k]) by {
                    let m = before.arena.nodes@;
                    let n = self.document.arena.nodes@;
                    assert(n.contains_key(k) == (m.contains_key(k)
                        || before.arena.next_id <= k < self.document.arena.next_id));
                }
            }
            assert(self.changes@.skip(prior.len() as int) =~= Seq::<crate::remap::Change>::empty());
            assert(prior + seq![] =~= prior);
        }
        Ok(self)
    }
}
