use super::{Document, text, validation::PositionError};
use crate::{Edit, NodeKind, coordinates::byte_offset, remap::Change};
#[cfg(verus_keep_ghost)]
use crate::{NodeId, TextBlockPosition};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, utf8::*};

#[cfg(verus_keep_ghost)]
verus! {
proof fn scalar_bound(s: Seq<char>)
    ensures s.len() <= encode_utf8(s).len(),
    decreases s.len(),
{
    if s.len() > 0 {
        scalar_bound(s.drop_last());
        encode_utf8_push(s.drop_last(), s.last());
        assert(s.drop_last().push(s.last()) =~= s);
    }
}

proof fn split(original: Seq<char>, left: Seq<char>, right: Seq<char>, i: int)
    requires 0 <= i <= original.len(),
        encode_utf8(left) + encode_utf8(right) == encode_utf8(original),
        encode_utf8(left).len() == encode_utf8(original.take(i)).len(),
    ensures left == original.take(i), right == original.skip(i),
{
    let a = original.take(i);
    let b = original.skip(i);
    assert(a + b =~= original);
    encode_utf8_concat(a, b);
    let cut = encode_utf8(left).len() as int;
    let bytes = encode_utf8(original);
    assert(bytes.take(cut) =~= encode_utf8(left));
    assert(bytes.take(cut) =~= encode_utf8(a));
    assert(bytes.skip(cut) =~= encode_utf8(right));
    assert(bytes.skip(cut) =~= encode_utf8(b));
    encode_utf8_decode_utf8(left);
    encode_utf8_decode_utf8(right);
    encode_utf8_decode_utf8(a);
    encode_utf8_decode_utf8(b);
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires offset <= len, len == old(target)@.len(),
    ensures final(target)@ == old(target)@.take(offset as int) + input@ + old(target)@.skip(offset as int),
))]
fn insert(target: &mut String, offset: usize, len: usize, input: &str) {
    if offset == len {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(target@.take(offset as int) =~= target@);
            assert(target@.skip(offset as int) =~= Seq::<char>::empty());
        }
        target.push_str(input);
        return;
    }
    let byte = byte_offset(target, offset);
    let (left, right) = target.as_str().split_at(byte);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(encode_utf8(left@) + encode_utf8(right@) == encode_utf8(target@));
        split(target@, left@, right@, offset as int);
    }
    let mut updated = String::new();
    updated.push_str(left);
    updated.push_str(input);
    updated.push_str(right);
    *target = updated;
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn insertion(edit: Edit) -> Option<(TextBlockPosition, Seq<char>)> {
    match edit {
        Edit::InsertText { at, text } => Some((at, text@)),
        Edit::InsertHardBreak(at) => Some((at, seq!['\n'])),
        _ => None,
    }
}

pub(super) open spec fn code(doc: Document, at: TextBlockPosition) -> bool {
    doc.arena.nodes@.contains_key(at.block.0) && doc.arena.nodes@[at.block.0].kind is CodeBlock
}

pub(super) open spec fn target(doc: Document, edit: Edit, at: TextBlockPosition) -> Option<NodeId> {
    let m = doc.arena.nodes@;
    let id = at.block.0;
    if code(doc, at) { Some(at.block) }
    else if edit is InsertText && m.contains_key(id) && crate::wrap::inline_block(m[id].kind)
        && m[id].children@.len() == 1 {
        let leaf = m[id].children@[0];
        if !m.contains_key(leaf.0) { None } else {
            match m[leaf.0].kind {
                NodeKind::Text(_) => Some(leaf),
                NodeKind::Code(c) if at.offset != c.0@.len()
                    || at.affinity == crate::Affinity::Upstream => Some(leaf),
                _ => None,
            }
        }
    } else { None }
}

pub(super) proof fn direct_width(doc: Document, edit: Edit, at: TextBlockPosition, leaf: NodeId, d: Map<u64, nat>)
    requires crate::wrap::sound(doc), crate::forest::forest(doc.arena.nodes@, d),
        target(doc, edit, at) == Some(leaf),
    ensures ({
        let m = doc.arena.nodes@;
        &&& crate::ancestor::nearest(m, d, leaf) == Some(at.block)
        &&& crate::cursor::lookup(m, at.block, Some(leaf)) == Some(0nat)
        &&& crate::cursor::subtree_width(m, at.block) == crate::cursor::node_width(m[leaf.0].kind)
    }),
{
    let m = doc.arena.nodes@;
    let root = at.block;
    assert(m.dom().len() > 0);
    if root != leaf {
        assert(crate::forest::children(m, root.0).contains(leaf));
        assert(crate::forest::edge(m, root.0, leaf, d));
        assert(m.dom().remove(root.0).contains(leaf.0));
        assert(m.dom().remove(root.0).len() > 0);
        assert(m.dom().len() >= 2);
        assert(crate::traversal::advance(m, seq![root], true) =~= seq![leaf]);
    }
    assert(crate::traversal::advance(m, seq![leaf], false) =~= Seq::<NodeId>::empty());
    reveal_with_fuel(crate::cursor::pending_width, 3);
    reveal_with_fuel(crate::cursor::pending_offset, 2);
    reveal_with_fuel(crate::ancestor::nearest, 2);
}

}

impl Document {
    // Neither direct code nor a sole editable text child needs sibling merging.
    // Paragraph and heading hard breaks still go through inline splitting.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires crate::wrap::sound(*old(self)),
        ensures
            crate::wrap::sound(*final(self)),
            r == Ok(true)
                ==> crate::mixed::maps(*old(self), *final(self), final(changes)@.skip(old(changes)@.len() as int)),
            final(self).blocks@ == old(self).blocks@,
            final(self).arena.next_id == old(self).arena.next_id,
            match insertion(*edit) {
                Some((at, input)) if target(*old(self), *edit, at).is_some() => {
                    let m = old(self).arena.nodes@;
                    let n = final(self).arena.nodes@;
                    let id = target(*old(self), *edit, at).unwrap().0;
                    let s = text::field(m[id].kind).unwrap()@;
                    let v = text::field(n[id].kind);
                    if at.offset > s.len() {
                        r == Err(PositionError::OffsetOutOfBounds { offset: at.offset, len: s.len() as usize })
                            && *final(self) == *old(self) && final(changes)@ == old(changes)@
                    } else if input.len() == 0 {
                        r == Ok(true) && *final(self) == *old(self) && final(changes)@ == old(changes)@
                    } else {
                        &&& r == Ok(true)
                        &&& input.len() <= usize::MAX
                        &&& v.is_some() && v.unwrap()@ == s.take(at.offset as int) + input + s.skip(at.offset as int)
                        &&& n == m.insert(id, text::written(m[id], v.unwrap()))
                        &&& crate::wrap::inline_block(m[at.block.0].kind)
                            ==> n[at.block.0] == m[at.block.0]
                        &&& final(changes)@ == old(changes)@.push(Change::Insert {
                            block: at.block, offset: at.offset, len: input.len() as usize,
                        })
                    }
                },
                _ => r == Ok(false) && *final(self) == *old(self) && final(changes)@ == old(changes)@,
            },
    ))]
    pub(super) fn insert_direct(
        &mut self,
        edit: &Edit,
        changes: &mut Vec<Change>,
    ) -> Result<bool, PositionError> {
        let (at, input) = match edit {
            Edit::InsertText { at, text } => (*at, text.as_str()),
            Edit::InsertHardBreak(at) => {
                #[cfg(verus_keep_ghost)]
                proof! { reveal_strlit("\n"); }
                (*at, "\n")
            }
            _ => return Ok(false),
        };
        let Some(node) = self.arena.get(at.block) else { return Ok(false) };
        let (leaf, len) = match &node.kind {
            NodeKind::CodeBlock(block) => (at.block, block.code.chars().count()),
            NodeKind::Paragraph(_) | NodeKind::Heading(_) => {
                if !matches!(edit, Edit::InsertText { .. }) || node.children.len() != 1 {
                    return Ok(false);
                }
                let id = node.children[0];
                let Some(child) = self.arena.get(id) else { return Ok(false) };
                let len = match &child.kind {
                    NodeKind::Text(t) => t.0.chars().count(),
                    NodeKind::Code(c) => {
                        let len = c.0.chars().count();
                        // Downstream typing at the end creates a plain text sibling.
                        if at.offset == len && matches!(at.affinity, crate::Affinity::Downstream) {
                            return Ok(false);
                        }
                        len
                    }
                    _ => return Ok(false),
                };
                (id, len)
            }
            _ => return Ok(false),
        };
        if at.offset > len {
            return Err(PositionError::OffsetOutOfBounds { offset: at.offset, len });
        }
        if input.is_empty() {
            return Ok(true);
        }
        let target = text::text_mut(&mut self.arena, leaf).unwrap();
        insert(target, at.offset, len, input);
        // The byte length witnesses the scalar count bound without another scan.
        let _bytes = target.as_str().as_bytes().len();
        changes.push(Change::Insert {
            block: at.block,
            offset: at.offset,
            len: input.chars().count(),
        });
        #[cfg(verus_keep_ghost)]
        proof! {
            let value = *target;
            let m = old(self).arena.nodes@;
            let d = choose|d: Map<u64, nat>| #[trigger] crate::forest::forest(m, d);
            crate::trace::write_preserves(m, d, self.blocks@, leaf, value);
            crate::placement_invariant::after_write(m, self.arena.nodes@, d, leaf, value);
            scalar_bound(value@);
            direct_width(*old(self), *edit, at, leaf, d);
            assert(crate::cursor::subtree_width(m, at.block) + input@.len() == value@.len());
            let len = input@.len() as usize;
            crate::trace::direct_insert_maps(*old(self), *self, at, leaf, len, d);
            assert(changes@.skip(old(changes)@.len() as int) =~= seq![Change::Insert {
                block: at.block, offset: at.offset, len,
            }]);
        }
        Ok(true)
    }
}
