use super::{Document, text, validation::PositionError};
use crate::{Edit, NodeKind, coordinates::byte_offset, remap::Change};
#[cfg(verus_keep_ghost)]
use crate::TextBlockPosition;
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
}

impl Document {
    // A code block owns its text directly and has no inline children to normalize.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires crate::wrap::sound(*old(self)),
        ensures
            crate::wrap::sound(*final(self)),
            r == Ok(true)
                ==> crate::mixed::maps(*old(self), *final(self), final(changes)@.skip(old(changes)@.len() as int)),
            final(self).blocks@ == old(self).blocks@,
            final(self).arena.next_id == old(self).arena.next_id,
            match insertion(*edit) {
                Some((at, input)) if code(*old(self), at) => {
                    let m = old(self).arena.nodes@;
                    let n = final(self).arena.nodes@;
                    let id = at.block.0;
                    let s = text::field(m[id].kind).unwrap()@;
                    let v = text::field(n[id].kind);
                    if at.offset > s.len() {
                        r == Err(PositionError::OffsetOutOfBounds { offset: at.offset, len: s.len() as usize })
                            && *final(self) == *old(self) && final(changes)@ == old(changes)@
                    } else if input.len() == 0 {
                        r == Ok(true) && *final(self) == *old(self) && final(changes)@ == old(changes)@
                    } else {
                        &&& r == Ok(true)
                        &&& v.is_some() && v.unwrap()@ == s.take(at.offset as int) + input + s.skip(at.offset as int)
                        &&& n == m.insert(id, text::written(m[id], v.unwrap()))
                        &&& final(changes)@ == old(changes)@.push(Change::Insert {
                            block: at.block, offset: at.offset, len: input.len() as usize,
                        })
                    }
                },
                _ => r == Ok(false) && *final(self) == *old(self) && final(changes)@ == old(changes)@,
            },
    ))]
    pub(super) fn insert_code(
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
        let NodeKind::CodeBlock(block) = &node.kind else { return Ok(false) };
        let len = block.code.chars().count();
        if at.offset > len {
            return Err(PositionError::OffsetOutOfBounds { offset: at.offset, len });
        }
        if input.is_empty() {
            return Ok(true);
        }
        let target = text::text_mut(&mut self.arena, at.block).unwrap();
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
            crate::trace::write_preserves(m, d, self.blocks@, at.block, value);
            crate::placement_invariant::after_write(m, self.arena.nodes@, d, at.block, value);
            scalar_bound(value@);
            assert(m.dom().len() > 0);
            assert(crate::traversal::advance(m, seq![at.block], false) =~= Seq::<crate::NodeId>::empty());
            reveal_with_fuel(crate::cursor::pending_width, 2);
            assert(crate::cursor::subtree_width(m, at.block) + input@.len() == value@.len());
            let len = input@.len() as usize;
            crate::trace::code_insert_maps(*old(self), *self, at, len);
            assert(changes@.skip(old(changes)@.len() as int) =~= seq![Change::Insert {
                block: at.block, offset: at.offset, len,
            }]);
        }
        Ok(true)
    }
}
