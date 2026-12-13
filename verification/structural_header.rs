use crate::{
    BlockSpan, Document, NodeId, cursor::subtree_width, removals::live_block,
    structural_width::fits, validation::{span_bounds, valid_span},
    wrap::sound, wrapping::in_bounds,
};
use vstd::prelude::*;

verus! {
// The snapshot header stores scalar offsets in u32 on both platforms.
// Reserving the difference lets the existing usize width proof carry that limit.
pub(crate) open spec fn margin() -> nat {
    (usize::MAX - u32::MAX) as nat
}

pub(crate) open spec fn widths(d: Document, extra: nat) -> bool {
    let m = d.arena.nodes@;
    &&& extra <= u32::MAX
    &&& forall|b: NodeId| #[trigger] live_block(m, b) ==> subtree_width(m, b) + extra <= u32::MAX
}

pub(crate) proof fn padded(d: Document, extra: nat)
    requires widths(d, extra),
    ensures fits(d, margin() + extra),
{
    assert(u32::MAX <= usize::MAX);
    let m = d.arena.nodes@;
    assert forall|b: NodeId| #[trigger] live_block(m, b) implies
        subtree_width(m, b) + (margin() + extra) <= usize::MAX by {
        assert(subtree_width(m, b) + extra <= u32::MAX);
    }
}

pub(crate) open spec fn encodable(d: Document, s: BlockSpan) -> bool {
    &&& in_bounds(d, s.anchor) && in_bounds(d, s.focus)
    &&& s.anchor.offset <= u32::MAX && s.focus.offset <= u32::MAX
}

pub(crate) proof fn endpoints(d: Document, s: BlockSpan, future: nat)
    requires sound(d), valid_span(d, s), fits(d, margin() + future),
    ensures encodable(d, s),
{
    span_bounds(d, s);
    assert(live_block(d.arena.nodes@, s.anchor.block));
    assert(live_block(d.arena.nodes@, s.focus.block));
}
}
