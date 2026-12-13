use super::{
    FIRST_TEXT, Layout, Move, ROOT_PARAGRAPH, Revision, describes, follows, initial, no_child, prefix,
};
use vstd::prelude::*;

verus! {
pub(crate) proof fn seeded(l: Layout)
    requires describes(seq![], l),
    ensures initial(l), l.list(Some(FIRST_TEXT)) == seq![],
{
    let ops = Seq::<Move>::empty();
    let h = choose|h: Seq<Revision>| #[trigger] prefix(ops, h, ops.len() as int) && h.last().0 == l;
    assert(h.len() == 1 && h[0].0 == l);
    assert(h[0].0.valid());
    no_child(l, Some(FIRST_TEXT));
}

// Reattaching the only leaf removes it from a singleton list and puts it
// back at index zero. An inactive placement leaves the seeded edge intact.
pub(crate) proof fn unchanged(l: Layout, active: bool)
    requires l.valid(), describes(seq![(FIRST_TEXT, Some(ROOT_PARAGRAPH), None, active)], l),
    ensures initial(l), l.list(Some(FIRST_TEXT)) == seq![],
{
    let parent = Some(ROOT_PARAGRAPH);
    let ops: Seq<Move> = seq![(FIRST_TEXT, parent, None, active)];
    let h = choose|h: Seq<Revision>| #[trigger] prefix(ops, h, ops.len() as int) && h.last().0 == l;
    assert(h.len() == 2 && h[1].0 == l);
    let before = h[0].0;
    assert(initial(before));
    assert(follows(h[0], h[1], ops[0]));
    if h[1].1 {
        assert(l.links() =~= before.links());
        assert(before.valid());
        assert(!before.list(None).contains(FIRST_TEXT));
        assert(l.list(None) == before.without(None, FIRST_TEXT));
        let children = before.list(parent);
        assert(children[0] == FIRST_TEXT);
        assert(children.contains(FIRST_TEXT));
        assert(children.index_of(FIRST_TEXT) == 0);
        let rest = before.without(parent, FIRST_TEXT);
        assert(rest =~= seq![]);
        assert(l.list(parent) == rest.insert(0, FIRST_TEXT));
        assert(l.list(parent) =~= seq![FIRST_TEXT]);
    } else {
        assert(l == before);
    }
    no_child(l, Some(FIRST_TEXT));
}
}
