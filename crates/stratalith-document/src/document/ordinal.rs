use super::{Document, NodeId, walk};
#[cfg(verus_keep_ghost)]
use crate::{
    restore_lookup::{self as lookup, answer, matches_query, searching},
    restore_model::{Plan, describes},
    restore_save::live,
    wrap::sound,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Clone, Copy)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) enum By {
    Block(NodeId),
    Ordinal(usize),
}

// The snapshot numbers every block, including containers and list items.
// Inline nodes take part in the walk but do not advance the ordinal.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires sound(*doc),
    ensures forall|plan: Plan, raw: Seq<u8>| #[trigger] describes(*doc, plan, raw)
        ==> answer(*doc, plan.ids, query, r),
        r.is_some() ==> matches_query(query, r.unwrap().0, r.unwrap().1 as int),
))]
fn find(doc: &Document, query: By) -> Option<(NodeId, usize)> {
    let mut pending = Vec::new();
    walk::descend(&mut pending, doc.blocks.as_slice());
    let mut used = 0u32;
    let mut ordinal = 0usize;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(pending@ =~= doc.blocks@.reverse());
        lookup::start(*doc, query);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            sound(*doc), ordinal <= used, live(*doc, pending@),
            searching(*doc, query, pending@, used as int, ordinal as int),
        decreases u32::MAX - used,
    ))]
    while !pending.is_empty() && used < u32::MAX {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost prev = pending@;
            assert(doc.arena.nodes@.contains_key(prev[prev.len()-1].0));
        }
        let node = walk::pop_live(&doc.arena, &mut pending).expect("linked document node");
        let is_block = node.kind.is_block();
        let found = is_block && match query {
            By::Block(id) => node.id == id,
            By::Ordinal(index) => index == ordinal,
        };
        #[cfg(verus_keep_ghost)]
        proof! { lookup::visit(*doc, query, prev, used as int, ordinal as int); }
        if found {
            return Some((node.id, ordinal));
        }
        if is_block {
            ordinal += 1;
        }
        walk::descend(&mut pending, node.children.as_slice());
        used += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { lookup::finish(*doc, query, pending@, used as int, ordinal as int); }
    None
}

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn valid(doc: Document) -> bool { sound(doc) }

pub closed spec fn ordinal_of(doc: Document, block: NodeId, r: Option<usize>) -> bool {
    forall|plan: Plan, raw: Seq<u8>| #[trigger] describes(doc, plan, raw)
        ==> lookup::index_of(doc, plan.ids, block, r)
}

pub closed spec fn resolve(doc: Document, index: usize, r: Option<NodeId>) -> bool {
    forall|plan: Plan, raw: Seq<u8>| #[trigger] describes(doc, plan, raw)
        ==> lookup::at_index(doc, plan.ids, index, r)
}
}

/// Return the zero-based block ordinal used by the snapshot format.
/// Missing and inline IDs have no ordinal. Only the first `u32::MAX`
/// nodes can be stored in a snapshot.
///
/// ```
/// use stratalith_document::{binary, builder::*};
/// let doc = document([paragraph([text("a")]), paragraph([])])?;
/// assert_eq!(binary::block_ordinal(&doc, doc.blocks()[1]), Some(1));
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires valid(*doc),
    ensures ordinal_of(*doc, block, r),
))]
pub fn block_ordinal(doc: &Document, block: NodeId) -> Option<usize> {
    let (_, index) = find(doc, By::Block(block))?;
    Some(index)
}

/// Resolve a snapshot block ordinal in preorder, skipping inline nodes.
/// Returns `None` outside the snapshot's block sequence.
///
/// ```
/// use stratalith_document::{binary, builder::*};
/// let doc = document([paragraph([text("a")])])?;
/// assert_eq!(binary::block_at_ordinal(&doc, 0), Some(doc.blocks()[0]));
/// assert_eq!(binary::block_at_ordinal(&doc, 1), None);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires valid(*doc),
    ensures resolve(*doc, index, r),
))]
pub fn block_at_ordinal(doc: &Document, index: usize) -> Option<NodeId> {
    let (block, _) = find(doc, By::Ordinal(index))?;
    Some(block)
}

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) proof fn precondition(doc: Document)
    ensures valid(doc) == sound(doc),
{}

pub(crate) proof fn saved(doc: Document, plan: Plan, raw: Seq<u8>, block: NodeId, r: Option<usize>)
    requires describes(doc, plan, raw), ordinal_of(doc, block, r),
    ensures lookup::index_of(doc, plan.ids, block, r),
{}

pub(crate) proof fn opened(doc: Document, plan: Plan, raw: Seq<u8>, index: usize, r: Option<NodeId>)
    requires describes(doc, plan, raw), resolve(doc, index, r),
    ensures lookup::at_index(doc, plan.ids, index, r),
{}
}
