use super::{id::NodeId, node::Node, store::Store};
use crate::{NodeKind, kind};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn field(k: NodeKind) -> Option<String> {
    match k {
        NodeKind::Text(t) => Some(t.0),
        NodeKind::Code(c) => Some(c.0),
        NodeKind::CodeBlock(b) => Some(b.code),
        _ => None,
    }
}

pub(super) open spec fn written(n: Node<NodeKind>, value: String) -> Node<NodeKind> {
    let kind = match n.kind {
        NodeKind::Text(_) => NodeKind::Text(kind::Text(value)),
        NodeKind::Code(_) => NodeKind::Code(kind::Code(value)),
        NodeKind::CodeBlock(b) => NodeKind::CodeBlock(kind::CodeBlock { code: value, ..b }),
        _ => n.kind,
    };
    Node { kind, ..n }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(arena).indexed(),
    ensures
        final(arena).indexed(), final(arena).next_id == old(arena).next_id,
        r.is_some() == (old(arena).nodes@.contains_key(id.0)
            && field(old(arena).nodes@[id.0].kind).is_some()),
        match r {
            None => final(arena).nodes@ == old(arena).nodes@,
            Some(v) => {
                let n = old(arena).nodes@[id.0];
                &&& field(n.kind) == Some(*v)
                &&& v@.len() == crate::cursor::node_width(n.kind)
                &&& final(arena).nodes@ == old(arena).nodes@.insert(id.0, written(n, *final(v)))
            },
        },
))]
pub(super) fn text_mut(arena: &mut Store<Node<NodeKind>>, id: NodeId) -> Option<&mut String> {
    match &mut arena.get_mut(id)?.kind {
        NodeKind::Text(kind::Text(text)) => Some(text),
        NodeKind::Code(kind::Code(text)) => Some(text),
        NodeKind::CodeBlock(kind::CodeBlock { code: text, .. }) => Some(text),
        _ => None,
    }
}

use super::offset;
use crate::remap::{self, Change};

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) enum ReplaceError {
    Missing(NodeId),
    Incompatible,
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn fits(
    m: Map<u64, Node<NodeKind>>, d: Map<u64, nat>, id: NodeId, len: nat,
) -> bool {
    &&& offset::measurable(m, d, id)
    &&& m.contains_key(id.0) && field(m[id.0].kind).is_some() ==>
        match offset::location(m, d, id) {
            None => true,
            Some(at) => at.offset + len <= usize::MAX,
        }
}

pub(super) open spec fn recorded(
    at: Option<crate::TextBlockPosition>, old_text: Seq<char>, new_text: Seq<char>,
    prior: Seq<Change>, result: Seq<Change>,
) -> bool {
    match at {
        None => result == prior,
        Some(pos) => exists|p: usize, s: usize|
            #[trigger] remap::common_ends(old_text, new_text, p as int, s as int)
            && result == remap::replacement_records(prior, pos, p,
                (old_text.len() - p) as usize, (new_text.len() - p) as usize, s),
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(arena).indexed(),
        exists|d: Map<u64, nat>| #[trigger] fits(old(arena).nodes@, d, id, text@.len()),
    ensures
        final(arena).indexed(), final(arena).next_id == old(arena).next_id,
        r.is_err() ==> final(arena).nodes@ == old(arena).nodes@ && final(changes)@ == old(changes)@,
        ({
            let m = old(arena).nodes@;
            let n = final(arena).nodes@;
            match r {
                Err(ReplaceError::Missing(x)) => x == id && !m.contains_key(id.0),
                Err(ReplaceError::Incompatible) => m.contains_key(id.0) && field(m[id.0].kind).is_none(),
                Ok(()) => {
                    let value = field(n[id.0].kind);
                    &&& m.contains_key(id.0) && field(m[id.0].kind).is_some()
                    &&& value.is_some() && value.unwrap()@ == text@
                    &&& n == m.insert(id.0, written(m[id.0], value.unwrap()))
                    &&& forall|d: Map<u64, nat>| #[trigger] crate::forest::forest(m, d) ==>
                        recorded(offset::location(m, d, id), field(m[id.0].kind).unwrap()@,
                            text@, old(changes)@, final(changes)@)
                },
            }
        }),
))]
pub(super) fn replace(
    arena: &mut Store<Node<NodeKind>>,
    id: NodeId,
    text: String,
    changes: &mut Vec<Change>,
) -> Result<(), ReplaceError> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m = arena.nodes@;
        let ghost rank = choose|d: Map<u64, nat>| #[trigger] fits(m, d, id, text@.len());
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(offset::measurable(m, rank, id)); }
    let at = match offset::locate(arena, id) {
        Ok(at) => at,
        Err(missing) => return Err(ReplaceError::Missing(missing)),
    };
    let Some(target) = text_mut(arena, id) else {
        return Err(ReplaceError::Incompatible);
    };
    #[cfg(verus_keep_ghost)]
    proof! { assert(at == offset::location(m, rank, id)); }
    remap::replace_text(at, target, text, changes);
    #[cfg(verus_keep_ghost)]
    proof! {
        let value = *target;
        assert(field(written(m[id.0], value).kind) == Some(value));
        assert(recorded(at, field(m[id.0].kind).unwrap()@, text@, old(changes)@, changes@));
    }
    Ok(())
}
