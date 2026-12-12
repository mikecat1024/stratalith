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
