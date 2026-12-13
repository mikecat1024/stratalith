use crate::{
    NodeKind, OperationId, builtin::CARET_PARAGRAPH, current_text::{at, current, matches_replica},
    kind, materialize::rendered, propose::Sites,
    replay_layout::{admission::decision, admitted, structure::Structure, walk::{Site, keys}},
    stream::source, text_reads::{Texts, active, body},
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn has_text(value: NodeKind) -> bool {
    match value {
        NodeKind::Text(kind::Text(s)) | NodeKind::Code(kind::Code(s)) => s@.len() > 0,
        _ => false,
    }
}

pub(crate) open spec fn nonempty(
    removed: Set<OperationId>, sites: Sites, flag: bool, values: Seq<NodeKind>,
) -> bool {
    &&& values.len() == sites.len()
    &&& forall|i: int| 0 <= i < sites.len() && !(flag && i == sites.len()-1)
        && removed.contains((#[trigger] sites[i]).0) ==> has_text(values[i])
}

// Admission and materialization read the same replica. Only its absence
// permits the recorded body to supply the visible text.
proof fn leaf(s: &Structure, texts: &Texts, site: Site, block: bool, value: NodeKind)
    requires
        decision(s, site, texts, Some(block)), s.removed.keys().contains(site.0),
        matches_replica(texts, site.0, s.kinds@[site.0], value),
    ensures has_text(value),
{
    let id = site.0;
    let k = s.kinds@[id];
    assert(k is Text || k is Code);
    let v = choose|v: Option<String>| #[trigger] body(texts, id, v) && value == rendered(k, v);
    if let Some(text) = v {
        assert(active(texts, id) == Some(text@.len() > 0));
        assert(text@.len() > 0);
    } else {
        assert(active(texts, id).is_none());
        assert(value == k && has_text(k));
    }
}

pub(crate) proof fn preserved(
    s: &Structure, texts: &Texts, sites: Sites, flag: bool, values: Seq<NodeKind>,
)
    requires
        admitted::projection(s, texts, sites, flag),
        current(texts, sites, source(s.kinds@, flag), values),
    ensures nonempty(s.removed.keys(), sites, flag, values),
{
    let src = source(s.kinds@, flag);
    assert forall|i: int| 0 <= i < sites.len() && !(flag && i == sites.len()-1)
        && s.removed.keys().contains((#[trigger] sites[i]).0) implies has_text(values[i]) by {
        let id = sites[i].0;
        if flag {
            let last = sites.len()-1;
            assert(keys(sites)[i] != keys(sites)[last]);
            assert(keys(sites)[i] == id && keys(sites)[last] == CARET_PARAGRAPH);
        }
        assert(src[id] == s.kinds@[id]);
        assert(at(texts, sites, src, values, i));
        let b = choose|b: bool| #[trigger] decision(s, sites[i], texts, Some(b));
        leaf(s, texts, sites[i], b, values[i]);
    }
}
}
