use super::{
    NodeKind, OperationId, kind, recorded_kind, structure::Structure, walk::{self, Site},
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::replay_layout::{Move, admitted, describes};

#[cfg(verus_keep_ghost)]
verus! {
#[verifier::prophetic]
pub(crate) open spec fn decision<A: Fn(&Structure, Site, &NodeKind) -> bool, F: Fn(OperationId) -> Option<bool>>(
    s: &Structure, site: Site,
    allowed: A, live: F, r: Option<bool>,
) -> bool {
    let id = site.0;
    let kinds = s.kinds@;
    if !kinds.contains_key(id) {
        r.is_none()
    } else {
        let k = kinds[id];
        exists|ok: bool| #[trigger] allowed.ensures((s, site, &k), ok) && if !ok {
            r.is_none()
        } else if !s.removed.keys().contains(id) {
            r == Some(matches!(k, NodeKind::Paragraph(_) | NodeKind::Heading(_) | NodeKind::CodeBlock(_)))
        } else {
            match k {
                NodeKind::Text(kind::Text(body)) | NodeKind::Code(kind::Code(body)) =>
                    exists|v: Option<bool>| #[trigger] live.ensures((id,), v)
                        && r == if v == Some(true) || (v.is_none() && body@.len() > 0) {
                            Some(false)
                        } else { None },
                _ => r.is_none(),
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires s.valid(),
        s.kinds@.contains_key(site.0) ==> allowed.requires((s, site, &s.kinds@[site.0])),
        live.requires((site.0,)),
    ensures decision(s, site, *allowed, *live, r),
        r.is_some() ==> s.kinds@.contains_key(site.0),
))]
fn accept<A: Fn(&Structure, Site, &NodeKind) -> bool, F: Fn(OperationId) -> Option<bool>>(
    s: &Structure,
    site: Site,
    allowed: &A,
    live: &F,
) -> Option<bool> {
    let id = site.0;
    let kind = recorded_kind::lookup(&s.kinds, id)?;
    if !allowed(s, site, kind) {
        return None;
    }
    if s.removed.contains(id) {
        // A concurrent insertion can keep a deleted inline leaf alive.
        let (NodeKind::Text(kind::Text(body)) | NodeKind::Code(kind::Code(body))) = kind else {
            return None;
        };
        if !live(id).unwrap_or(!body.is_empty()) {
            return None;
        }
    }
    Some(kind.is_text_block())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires s.valid(), exists|ops: Seq<Move>| #[trigger] describes(ops, s.layout),
        forall|site: Site, k: &NodeKind| #[trigger] allowed.requires((s, site, k)),
        forall|key: OperationId| #[trigger] live.requires((key,)),
    ensures admitted::projection(s, *allowed, *live, r.0@, r.1),
))]
pub(crate) fn visible<A: Fn(&Structure, Site, &NodeKind) -> bool, F: Fn(OperationId) -> Option<bool>>(
    s: &Structure,
    allowed: &A,
    live: &F,
) -> (Vec<Site>, bool) {
    let classify = {
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            requires s.valid(),
                s.kinds@.contains_key(site.0) ==> allowed.requires((s, site, &s.kinds@[site.0])),
                live.requires((site.0,)),
            ensures decision(s, site, *allowed, *live, r),
                r.is_some() ==> s.kinds@.contains_key(site.0),
        ))]
        |site: Site| -> Option<bool> { accept(s, site, allowed, live) }
    };
    let (sites, repaired) = walk::visible(&s.layout, classify);
    #[cfg(verus_keep_ghost)]
    proof! { admitted::expose(s, *allowed, *live, classify, sites@, repaired); }
    (sites, repaired)
}
