use super::{
    NodeKind, kind, placement_check, recorded_kind, structure::Structure,
    text_reads::{self, Texts}, walk::{self, Site},
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::replay_layout::{Move, admitted, describes};

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn decision(
    s: &Structure, site: Site, texts: &Texts, r: Option<bool>,
) -> bool {
    let id = site.0;
    let kinds = s.kinds@;
    if !kinds.contains_key(id) {
        r.is_none()
    } else {
        let k = kinds[id];
        if !placement_check::legal(s, site, k) {
            r.is_none()
        } else if !s.removed.keys().contains(id) {
            r == Some(matches!(k, NodeKind::Paragraph(_) | NodeKind::Heading(_) | NodeKind::CodeBlock(_)))
        } else {
            match k {
                NodeKind::Text(kind::Text(body)) | NodeKind::Code(kind::Code(body)) => {
                    let v = text_reads::active(texts, id);
                    r == if v == Some(true) || (v.is_none() && body@.len() > 0) {
                        Some(false)
                    } else { None }
                },
                _ => r.is_none(),
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires s.valid(), text_reads::valid(texts),
    ensures decision(s, site, texts, r),
        r.is_some() ==> s.kinds@.contains_key(site.0),
))]
fn accept(s: &Structure, site: Site, texts: &Texts) -> Option<bool> {
    let id = site.0;
    let kind = recorded_kind::lookup(&s.kinds, id)?;
    if !placement_check::allowed(s, site, kind) {
        return None;
    }
    if s.removed.contains(id) {
        // A concurrent insertion can keep a deleted inline leaf alive.
        let (NodeKind::Text(kind::Text(body)) | NodeKind::Code(kind::Code(body))) = kind else {
            return None;
        };
        if !text_reads::live(texts, id).unwrap_or(!body.is_empty()) {
            return None;
        }
    }
    Some(kind.is_text_block())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires s.valid(), exists|ops: Seq<Move>| #[trigger] describes(ops, s.layout),
        text_reads::valid(texts),
    ensures admitted::projection(s, texts, r.0@, r.1),
))]
pub(crate) fn visible(s: &Structure, texts: &Texts) -> (Vec<Site>, bool) {
    let classify = {
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            requires s.valid(), text_reads::valid(texts),
            ensures decision(s, site, texts, r),
                r.is_some() ==> s.kinds@.contains_key(site.0),
        ))]
        |site: Site| -> Option<bool> { accept(s, site, texts) }
    };
    let (sites, repaired) = walk::visible(&s.layout, classify);
    #[cfg(verus_keep_ghost)]
    proof! { admitted::expose(s, texts, classify, sites@, repaired); }
    (sites, repaired)
}
