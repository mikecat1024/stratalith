use crate::Affinity;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) type Endpoint = (usize, usize, Affinity);

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn fits(p: Endpoint) -> bool {
    p.0 <= u32::MAX && p.1 <= u32::MAX
}

pub(super) open spec fn word(bytes: Seq<u8>, i: int) -> int {
    bytes[i] as int + 256 * (bytes[i+1] as int + 256 * (bytes[i+2] as int + 256 * bytes[i+3] as int))
}

pub(super) open spec fn layout(bytes: Seq<u8>, anchor: Endpoint, focus: Endpoint) -> bool {
    &&& bytes.len() >= 20
    &&& word(bytes, 0) == anchor.0 && word(bytes, 4) == anchor.1
    &&& word(bytes, 8) == focus.0 && word(bytes, 12) == focus.1
    &&& word(bytes, 16) == (if anchor.2 is Upstream { 1int } else { 0int })
                         + (if focus.2 is Upstream { 2int } else { 0int })
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires i <= 16,
    ensures word(final(bytes)@, i as int) == value,
        forall|j: int| 0 <= j < i ==> #[trigger] final(bytes)@[j] == old(bytes)@[j],
))]
fn put(bytes: &mut [u8; 20], i: usize, value: u32) {
    bytes[i] = (value % 256) as u8;
    bytes[i + 1] = (value / 256 % 256) as u8;
    bytes[i + 2] = (value / 65_536 % 256) as u8;
    bytes[i + 3] = (value / 16_777_216) as u8;
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i <= 16, bytes.len() >= 20,
    ensures r == word(bytes@, i as int), r <= u32::MAX,
))]
fn get(bytes: &[u8], i: usize) -> usize {
    bytes[i] as usize
        + 256 * (bytes[i + 1] as usize
            + 256 * (bytes[i + 2] as usize + 256 * bytes[i + 3] as usize))
}

// The fifth word stores anchor affinity in bit 0 and focus affinity in bit 1.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() == (fits(anchor) && fits(focus)),
        r.is_some() ==> layout(r.unwrap()@, anchor, focus),
))]
pub(super) fn encode(anchor: Endpoint, focus: Endpoint) -> Option<[u8; 20]> {
    if anchor.0 > u32::MAX as usize || anchor.1 > u32::MAX as usize
        || focus.0 > u32::MAX as usize || focus.1 > u32::MAX as usize
    {
        return None;
    }
    let mut bytes = [0; 20];
    put(&mut bytes, 0, anchor.0 as u32);
    put(&mut bytes, 4, anchor.1 as u32);
    put(&mut bytes, 8, focus.0 as u32);
    put(&mut bytes, 12, focus.1 as u32);
    let a = if matches!(anchor.2, Affinity::Upstream) { 1 } else { 0 };
    let f = if matches!(focus.2, Affinity::Upstream) { 2 } else { 0 };
    put(&mut bytes, 16, a + f);
    Some(bytes)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures if bytes.len() < 20 {
        r == Err("Incomplete editor snapshot")
    } else if word(bytes@, 16) > 3 {
        r == Err("Invalid snapshot affinity")
    } else {
        &&& r.is_ok()
        &&& fits(r.unwrap().0) && fits(r.unwrap().1)
        &&& layout(bytes@, r.unwrap().0, r.unwrap().1)
        &&& r.unwrap().2@ == bytes@.skip(20)
    },
))]
pub(super) fn decode(bytes: &[u8]) -> Result<(Endpoint, Endpoint, &[u8]), &'static str> {
    if bytes.len() < 20 {
        return Err("Incomplete editor snapshot");
    }
    let flags = get(bytes, 16);
    if flags > 3 {
        return Err("Invalid snapshot affinity");
    }
    let a = if flags % 2 == 0 { Affinity::Downstream } else { Affinity::Upstream };
    let f = if flags < 2 { Affinity::Downstream } else { Affinity::Upstream };
    let anchor = (get(bytes, 0), get(bytes, 4), a);
    let focus = (get(bytes, 8), get(bytes, 12), f);
    Ok((anchor, focus, bytes.split_at(20).1))
}

use super::{block_at_ordinal, block_ordinal};
use crate::{Document, TextBlockPosition};
#[cfg(verus_keep_ghost)]
use crate::ordinal;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires ordinal::valid(*doc),
    ensures match r {
        Ok(ep) => ordinal::ordinal_of(*doc, p.block, Some(ep.0))
            && ep.1 == p.offset && ep.2 == p.affinity,
        Err(e) => ordinal::ordinal_of(*doc, p.block, None) && e == "Invalid snapshot block index",
    },
))]
pub(super) fn store(doc: &Document, p: TextBlockPosition) -> Result<Endpoint, &'static str> {
    let Some(index) = block_ordinal(doc, p.block) else {
        return Err("Invalid snapshot block index");
    };
    Ok((index, p.offset, p.affinity))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires ordinal::valid(*doc),
    ensures match r {
        Ok(p) => ordinal::resolve(*doc, ep.0, Some(p.block))
            && ep.1 == p.offset && ep.2 == p.affinity,
        Err(e) => ordinal::resolve(*doc, ep.0, None) && e == "Invalid snapshot block index",
    },
))]
pub(super) fn position(doc: &Document, ep: Endpoint) -> Result<TextBlockPosition, &'static str> {
    let (index, offset, affinity) = ep;
    let Some(block) = block_at_ordinal(doc, index) else {
        return Err("Invalid snapshot block index");
    };
    Ok(TextBlockPosition { block, offset, affinity })
}
