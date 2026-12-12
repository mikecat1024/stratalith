use crate::{emit, layout, payload, payload_injective::same, NodeKind, Reader, Writer};
use vstd::prelude::*;

verus! {
// Start between records in an arbitrary output stream. On success the
// decoder must stop exactly at the next record, whatever bytes follow.
fn roundtrip(out: &mut Writer, kind: &NodeKind, count: usize, suffix: &[u8]) {
    proof { out.expose(); }
    let start = out.0.len();
    if emit::write_node(out, kind, count).is_err() {
        return;
    }
    proof { out.expose(); }
    let (prefix, written) = out.0.as_slice().split_at(start);
    let mut input = Vec::new();
    input.extend_from_slice(written);
    input.extend_from_slice(suffix);
    proof {
        assert(prefix@ =~= old(out).bytes());
        assert(written@ =~= layout::bytes(*kind) + crate::field::word(count as u32));
        assert(input@ == payload::record(*kind, count as u32, suffix@));
    }
    let result = payload::read_node(Reader::new(input.as_slice()));
    proof { payload::recover(input@, *kind, count as u32, suffix@, result); }
    let (rest, actual, children) = result.unwrap();
    assert(same(*kind, actual));
    assert(children == count);
    assert(rest.bytes() == suffix@);
}
}
