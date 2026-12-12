use crate::snapshot_header::{decode, encode, fits, layout, word, Endpoint};
use vstd::prelude::*;

verus! {
fn roundtrip(anchor: Endpoint, focus: Endpoint, body: &[u8])
    requires fits(anchor), fits(focus),
{
    let header = encode(anchor, focus).unwrap();
    let mut bytes = Vec::new();
    bytes.extend_from_slice(&header);
    bytes.extend_from_slice(body);
    proof {
        assert(bytes@ == header@ + body@);
        assert(layout(bytes@, anchor, focus));
    }
    let (a, f, rest) = decode(&bytes).unwrap();
    assert(a == anchor && f == focus);
    assert(rest@ =~= body@);
}

// An accepted header has only one byte representation. No high bits
// of the affinity word, or bytes of either endpoint, can be discarded.
proof fn same_word(a: Seq<u8>, b: Seq<u8>, i: int)
    requires 0 <= i, i + 4 <= a.len(), i + 4 <= b.len(), word(a, i) == word(b, i),
    ensures a[i] == b[i], a[i+1] == b[i+1], a[i+2] == b[i+2], a[i+3] == b[i+3],
{
}

fn canonical(bytes: &[u8]) {
    match decode(bytes) {
        Ok((anchor, focus, body)) => {
            let header = encode(anchor, focus).unwrap();
            proof {
                same_word(header@, bytes@, 0);
                same_word(header@, bytes@, 4);
                same_word(header@, bytes@, 8);
                same_word(header@, bytes@, 12);
                same_word(header@, bytes@, 16);
                assert(header@ =~= bytes@.take(20));
                assert(header@ + body@ =~= bytes@);
            }
        },
        Err(message) => {
            assert(if bytes.len() < 20 { message == "Incomplete editor snapshot" } else {
                word(bytes@, 16) > 3 && message == "Invalid snapshot affinity"
            });
        },
    }
}
}
