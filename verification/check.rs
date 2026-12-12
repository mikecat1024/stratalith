// Attribute macros on loops are used only in this verification crate.
#![feature(proc_macro_hygiene)]
use arena::{Document, NodeId};
use kind::{BlockKind, InlineKind, NodeKind};
use remap::{Affinity, BlockPosition};
use vstd::prelude::*;

use position::PositionError;

#[path = "../crates/stratalith-core/src/document/arena.rs"]
mod arena;
#[path = "../crates/stratalith-wasm/src/binary.rs"]
mod binary;
#[path = "../crates/stratalith-core/src/coordinates.rs"]
mod coordinates;
#[path = "../crates/stratalith-markdown/src/parser/inlines/delimiters.rs"]
mod delimiters;
#[path = "../crates/stratalith-markdown/src/serialize/fence.rs"]
mod fence;
#[path = "../crates/stratalith-core/src/history.rs"]
mod history;
#[path = "../crates/stratalith-core/src/document/insert.rs"]
mod insert;
#[path = "../crates/stratalith-core/src/kind.rs"]
mod kind;
#[path = "../crates/stratalith-markdown/src/parser/blocks/markers.rs"]
mod markers;
#[path = "../crates/stratalith-wasm/src/patch.rs"]
mod patch;
#[path = "../crates/stratalith-core/src/position.rs"]
mod position;
#[path = "../crates/stratalith-core/src/remap.rs"]
mod remap;
#[path = "../crates/stratalith-core/src/document/remove.rs"]
mod remove;
#[path = "../crates/stratalith-core/src/document/resolve.rs"]
mod resolve;
#[path = "../crates/stratalith-core/src/selection.rs"]
mod selection;
#[path = "../crates/stratalith-wasm/src/utf16.rs"]
mod utf16;
mod trace;

verus! {
// Exercise the actual functions compositionally for arbitrary block lengths.
fn round_trips(p: usize, size: usize, at: usize, len: usize, downstream: bool)
    requires p <= size, at <= size, size + len <= usize::MAX,
{
    let after = coordinates::insert(p, at, len, downstream);
    assert(after <= size + len);
    let restored = coordinates::delete(after, at, at + len);
    assert(restored == p);

    let (right, offset) = coordinates::split(p, at, downstream);
    if right {
        assert(offset <= size - at);
        let joined = coordinates::join(offset, at);
        assert(joined == p);
    } else {
        assert(offset <= at && offset == p);
    }
}
}

#[path = "../crates/stratalith-markdown/src/parser/normalize.rs"]
mod normalize;

verus! {
// For any scalar boundary, the production editor offset and the WASM
// conversion agree on the exact number of UTF-16 code units.
fn unicode_round_trip(text: &str, n: usize) -> (r: usize)
    requires n <= text@.len(), 2 * vstd::utf8::encode_utf8(text@).len() <= usize::MAX,
    ensures r == utf16::utf16_len(text@.take(n as int)),
{
    let end = coordinates::byte_offset(text, n);
    let bytes = text.as_bytes();
    proof {
        vstd::utf8::encode_utf8_valid_utf8(text@);
        if end < bytes.len() {
            vstd::utf8::is_char_boundary_iff_not_is_continuation_byte(bytes@, end as int);
        }
        utf16::prefix_count(text@, n as int);
    }
    utf16::round_trip(bytes, end)
}
}

#[path = "../crates/stratalith-markdown/src/parser/blocks/columns.rs"]
mod columns;
