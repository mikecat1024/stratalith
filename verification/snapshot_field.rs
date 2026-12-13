use crate::field::Writer;
use crate::reader::{Reader, encoded, starts, view};
use vstd::prelude::*;

verus! {
// Existing bytes survive a failed write. Every field that does fit can
// be read back before an arbitrary suffix, including None and Some("").
fn read_back(out: &mut Writer, value: Option<&str>, tail: &[u8])
    ensures old(out).bytes().len() <= final(out).bytes().len(),
{
    proof { out.expose(); }
    let start = out.0.len();
    if out.try_write_optional_str(value).is_err() {
        assert(out.bytes() == old(out).bytes());
        return;
    }
    proof { out.expose(); }
    let field = out.0.as_slice().split_at(start).1;
    let mut bytes = Vec::new();
    bytes.extend_from_slice(field);
    bytes.extend_from_slice(tail);
    let mut reader = Reader::new(&bytes);
    proof {
        assert(field@ =~= encoded(view(value)));
        assert(crate::reader::fits(view(value)));
        assert(reader.bytes() == field@ + tail@);
        assert(starts(reader.bytes(), view(value), tail@));
    }
    let actual = reader.read_optional_str().unwrap();
    assert(view(actual) == view(value));
    assert(reader.bytes() == tail@);
}
}
