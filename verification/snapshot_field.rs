use crate::field::{payload, word, Writer};
use crate::reader::Reader;
use vstd::prelude::*;

verus! {
// Check the emitted bytes against the production reader, including the
// distinction between an absent field and a present empty string.
fn read_back(out: &mut Writer, value: Option<&str>)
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
    let mut reader = Reader(field);
    let tag = reader.read_word().unwrap();
    proof {
        let body = payload(value);
        let expected = if value.is_some() { body.len() as u32 } else { u32::MAX };
        assert(field@ =~= word(expected) + body);
        assert(tag == expected);
        assert((tag == u32::MAX) == value.is_none());
        assert(reader.0@ =~= body);
    }
    if tag != u32::MAX {
        let bytes = reader.read_bytes(tag as usize).unwrap();
        assert(bytes@ =~= vstd::utf8::encode_utf8(value.unwrap()@));
    }
    assert(reader.0@.len() == 0);
}
}
