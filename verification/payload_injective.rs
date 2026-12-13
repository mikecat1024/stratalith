use crate::field::word;
use crate::layout::{bytes, fits, optional};
use crate::reader::{self, encoded};
use crate::{ListKind, NodeKind};
use vstd::{prelude::*, utf8::{encode_utf8, encode_utf8_decode_utf8}};

verus! {
// Compare stored text as scalar sequences, independently of any string allocation.
pub(crate) open spec fn same(a: NodeKind, b: NodeKind) -> bool {
    match (a, b) {
        (NodeKind::BlockHtml(x), NodeKind::BlockHtml(y)) => x.0@ == y.0@,
        (NodeKind::CodeBlock(x), NodeKind::CodeBlock(y)) =>
            optional(x.language) == optional(y.language) && x.code@ == y.code@,
        (NodeKind::Text(x), NodeKind::Text(y)) => x.0@ == y.0@,
        (NodeKind::Code(x), NodeKind::Code(y)) => x.0@ == y.0@,
        (NodeKind::InlineHtml(x), NodeKind::InlineHtml(y)) => x.0@ == y.0@,
        (NodeKind::Link(x), NodeKind::Link(y)) =>
            x.url@ == y.url@ && optional(x.title) == optional(y.title),
        (NodeKind::Image(x), NodeKind::Image(y)) =>
            x.url@ == y.url@ && optional(x.title) == optional(y.title),
        _ => a == b,
    }
}

proof fn split(a: Seq<u8>, sa: Seq<u8>, b: Seq<u8>, sb: Seq<u8>)
    requires a + sa == b + sb, a.len() == b.len(),
    ensures a == b, sa == sb,
{
    assert((a + sa).take(a.len() as int) =~= a);
    assert((b + sb).take(b.len() as int) =~= b);
    assert((a + sa).skip(a.len() as int) =~= sa);
    assert((b + sb).skip(b.len() as int) =~= sb);
}

pub(crate) proof fn number(a: u32, b: u32)
    requires word(a) == word(b),
    ensures a == b,
{
    assert(word(a)[0] == word(b)[0]);
    assert(word(a)[1] == word(b)[1]);
    assert(word(a)[2] == word(b)[2]);
    assert(word(a)[3] == word(b)[3]);
}

type Text = Option<Seq<char>>;

pub(crate) proof fn field(a: Text, sa: Seq<u8>, b: Text, sb: Seq<u8>)
    requires reader::fits(a), reader::fits(b), encoded(a) + sa == encoded(b) + sb,
    ensures a == b, sa == sb,
{
    let x = if a.is_some() { encode_utf8(a.unwrap()) } else { Seq::empty() };
    let y = if b.is_some() { encode_utf8(b.unwrap()) } else { Seq::empty() };
    let n = if a.is_some() { x.len() as u32 } else { u32::MAX };
    let m = if b.is_some() { y.len() as u32 } else { u32::MAX };
    assert(word(n) + (x + sa) =~= encoded(a) + sa);
    assert(word(m) + (y + sb) =~= encoded(b) + sb);
    split(word(n), x + sa, word(m), y + sb);
    number(n, m);
    split(x, sa, y, sb);
    if a.is_some() {
        assert(b.is_some());
        encode_utf8_decode_utf8(a.unwrap());
        encode_utf8_decode_utf8(b.unwrap());
    }
}

proof fn associate(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    ensures (a + b) + c == a + (b + c),
{
    assert((a + b) + c =~= a + (b + c));
}

proof fn one_field(tag: u8, a: Text, sa: Seq<u8>, b: Text, sb: Seq<u8>)
    requires reader::fits(a), reader::fits(b),
        seq![tag] + encoded(a) + sa == seq![tag] + encoded(b) + sb,
    ensures a == b, sa == sb,
{
    hide(encoded);
    associate(seq![tag], encoded(a), sa);
    associate(seq![tag], encoded(b), sb);
    split(seq![tag], encoded(a) + sa, seq![tag], encoded(b) + sb);
    field(a, sa, b, sb);
}

proof fn two_fields(tag: u8, a: Text, x: Text, sa: Seq<u8>, b: Text, y: Text, sb: Seq<u8>)
    requires reader::fits(a), reader::fits(b), reader::fits(x), reader::fits(y),
        seq![tag] + encoded(a) + encoded(x) + sa == seq![tag] + encoded(b) + encoded(y) + sb,
    ensures a == b, x == y, sa == sb,
{
    hide(encoded);
    associate(seq![tag] + encoded(a), encoded(x), sa);
    associate(seq![tag] + encoded(b), encoded(y), sb);
    one_field(tag, a, encoded(x) + sa, b, encoded(y) + sb);
    field(x, sa, y, sb);
}

pub(crate) open spec fn tag(k: NodeKind) -> u8 {
    match k {
        NodeKind::Paragraph(_) => 0,
        NodeKind::BlockQuote(_) => 1,
        NodeKind::List(list) => if list.kind is Bullet { 2 } else { 3 },
        NodeKind::ListItem(_) => 4,
        NodeKind::ThematicBreak(_) => 5,
        NodeKind::BlockHtml(_) => 6,
        NodeKind::Heading(_) => 7,
        NodeKind::CodeBlock(_) => 8,
        NodeKind::Text(_) => 9,
        NodeKind::Code(_) => 10,
        NodeKind::SoftBreak(_) => 11,
        NodeKind::HardBreak(_) => 12,
        NodeKind::InlineHtml(_) => 13,
        NodeKind::Strong(_) => 14,
        NodeKind::Emphasis(_) => 15,
        NodeKind::Link(_) => 16,
        NodeKind::Image(_) => 17,
    }
}

pub(crate) proof fn head(k: NodeKind)
    ensures bytes(k).len() > 0, bytes(k)[0] == tag(k),
{
    hide(encoded);
}

// A stream with a valid node prefix determines both its payload and the
// exact remaining byte sequence, even when more records follow.
pub(crate) proof fn unique(a: NodeKind, sa: Seq<u8>, b: NodeKind, sb: Seq<u8>)
    requires fits(a), fits(b), bytes(a) + sa == bytes(b) + sb,
    ensures sa == sb, same(a, b),
{
    hide(encoded);
    hide(reader::fits);
    head(a);
    head(b);
    let s = bytes(a) + sa;
    assert(s[0] == bytes(a)[0] && s[0] == bytes(b)[0]);
    assert(tag(a) == tag(b));
    match (a, b) {
        (NodeKind::BlockHtml(x), NodeKind::BlockHtml(y)) =>
            one_field(6, Some(x.0@), sa, Some(y.0@), sb),
        (NodeKind::CodeBlock(x), NodeKind::CodeBlock(y)) =>
            two_fields(8, optional(x.language), Some(x.code@), sa, optional(y.language), Some(y.code@), sb),
        (NodeKind::Text(x), NodeKind::Text(y)) =>
            one_field(9, Some(x.0@), sa, Some(y.0@), sb),
        (NodeKind::Code(x), NodeKind::Code(y)) =>
            one_field(10, Some(x.0@), sa, Some(y.0@), sb),
        (NodeKind::InlineHtml(x), NodeKind::InlineHtml(y)) =>
            one_field(13, Some(x.0@), sa, Some(y.0@), sb),
        (NodeKind::Link(x), NodeKind::Link(y)) =>
            two_fields(16, Some(x.url@), optional(x.title), sa, Some(y.url@), optional(y.title), sb),
        (NodeKind::Image(x), NodeKind::Image(y)) =>
            two_fields(17, Some(x.url@), optional(x.title), sa, Some(y.url@), optional(y.title), sb),
        (NodeKind::List(x), NodeKind::List(y)) => {
            match (x.kind, y.kind) {
                (ListKind::Bullet, ListKind::Bullet) => { assert(s[1] == crate::layout::flag(x.tight)); },
                (ListKind::Ordered { start: n }, ListKind::Ordered { start: m }) => {
                    assert(word(n) =~= s.subrange(1, 5));
                    assert(word(m) =~= s.subrange(1, 5));
                    number(n, m);
                    assert(s[5] == crate::layout::flag(x.tight));
                },
                _ => assert(tag(a) != tag(b)),
            }
            assert(a == b);
        },
        (NodeKind::Heading(x), NodeKind::Heading(y)) => {
            assert(s[1] == crate::layout::level(x.level));
            assert(a == b);
        },
        _ => assert(a == b),
    }
    if a == b {
        split(bytes(a), sa, bytes(b), sb);
    }
}
}
