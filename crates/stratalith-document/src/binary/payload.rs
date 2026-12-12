use super::Reader;
use crate::{HeadingLevel, ListKind, NodeKind, kind};
#[cfg(verus_keep_ghost)]
use crate::{field::word, layout, reader};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub type Value = Option<Seq<char>>;

pub open spec fn text(s: Seq<u8>) -> bool {
    exists|t: Seq<char>, rest: Seq<u8>| #[trigger] reader::starts(s, Some(t), rest)
}

pub open spec fn pair(s: Seq<u8>, a: Value, b: Value, rest: Seq<u8>) -> bool {
    &&& reader::starts(s, a, reader::encoded(b) + rest)
    &&& reader::fits(b)
}

pub open spec fn code_fields(s: Seq<u8>) -> bool {
    exists|a: Value, b: Seq<char>, tail: Seq<u8>| #[trigger] pair(s, a, Some(b), tail)
}

pub open spec fn destination(s: Seq<u8>) -> bool {
    exists|a: Seq<char>, b: Value, tail: Seq<u8>| #[trigger] pair(s, Some(a), b, tail)
}

// Only fields belonging to the leading tag constrain the input. The suffix
// may hold a child count, more nodes or unrelated protocol data.
pub open spec fn possible(s: Seq<u8>) -> bool {
    let body = s.skip(1);
    &&& s.len() > 0
    &&& match s[0] {
        2 => body.len() > 0 && body[0] < 2,
        3 => body.len() >= 5 && body[4] < 2,
        7 => body.len() > 0 && body[0] <= 5,
        6 | 9 | 10 | 13 => text(body),
        8 => code_fields(body),
        16 | 17 => destination(body),
        tag => tag <= 17,
    }
}

proof fn one(s: Seq<u8>, v: Seq<char>, tail: Seq<u8>)
    requires reader::fits(Some(v)), s == reader::encoded(Some(v)) + tail,
    ensures text(s),
{
    assert(reader::starts(s, Some(v), tail));
}

proof fn target(s: Seq<u8>, a: Seq<char>, b: Value, tail: Seq<u8>)
    requires reader::fits(Some(a)), reader::fits(b),
        s == reader::encoded(Some(a)) + reader::encoded(b) + tail,
    ensures destination(s),
{
    assert(s =~= reader::encoded(Some(a)) + (reader::encoded(b) + tail));
    assert(pair(s, Some(a), b, tail));
}

#[verifier::rlimit(30)]
pub(super) proof fn encodable(k: NodeKind, tail: Seq<u8>)
    requires layout::fits(k),
    ensures possible(layout::bytes(k) + tail), layout::bytes(k).len() > 0,
{
    hide(reader::encoded);
    hide(reader::fits);
    let s = layout::bytes(k) + tail;
    crate::payload_injective::head(k);
    assert(s[0] == crate::payload_injective::tag(k));
    let body = s.skip(1);
    match k {
        NodeKind::BlockHtml(html) => {
            assert(body =~= reader::encoded(Some(html.0@)) + tail);
            one(body, html.0@, tail);
        },
        NodeKind::Text(t) => {
            assert(body =~= reader::encoded(Some(t.0@)) + tail);
            one(body, t.0@, tail);
        },
        NodeKind::Code(t) => {
            assert(body =~= reader::encoded(Some(t.0@)) + tail);
            one(body, t.0@, tail);
        },
        NodeKind::InlineHtml(html) => {
            assert(body =~= reader::encoded(Some(html.0@)) + tail);
            one(body, html.0@, tail);
        },
        NodeKind::CodeBlock(block) => {
            let language = layout::optional(block.language);
            assert(body =~= reader::encoded(language) + (reader::encoded(Some(block.code@)) + tail));
            assert(pair(body, language, Some(block.code@), tail));
        },
        NodeKind::Link(link) => {
            let title = layout::optional(link.title);
            assert(body =~= reader::encoded(Some(link.url@)) + reader::encoded(title) + tail);
            target(body, link.url@, title, tail);
        },
        NodeKind::Image(image) => {
            let title = layout::optional(image.title);
            assert(body =~= reader::encoded(Some(image.url@)) + reader::encoded(title) + tail);
            target(body, image.url@, title, tail);
        },
        NodeKind::List(list) => { match list.kind {
            ListKind::Bullet => { assert(body[0] == layout::flag(list.tight)); },
            ListKind::Ordered { .. } => { assert(body[4] == layout::flag(list.tight)); },
        } },
        _ => {},
    }
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) const INVALID_DOCUMENT: &str = "Invalid editable document";

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> reader::starts(old(reader).bytes(), layout::optional(r.unwrap()), final(reader).bytes()),
        forall|value: Option<Seq<char>>, tail: Seq<u8>|
            #[trigger] reader::starts(old(reader).bytes(), value, tail) ==>
                r.is_ok() && layout::optional(r.unwrap()) == value && final(reader).bytes() == tail,
))]
fn read_optional_string(reader: &mut Reader<'_>) -> Result<Option<String>, &'static str> {
    match reader.read_optional_str() {
        Ok(Some(s)) => Ok(Some(s.to_owned())),
        Ok(None) => Ok(None),
        Err(_) => Err(INVALID_DOCUMENT),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures text(old(reader).bytes()) ==> r.is_ok(),
        r.is_ok() ==> reader::starts(old(reader).bytes(), Some(r.unwrap()@), final(reader).bytes()),
        forall|value: Seq<char>, tail: Seq<u8>|
            #[trigger] reader::starts(old(reader).bytes(), Some(value), tail) ==>
                r.is_ok() && r.unwrap()@ == value && final(reader).bytes() == tail,
))]
fn read_string(reader: &mut Reader<'_>) -> Result<String, &'static str> {
    let value = read_optional_string(reader);
    #[cfg(verus_keep_ghost)]
    proof! {
        let s = old(reader).bytes();
        if text(s) {
            let (t, tail) = choose|t: Seq<char>, tail: Seq<u8>| #[trigger] reader::starts(s, Some(t), tail);
            assert(value.is_ok() && value.unwrap().is_some());
        }
    }
    match value? {
        Some(s) => Ok(s),
        None => Err(INVALID_DOCUMENT),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() == (old(reader).bytes().len() > 0 && old(reader).bytes()[0] < 6),
        r.is_ok() ==> old(reader).bytes() == seq![layout::level(r.unwrap())] + final(reader).bytes(),
))]
fn read_level(reader: &mut Reader<'_>) -> Result<HeadingLevel, &'static str> {
    let level = match reader.read_u8() {
        Some(0) => HeadingLevel::H1,
        Some(1) => HeadingLevel::H2,
        Some(2) => HeadingLevel::H3,
        Some(3) => HeadingLevel::H4,
        Some(4) => HeadingLevel::H5,
        Some(5) => HeadingLevel::H6,
        _ => return Err(INVALID_DOCUMENT),
    };
    #[cfg(verus_keep_ghost)]
    proof! { assert(old(reader).bytes() =~= seq![layout::level(level)] + reader.bytes()); }
    Ok(level)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() == (old(reader).bytes().len() > 0 && old(reader).bytes()[0] <= 1),
        r.is_ok() ==> old(reader).bytes() == seq![layout::flag(r.unwrap())] + final(reader).bytes(),
))]
fn read_flag(reader: &mut Reader<'_>) -> Result<bool, &'static str> {
    let tight = match reader.read_u8() {
        Some(0) => false,
        Some(1) => true,
        _ => return Err(INVALID_DOCUMENT),
    };
    #[cfg(verus_keep_ghost)]
    proof! { assert(old(reader).bytes() =~= seq![layout::flag(tight)] + reader.bytes()); }
    Ok(tight)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() == (old(reader).bytes().len() >= 4),
        r.is_ok() ==> old(reader).bytes() == word(r.unwrap()) + final(reader).bytes()
            && final(reader).bytes() == old(reader).bytes().skip(4),
))]
pub(super) fn read_count(reader: &mut Reader<'_>) -> Result<u32, &'static str> {
    let Some(n) = reader.read_u32_le() else { return Err(INVALID_DOCUMENT) };
    Ok(n)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures code_fields(old(reader).bytes()) ==> r.is_ok(),
        r.is_ok() ==> {
            let block = r.unwrap();
            let language = layout::optional(block.language);
            &&& reader::fits(language) && reader::fits(Some(block.code@))
            &&& old(reader).bytes() == reader::encoded(language) + reader::encoded(Some(block.code@)) + final(reader).bytes()
        },
))]
fn read_code(reader: &mut Reader<'_>) -> Result<kind::CodeBlock, &'static str> {
    let language = read_optional_string(reader);
    #[cfg(verus_keep_ghost)]
    proof! {
        let s = old(reader).bytes();
        if code_fields(s) {
            let (a, b, tail) = choose|a: Value, b: Seq<char>, tail: Seq<u8>|
                #[trigger] pair(s, a, Some(b), tail);
            assert(reader::starts(s, a, reader::encoded(Some(b)) + tail));
            assert(language.is_ok());
            assert(reader::starts(reader.bytes(), Some(b), tail));
            assert(text(reader.bytes()));
        }
    }
    let language = language?;
    let code = read_string(reader)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(old(reader).bytes() =~= reader::encoded(layout::optional(language))
            + reader::encoded(Some(code@)) + reader.bytes());
    }
    Ok(kind::CodeBlock { language, code })
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures destination(old(reader).bytes()) ==> r.is_ok(),
        r.is_ok() ==> {
            let (url, title) = r.unwrap();
            &&& reader::fits(Some(url@)) && reader::fits(layout::optional(title))
            &&& old(reader).bytes() == reader::encoded(Some(url@)) + reader::encoded(layout::optional(title)) + final(reader).bytes()
        },
))]
fn read_target(reader: &mut Reader<'_>) -> Result<(String, Option<String>), &'static str> {
    let url = read_string(reader);
    #[cfg(verus_keep_ghost)]
    proof! {
        let s = old(reader).bytes();
        if destination(s) {
            let (a, b, tail) = choose|a: Seq<char>, b: Value, tail: Seq<u8>|
                #[trigger] pair(s, Some(a), b, tail);
            assert(reader::starts(s, Some(a), reader::encoded(b) + tail));
            assert(url.is_ok());
        }
    }
    let url = url?;
    let title = read_optional_string(reader);
    #[cfg(verus_keep_ghost)]
    proof! {
        let s = old(reader).bytes();
        if destination(s) {
            let (a, b, tail) = choose|a: Seq<char>, b: Value, tail: Seq<u8>|
                #[trigger] pair(s, Some(a), b, tail);
            assert(reader::starts(s, Some(a), reader::encoded(b) + tail));
            assert(reader::starts(reader::encoded(b) + tail, b, tail));
            assert(title.is_ok());
        }
    }
    let title = title?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(old(reader).bytes() =~= reader::encoded(Some(url@))
            + reader::encoded(layout::optional(title)) + reader.bytes());
    }
    Ok((url, title))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() == (tag == 0 || tag == 1 || tag == 4 || tag == 5
        || tag == 11 || tag == 12 || tag == 14 || tag == 15),
        r.is_ok() ==> layout::fits(r.unwrap()) && layout::bytes(r.unwrap()) == seq![tag],
))]
fn unit(tag: u8) -> Result<NodeKind, &'static str> {
    Ok(match tag {
        0 => NodeKind::Paragraph(kind::Paragraph),
        1 => NodeKind::BlockQuote(kind::BlockQuote),
        4 => NodeKind::ListItem(kind::ListItem),
        5 => NodeKind::ThematicBreak(kind::ThematicBreak),
        11 => NodeKind::SoftBreak(kind::SoftBreak),
        12 => NodeKind::HardBreak(kind::HardBreak),
        14 => NodeKind::Strong(kind::Strong),
        15 => NodeKind::Emphasis(kind::Emphasis),
        _ => return Err(INVALID_DOCUMENT),
    })
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires tag == 2 || tag == 3,
    ensures possible(seq![tag] + old(reader).bytes()) ==> r.is_ok(),
        r.is_ok() ==> layout::fits(r.unwrap())
            && seq![tag] + old(reader).bytes() == layout::bytes(r.unwrap()) + final(reader).bytes(),
))]
fn read_list(reader: &mut Reader<'_>, tag: u8) -> Result<NodeKind, &'static str> {
    #[cfg(verus_keep_ghost)]
    proof! { assert((seq![tag] + reader.bytes()).skip(1) =~= reader.bytes()); }
    let kind = if tag == 2 {
        ListKind::Bullet
    } else {
        ListKind::Ordered { start: read_count(reader)? }
    };
    let tight = read_flag(reader)?;
    let node = NodeKind::List(kind::List { kind, tight });
    #[cfg(verus_keep_ghost)]
    proof! { assert(seq![tag] + old(reader).bytes() =~= layout::bytes(node) + reader.bytes()); }
    Ok(node)
}

/// Read one kind, including all its attributes. Child counts follow the payload.
///
/// ```
/// use stratalith_document::kind;
/// use stratalith_codec::Reader;
/// use stratalith_document::binary::read_kind;
/// use stratalith_document::NodeKind;
/// let mut input = Reader::new(&[0]);
///
/// let kind = read_kind(&mut input)?;
///
/// assert_eq!(kind, NodeKind::from(kind::Paragraph));
/// # Ok::<(), &'static str>(())
/// ```
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures possible(old(reader).bytes()) ==> r.is_ok(),
        r.is_ok() ==> layout::fits(r.unwrap())
        && old(reader).bytes() == layout::bytes(r.unwrap()) + final(reader).bytes(),
))]
pub fn read_kind(reader: &mut Reader<'_>) -> Result<NodeKind, &'static str> {
    let Some(tag) = reader.read_u8() else { return Err(INVALID_DOCUMENT) };
    #[cfg(verus_keep_ghost)]
    proof! { assert(old(reader).bytes() =~= seq![tag] + reader.bytes()); }
    let kind = match tag {
        2 | 3 => return read_list(reader, tag),
        6 | 9 | 10 | 13 => {
            let value = read_string(reader)?;
            match tag {
                6 => NodeKind::BlockHtml(kind::BlockHtml(value)),
                9 => NodeKind::Text(kind::Text(value)),
                10 => NodeKind::Code(kind::Code(value)),
                _ => NodeKind::InlineHtml(kind::InlineHtml(value)),
            }
        }
        7 => NodeKind::Heading(kind::Heading { level: read_level(reader)? }),
        8 => NodeKind::CodeBlock(read_code(reader)?),
        16 | 17 => {
            let (url, title) = read_target(reader)?;
            if tag == 16 {
                NodeKind::Link(kind::Link { url, title })
            } else {
                NodeKind::Image(kind::Image { url, title })
            }
        }
        _ => return unit(tag),
    };
    #[cfg(verus_keep_ghost)]
    proof! { assert(old(reader).bytes() =~= layout::bytes(kind) + reader.bytes()); }
    Ok(kind)
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn record(k: NodeKind, n: u32, tail: Seq<u8>) -> Seq<u8> {
    layout::bytes(k) + word(n) + tail
}

pub(super) open spec fn complete(raw: Seq<u8>) -> bool {
    exists|k: NodeKind, n: u32, s: Seq<u8>| layout::fits(k) && raw == #[trigger] record(k, n, s)
}

pub(super) open spec fn decoded(raw: Seq<u8>, r: Option<(Reader, NodeKind, u32)>) -> bool {
    match r {
        None => !complete(raw),
        Some((rest, kind, count)) => {
            &&& layout::fits(kind)
            &&& raw == record(kind, count, rest.bytes())
            &&& raw.len() >= rest.bytes().len() + 5
        },
    }
}

// Invalid tags, broken fields and absent child counts cannot start a record.
proof fn incomplete(raw: Seq<u8>, read: Result<NodeKind, &'static str>, rest: Seq<u8>)
    requires
        possible(raw) ==> read.is_ok(),
        read.is_ok() ==> layout::fits(read.unwrap())
            && raw == layout::bytes(read.unwrap()) + rest && rest.len() < 4,
    ensures !complete(raw),
{
    hide(reader::encoded);
    hide(reader::fits);
    if complete(raw) {
        let (k, n, s) = choose|k: NodeKind, n: u32, s: Seq<u8>|
            layout::fits(k) && raw == #[trigger] record(k, n, s);
        assert(raw =~= layout::bytes(k) + (word(n) + s));
        encodable(k, word(n) + s);
        crate::payload_injective::unique(k, word(n) + s, read.unwrap(), rest);
    }
}

pub(super) proof fn recover(
    raw: Seq<u8>, k: NodeKind, n: u32, tail: Seq<u8>, r: Option<(Reader, NodeKind, u32)>,
)
    requires layout::fits(k), raw == record(k, n, tail), decoded(raw, r),
    ensures r.is_some(), crate::payload_injective::same(k, r.unwrap().1),
        r.unwrap().0.bytes() == tail, r.unwrap().2 == n,
{
    hide(reader::encoded);
    hide(reader::fits);
    assert(complete(raw));
    let (rest, actual, count) = r.unwrap();
    assert(raw =~= layout::bytes(k) + (word(n) + tail));
    assert(raw =~= layout::bytes(actual) + (word(count) + rest.bytes()));
    crate::payload_injective::unique(k, word(n) + tail, actual, word(count) + rest.bytes());
    assert((word(n) + tail).take(4) =~= word(n));
    assert((word(count) + rest.bytes()).take(4) =~= word(count));
    crate::payload_injective::number(n, count);
    assert((word(n) + tail).skip(4) =~= tail);
    assert((word(count) + rest.bytes()).skip(4) =~= rest.bytes());
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures decoded(reader.bytes(), r),
))]
pub(super) fn read_node(mut reader: Reader<'_>) -> Option<(Reader<'_>, NodeKind, u32)> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost raw = reader.bytes(); }
    let read = read_kind(&mut reader);
    let Ok(kind) = read else {
        #[cfg(verus_keep_ghost)]
        proof! { incomplete(raw, read, reader.bytes()); }
        return None;
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost rest = reader.bytes(); }
    let Ok(count) = read_count(&mut reader) else {
        #[cfg(verus_keep_ghost)]
        proof! { incomplete(raw, read, rest); }
        return None;
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::payload_injective::head(kind);
        assert(raw =~= record(kind, count, reader.bytes()));
    }
    Some((reader, kind, count))
}
