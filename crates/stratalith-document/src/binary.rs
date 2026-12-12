//! Use [`encode`] and [`decode`] to store or transfer a complete document.
//! For a collaboration operation that already specifies where a node belongs,
//! use [`write_kind`] and [`read_kind`] for just its kind and attributes.

mod shape;

use crate::{document::tree::empty, kind};
use crate::{Document, HeadingLevel, ListKind, NodeKind};
use stratalith_codec::{Reader, Writer};

// Each sibling list starts with its length. A node consists of its tag,
// tag-specific fields, and its children. Counts and string lengths are little
// endian u32, strings are UTF-8, and u32::MAX denotes an absent optional string.
const LEVELS: [HeadingLevel; 6] = [
    HeadingLevel::H1,
    HeadingLevel::H2,
    HeadingLevel::H3,
    HeadingLevel::H4,
    HeadingLevel::H5,
    HeadingLevel::H6,
];

/// Save a tree so it can be reopened with [`decode`]. The bytes preserve
/// node attributes and child order. Node IDs and the editor selection are local state.
/// Returns an error if a field, node count or output buffer exceeds its limit.
///
/// ```
/// use stratalith_document::{builder, binary};
/// let doc=builder::document([builder::paragraph([builder::text("猫")])])?;
///
/// let bytes=binary::encode(&doc)?;
///
/// let expected = [1,0,0,0, 0, 1,0,0,0, 9, 3,0,0,0, 0xe7,0x8c,0xab, 0,0,0,0];
/// assert_eq!(bytes, expected);
/// assert_eq!(binary::decode(&bytes)?.walk().count(),2);
/// # Ok::<(),Box<dyn std::error::Error>>(())
/// ```
pub fn encode(document: &Document) -> Result<Vec<u8>, String> {
    encode_with_prefix(document, &[])
}

/// Write a draft header and the tree into a single buffer. The bytes after
/// the prefix have the same format and limits as [`encode`].
///
/// ```
/// use stratalith_document::{binary, Document};
/// let bytes = binary::encode_with_prefix(&Document::new(), b"draft")?;
/// assert_eq!(&bytes[..5], b"draft");
/// assert!(binary::decode(&bytes[5..])?.blocks().is_empty());
/// # Ok::<(), String>(())
/// ```
pub fn encode_with_prefix(document: &Document, prefix: &[u8]) -> Result<Vec<u8>, String> {
    let mut output = Writer::default();
    output.try_reserve(prefix.len())?;
    output.write_bytes(prefix);
    write_count(&mut output, document.blocks().len())?;
    for (index, node) in document.walk().enumerate() {
        if index >= u32::MAX as usize {
            return Err("Too many document nodes".into());
        }
        try_write_kind(&mut output, node.kind())?;
        write_count(&mut output, node.children().len())?;
    }
    Ok(output.into_bytes())
}

fn write_count(writer: &mut Writer, count: usize) -> Result<(), &'static str> {
    let count = u32::try_from(count).map_err(|_| "Too many document children")?;
    writer.try_reserve(4)?;
    writer.write_u32_le(count);
    Ok(())
}

/// Append a single node kind to a collaboration operation.
///
/// # Panics
///
/// Panics if a field cannot fit the operation format or the buffer cannot
/// grow. Use [`encode`] for fallible document storage.
///
/// ```
/// use stratalith_document::kind;
/// use stratalith_codec::Writer;
/// use stratalith_document::binary::write_kind;
/// use stratalith_document::NodeKind;
/// let mut out = Writer::default();
///
/// write_kind(&mut out, &NodeKind::from(kind::Paragraph));
///
/// assert_eq!(out.into_bytes(), [0]);
/// ```
pub fn write_kind(writer: &mut Writer, kind: &NodeKind) {
    try_write_kind(writer, kind).expect("operation payload must fit the wire format");
}

fn try_write_kind(writer: &mut Writer, kind: &NodeKind) -> Result<(), &'static str> {
    // The largest fixed part is an ordered list tag, start and tight flag.
    writer.try_reserve(6)?;
    let tag = match kind {
        NodeKind::Paragraph(_) => 0,
        NodeKind::BlockQuote(_) => 1,
        NodeKind::List(kind::List {
            kind: ListKind::Bullet,
            ..
        }) => 2,
        NodeKind::List(kind::List {
            kind: ListKind::Ordered { .. },
            ..
        }) => 3,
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
    };
    writer.write_u8(tag);
    match kind {
        NodeKind::List(kind::List { kind, tight }) => {
            if let ListKind::Ordered { start } = kind {
                writer.write_u32_le(*start);
            }
            writer.write_u8(u8::from(*tight));
        }
        NodeKind::Heading(kind::Heading { level }) => {
            let index = LEVELS
                .iter()
                .position(|item| item == level)
                .ok_or(INVALID_DOCUMENT)?;
            writer.write_u8(index as u8);
        }
        NodeKind::CodeBlock(kind::CodeBlock { language, code }) => {
            writer.try_write_optional_str(language.as_deref())?;
            writer.try_write_optional_str(Some(code))?;
        }
        NodeKind::BlockHtml(kind::BlockHtml(value))
        | NodeKind::Text(kind::Text(value))
        | NodeKind::Code(kind::Code(value))
        | NodeKind::InlineHtml(kind::InlineHtml(value)) => {
            writer.try_write_optional_str(Some(value))?;
        }
        NodeKind::Link(kind::Link { url, title }) | NodeKind::Image(kind::Image { url, title }) => {
            writer.try_write_optional_str(Some(url))?;
            writer.try_write_optional_str(title.as_deref())?;
        }
        _ => {}
    }
    Ok(())
}

/// Rejects malformed node payloads and illegal tree relationships.
///
/// ```
/// use stratalith_document::binary;
///
/// let result=binary::decode(&[0xff]);
///
/// assert!(result.is_err());
/// ```
pub fn decode(input: &[u8]) -> Result<Document, String> {
    let mut reader = Reader::new(input);
    let roots = reader.read_u32_le().ok_or(INVALID_DOCUMENT)?;
    // Every node needs at least a tag and a child count. Replica seed IDs
    // also require that the total number of nodes fits in one u32.
    let budget = u32::try_from(reader.remaining() / 5).unwrap_or(u32::MAX);
    let (reader, document) = shape::read(reader, roots, budget, read_node)
        .map_err(|error| match error {
            crate::DocumentError::ExpectedRootBlock => INVALID_DOCUMENT.to_owned(),
            _ => error.to_string(),
        })?
        .ok_or(INVALID_DOCUMENT)?;
    if reader.remaining() != 0 {
        return Err(INVALID_DOCUMENT.into());
    }
    Ok(document)
}

const INVALID_DOCUMENT: &str = "Invalid editable document";

fn read_optional_string(reader: &mut Reader<'_>) -> Result<Option<String>, &'static str> {
    Ok(reader
        .read_optional_str()
        .map_err(|_| INVALID_DOCUMENT)?
        .map(str::to_owned))
}

fn read_string(reader: &mut Reader<'_>) -> Result<String, &'static str> {
    read_optional_string(reader)?.ok_or(INVALID_DOCUMENT)
}

fn read_node(mut reader: Reader<'_>) -> Option<(Reader<'_>, NodeKind, u32)> {
    let kind = read_kind(&mut reader).ok()?;
    let count = reader.read_u32_le()?;
    Some((reader, kind, count))
}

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
pub fn read_kind(reader: &mut Reader<'_>) -> Result<NodeKind, &'static str> {
    let tag = reader.read_u8().ok_or(INVALID_DOCUMENT)?;
    Ok(match tag {
        0 => kind::Paragraph.into(),
        1 => kind::BlockQuote.into(),
        2 | 3 => kind::List {
            kind: if tag == 2 {
                ListKind::Bullet
            } else {
                ListKind::Ordered {
                    start: reader.read_u32_le().ok_or(INVALID_DOCUMENT)?,
                }
            },
            tight: match reader.read_u8() {
                Some(0) => false,
                Some(1) => true,
                _ => return Err(INVALID_DOCUMENT),
            },
        }
        .into(),
        4 => kind::ListItem.into(),
        5 => kind::ThematicBreak.into(),
        6 => kind::BlockHtml(read_string(reader)?).into(),
        7 => kind::Heading {
            level: *LEVELS
                .get(usize::from(reader.read_u8().ok_or(INVALID_DOCUMENT)?))
                .ok_or(INVALID_DOCUMENT)?,
        }
        .into(),
        8 => kind::CodeBlock {
            language: read_optional_string(reader)?,
            code: read_string(reader)?,
        }
        .into(),
        9 => kind::Text(read_string(reader)?).into(),
        10 => kind::Code(read_string(reader)?).into(),
        11 => kind::SoftBreak.into(),
        12 => kind::HardBreak.into(),
        13 => kind::InlineHtml(read_string(reader)?).into(),
        14 => kind::Strong.into(),
        15 => kind::Emphasis.into(),
        16 => kind::Link {
            url: read_string(reader)?,
            title: read_optional_string(reader)?,
        }
        .into(),
        17 => kind::Image {
            url: read_string(reader)?,
            title: read_optional_string(reader)?,
        }
        .into(),
        _ => return Err(INVALID_DOCUMENT),
    })
}

#[cfg(test)]
mod tests {
    use super::{decode, read_kind, write_kind};
    use crate::{DocumentError, NodeKind, kind};
    use stratalith_codec::{Reader, Writer};

    #[test]
    fn block_and_inline_html_keep_their_wire_tags() {
        for (kind, tag) in [
            (NodeKind::from(kind::BlockHtml("<i>".into())), 6),
            (NodeKind::from(kind::InlineHtml("<i>".into())), 13),
        ] {
            let bytes = [tag, 3, 0, 0, 0, b'<', b'i', b'>'];
            let mut writer = Writer::default();

            write_kind(&mut writer, &kind);
            let decoded = read_kind(&mut Reader::new(&bytes));

            assert_eq!(writer.into_bytes(), bytes);
            assert_eq!(decoded, Ok(kind));
        }
    }

    #[test]
    fn decode_rejects_a_list_item_at_the_root() {
        let bytes = [1, 0, 0, 0, 4, 0, 0, 0, 0];

        let result = decode(&bytes);

        assert_eq!(result, Err(DocumentError::ListItemNeedsList.to_string()));
    }
}
