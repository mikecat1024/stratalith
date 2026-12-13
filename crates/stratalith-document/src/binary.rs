//! Use [`encode`] and [`decode`] to store or transfer a complete document.
//! For a collaboration operation that already specifies where a node belongs,
//! use [`write_kind`] and [`read_kind`] for just its kind and attributes.

use crate::kind;
use crate::{Document, HeadingLevel, ListKind, NodeId, NodeKind};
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
///
/// ```
/// use stratalith_document::{builder, binary};
/// let doc=builder::document([builder::paragraph([builder::text("猫")])])?;
///
/// let bytes=binary::encode(&doc);
///
/// let expected = [1,0,0,0, 0, 1,0,0,0, 9, 3,0,0,0, 0xe7,0x8c,0xab, 0,0,0,0];
/// assert_eq!(bytes, expected);
/// assert_eq!(binary::decode(&bytes)?.walk().count(),2);
/// # Ok::<(),Box<dyn std::error::Error>>(())
/// ```
pub fn encode(document: &Document) -> Vec<u8> {
    let mut output = Writer::default();
    write_nodes(&mut output, document, document.blocks());
    output.into_bytes()
}

fn write_nodes(writer: &mut Writer, document: &Document, ids: &[NodeId]) {
    writer.write_u32_le(ids.len() as u32);
    for &id in ids {
        let node = document.node(id).expect("linked document node");
        write_kind(writer, node.kind());
        write_nodes(writer, document, node.children());
    }
}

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
        NodeKind::ExtensionBlock(_) => 18,
        NodeKind::ExtensionInline(_) => 19,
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
            writer.write_u8(LEVELS.iter().position(|item| item == level).unwrap() as u8);
        }
        NodeKind::CodeBlock(kind::CodeBlock { language, code }) => {
            writer.write_optional_str(language.as_deref());
            writer.write_optional_str(Some(code));
        }
        NodeKind::ExtensionBlock(kind::ExtensionBlock { id, data })
        | NodeKind::ExtensionInline(kind::ExtensionInline { id, data }) => {
            writer.write_optional_str(Some(id));
            writer.write_optional_str(Some(data));
        }
        NodeKind::BlockHtml(kind::BlockHtml(value))
        | NodeKind::Text(kind::Text(value))
        | NodeKind::Code(kind::Code(value))
        | NodeKind::InlineHtml(kind::InlineHtml(value)) => {
            writer.write_optional_str(Some(value));
        }
        NodeKind::Link(kind::Link { url, title }) | NodeKind::Image(kind::Image { url, title }) => {
            writer.write_optional_str(Some(url));
            writer.write_optional_str(title.as_deref());
        }
        _ => {}
    }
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
    let mut document = Document::new();
    read_nodes(&mut reader, &mut document, None, 0)?;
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

fn read_nodes(
    reader: &mut Reader<'_>,
    document: &mut Document,
    parent: Option<NodeId>,
    depth: usize,
) -> Result<(), String> {
    let count = reader.read_u32_le().ok_or(INVALID_DOCUMENT)?;
    if count == 0 {
        return Ok(());
    }
    // List items each add a node level beyond the parser's nesting count.
    if depth >= 256 {
        return Err("Editable document is nested too deeply".into());
    }
    for index in 0..count as usize {
        let kind = read_kind(reader)?;
        let id = match parent {
            Some(parent) => document.insert_child(parent, index, kind),
            None => {
                let block = kind::BlockKind::try_from(kind).map_err(|_| INVALID_DOCUMENT)?;
                kind::TopLevelBlockKind::try_from(block)
                    .map_err(|_| crate::DocumentError::ListItemNeedsList)
                    .and_then(|root| document.insert_top_level_block(index, root))
            }
        }
        .map_err(|error| error.to_string())?;
        read_nodes(reader, document, Some(id), depth + 1)?;
    }
    Ok(())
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
            tight: reader.read_u8().ok_or(INVALID_DOCUMENT)? != 0,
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
        19 => kind::ExtensionInline {
            id: read_string(reader)?,
            data: read_string(reader)?,
        }
        .into(),
        18 => kind::ExtensionBlock {
            id: read_string(reader)?,
            data: read_string(reader)?,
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
