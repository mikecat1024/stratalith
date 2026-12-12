//! Use [`encode`] and [`decode`] to store or transfer a complete document.
//! For a collaboration operation that already specifies where a node belongs,
//! use [`write_kind`] and [`read_kind`] for just its kind and attributes.

pub(crate) mod emit;
mod payload;
mod shape;

pub use crate::document::ordinal::{block_at_ordinal, block_ordinal};
use emit::try_write_kind;
pub use payload::read_kind;
use payload::INVALID_DOCUMENT;

use crate::{Document, NodeKind, document::tree::empty};
use stratalith_codec::{Reader, Writer};

// Each sibling list starts with its length. A node consists of its tag,
// tag-specific fields, and its children. Counts and string lengths are little
// endian u32, strings are UTF-8, and u32::MAX denotes an absent optional string.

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
    crate::document::persist::write(document, prefix).map_err(str::to_owned)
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
    shape::read(input)
        .map_err(|error| match error {
            crate::DocumentError::ExpectedRootBlock => INVALID_DOCUMENT.to_owned(),
            _ => error.to_string(),
        })?
        .ok_or_else(|| INVALID_DOCUMENT.to_owned())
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
