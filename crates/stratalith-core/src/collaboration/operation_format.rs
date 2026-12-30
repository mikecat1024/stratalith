//! Versioned single-update frames. Counts bound iteration; the reader never
//! reserves memory from an untrusted count before reading its elements.
use super::{DocumentEdit, DocumentOperation, NodeEdit};
use deltalith_replica::text::{ElementId, ElementSpan, OperationId, TextEdit};
use stratalith_codec::{Reader, Writer};
use stratalith_document::binary::{read_kind, write_kind};

const VERSION: &[u8] = b"STAU\x01";
const INVALID: &str = "Invalid document operation";

impl DocumentOperation {
    /// Encode one update for storage or delivery to another replica.
    ///
    /// ```
    /// use stratalith_core::collaboration::DocumentOperation;
    ///
    /// let mut expected = b"STAU\x01".to_vec();
    /// expected.extend([1; 16]); // writer
    /// expected.extend(1u64.to_le_bytes()); // sequence
    /// expected.extend([0; 4]); // operation index
    /// expected.extend([0; 4]); // dependency count
    /// expected.push(0); // patch
    /// expected.extend([0; 4]); // edit count
    /// let update = DocumentOperation::from_bytes(&expected)?;
    /// assert_eq!(update.to_bytes(), expected);
    /// # Ok::<(), &'static str>(())
    /// ```
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut writer = Writer::default();
        writer.write_bytes(VERSION);
        write_operation_id(&mut writer, self.id);
        write_operation_ids(&mut writer, &self.dependencies);
        match &self.edit {
            DocumentEdit::Patch(edits) => {
                writer.write_u8(0);
                writer.write_u32_le(edits.len() as u32);
                for edit in edits {
                    match edit {
                        NodeEdit::Kind { node, kind } => {
                            writer.write_u8(0);
                            write_operation_id(&mut writer, *node);
                            write_kind(&mut writer, kind);
                        }
                        NodeEdit::Place {
                            node,
                            parent,
                            after,
                        } => {
                            writer.write_u8(1);
                            write_operation_id(&mut writer, *node);
                            write_optional_operation_id(&mut writer, *parent);
                            write_optional_operation_id(&mut writer, *after);
                        }
                        NodeEdit::Relocate {
                            from,
                            to,
                            source,
                            offset,
                        } => {
                            writer.write_u8(4);
                            write_operation_id(&mut writer, *from);
                            write_operation_id(&mut writer, *to);
                            write_element_id(&mut writer, source.first);
                            writer.write_u32_le(source.last);
                            writer.write_u32_le(*offset);
                        }
                        NodeEdit::Remove(node) => {
                            writer.write_u8(2);
                            write_operation_id(&mut writer, *node);
                        }
                        NodeEdit::Text { node, edit } => {
                            writer.write_u8(3);
                            write_operation_id(&mut writer, *node);
                            write_text_edit(&mut writer, edit);
                        }
                    }
                }
            }
            DocumentEdit::SetUndone { targets, undone } => {
                writer.write_u8(1);
                write_operation_ids(&mut writer, targets);
                writer.write_u8(u8::from(*undone));
            }
        }
        writer.into_bytes()
    }

    /// Rejects unknown versions, truncated frames and trailing bytes.
    ///
    /// ```
    /// use stratalith_core::collaboration::DocumentOperation;
    ///
    /// let result = DocumentOperation::from_bytes(b"STAU");
    ///
    /// assert!(result.is_err());
    /// ```
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, &'static str> {
        let mut reader = Reader::new(bytes.strip_prefix(VERSION).ok_or(INVALID)?);
        let id = read_operation_id(&mut reader)?;
        let dependencies = read_operation_ids(&mut reader)?;
        let edit = match reader.read_u8().ok_or(INVALID)? {
            0 => {
                let mut edits = Vec::new();
                for _ in 0..reader.read_u32_le().ok_or(INVALID)? {
                    let tag = reader.read_u8().ok_or(INVALID)?;
                    let node = read_operation_id(&mut reader)?;
                    edits.push(match tag {
                        0 => NodeEdit::Kind {
                            node,
                            kind: read_kind(&mut reader)?,
                        },
                        1 => NodeEdit::Place {
                            node,
                            parent: read_optional_operation_id(&mut reader)?,
                            after: read_optional_operation_id(&mut reader)?,
                        },
                        2 => NodeEdit::Remove(node),
                        4 => NodeEdit::Relocate {
                            from: node,
                            to: read_operation_id(&mut reader)?,
                            source: ElementSpan {
                                first: read_element_id(&mut reader)?,
                                last: reader.read_u32_le().ok_or(INVALID)?,
                            },
                            offset: reader.read_u32_le().ok_or(INVALID)?,
                        },
                        3 => NodeEdit::Text {
                            node,
                            edit: read_text_edit(&mut reader)?,
                        },
                        _ => return Err(INVALID),
                    });
                }
                DocumentEdit::Patch(edits)
            }
            1 => DocumentEdit::SetUndone {
                targets: read_operation_ids(&mut reader)?,
                undone: read_flag(&mut reader)?,
            },
            _ => return Err(INVALID),
        };
        if reader.remaining() != 0 {
            return Err(INVALID);
        }
        Ok(Self {
            id,
            dependencies,
            edit,
        })
    }
}

pub(crate) fn write_operation_id(writer: &mut Writer, id: OperationId) {
    writer.write_bytes(&id.writer);
    writer.write_u64_le(id.sequence);
    writer.write_u32_le(id.operation);
}

fn write_optional_operation_id(writer: &mut Writer, id: Option<OperationId>) {
    writer.write_u8(u8::from(id.is_some()));
    if let Some(id) = id {
        write_operation_id(writer, id);
    }
}

pub(crate) fn write_operation_ids(writer: &mut Writer, ids: &[OperationId]) {
    writer.write_u32_le(ids.len() as u32);
    for id in ids {
        write_operation_id(writer, *id);
    }
}

pub(crate) fn write_element_id(writer: &mut Writer, id: ElementId) {
    write_operation_id(writer, id.insertion);
    writer.write_u32_le(id.character);
}

fn write_text_edit(writer: &mut Writer, edit: &TextEdit) {
    match edit {
        TextEdit::Replace {
            insert_after,
            deletes,
            text,
        } => {
            writer.write_u8(0);
            writer.write_u8(u8::from(insert_after.is_some()));
            if let Some(anchor) = insert_after {
                write_element_id(writer, *anchor);
            }
            writer.write_u32_le(deletes.len() as u32);
            for span in deletes {
                write_element_id(writer, span.first);
                writer.write_u32_le(span.last);
            }
            writer.write_optional_str(Some(text));
        }
        TextEdit::SetUndone { targets, undone } => {
            writer.write_u8(1);
            write_operation_ids(writer, targets);
            writer.write_u8(u8::from(*undone));
        }
    }
}

pub(crate) fn read_flag(reader: &mut Reader<'_>) -> Result<bool, &'static str> {
    match reader.read_u8().ok_or(INVALID)? {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(INVALID),
    }
}

pub(crate) fn read_operation_id(reader: &mut Reader<'_>) -> Result<OperationId, &'static str> {
    Ok(OperationId {
        writer: reader.read_array().ok_or(INVALID)?,
        sequence: reader.read_u64_le().ok_or(INVALID)?,
        operation: reader.read_u32_le().ok_or(INVALID)?,
    })
}

fn read_optional_operation_id(
    reader: &mut Reader<'_>,
) -> Result<Option<OperationId>, &'static str> {
    read_flag(reader)?
        .then(|| read_operation_id(reader))
        .transpose()
}

pub(crate) fn read_operation_ids(
    reader: &mut Reader<'_>,
) -> Result<Vec<OperationId>, &'static str> {
    let count = reader.read_u32_le().ok_or(INVALID)? as usize;
    if count > reader.remaining() / 28 {
        return Err(INVALID);
    }
    (0..count).map(|_| read_operation_id(reader)).collect()
}

pub(crate) fn read_element_id(reader: &mut Reader<'_>) -> Result<ElementId, &'static str> {
    Ok(ElementId {
        insertion: read_operation_id(reader)?,
        character: reader.read_u32_le().ok_or(INVALID)?,
    })
}

fn read_text_edit(reader: &mut Reader<'_>) -> Result<TextEdit, &'static str> {
    match reader.read_u8().ok_or(INVALID)? {
        0 => {
            let insert_after = read_flag(reader)?
                .then(|| read_element_id(reader))
                .transpose()?;
            let mut deletes = Vec::new();
            for _ in 0..reader.read_u32_le().ok_or(INVALID)? {
                deletes.push(ElementSpan {
                    first: read_element_id(reader)?,
                    last: reader.read_u32_le().ok_or(INVALID)?,
                });
            }
            Ok(TextEdit::Replace {
                insert_after,
                deletes,
                text: reader
                    .read_optional_str()
                    .map_err(|_| INVALID)?
                    .ok_or(INVALID)?
                    .to_owned(),
            })
        }
        1 => Ok(TextEdit::SetUndone {
            targets: read_operation_ids(reader)?,
            undone: read_flag(reader)?,
        }),
        _ => Err(INVALID),
    }
}
