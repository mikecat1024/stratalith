use super::operation_format::read_operation_id;
use super::*;
use stratalith_codec::Reader;

pub(crate) type TextArchive = BTreeMap<OperationId, super::leaf::Pending>;
const INVALID: &str = "Invalid checkpoint text";

pub(super) fn record_text(
    texts: &mut BTreeMap<OperationId, Leaf>,
    checkpoint: Option<&mut TextArchive>,
    node: OperationId,
    op: TextOperation,
) -> Result<(), ApplyError> {
    if let Some(archive) = checkpoint {
        archive.entry(node).or_default().push(op)?;
    } else {
        texts.entry(node).or_default().apply(&op)?;
    }
    Ok(())
}

impl Replica {
    pub(crate) fn index_run(
        &mut self,
        run: &archive::Run,
        data: &[u8],
        archive: &mut TextArchive,
    ) -> Result<bool, String> {
        let previous = OperationId {
            sequence: run.first.sequence - 1,
            ..run.first
        };
        if !archive
            .get_mut(&run.node)
            .is_some_and(|text| text.extend_run(previous, &run.text))
        {
            return Ok(false);
        }
        self.log.register_run(run, data)?;
        self.heads.remove(&previous);
        self.heads.insert(run.ids().last().unwrap());
        Ok(true)
    }

    pub(crate) fn index_page(
        &mut self,
        operations: &[DocumentOperation],
        archive: &mut TextArchive,
    ) -> Result<(), String> {
        for op in operations {
            if self
                .index_operation(op, Some(archive))
                .map_err(|e| e.to_string())?
                != ApplyOutcome::Applied
            {
                return Err("Duplicate checkpoint operation".into());
            }
        }
        Ok(())
    }

    // Earlier writers persisted run boundaries. Reconstruct them from the
    // addressed edits, consuming the legacy hints without retaining copies.
    pub(crate) fn read_layout(reader: &mut Reader<'_>) -> Result<(), String> {
        while operation_format::read_flag(reader)? {
            read_operation_id(reader)?;
            for _ in 0..reader.read_u32_le().ok_or(INVALID)? {
                read_operation_id(reader)?;
                let count = reader.read_u32_le().filter(|n| *n > 0).ok_or(INVALID)?;
                let mut previous = 0;
                for _ in 0..count {
                    previous = reader
                        .read_u32_le()
                        .filter(|cut| *cut > previous)
                        .ok_or(INVALID)?;
                }
            }
        }
        Ok(())
    }

    pub(super) fn finish_texts(&mut self, archive: TextArchive) {
        for (node, operations) in archive {
            self.texts.insert(node, operations.finish());
        }
    }

    pub(crate) fn finish_checkpoint(
        &mut self,
        doc: &mut ProjectedDocument<OperationId>,
        archive: TextArchive,
    ) -> Result<(), String> {
        self.finish_texts(archive);
        self.project_tree(doc, doc.unissued_node_ids())
            .map_err(|e| e.to_string())
    }

    #[cfg(feature = "collaboration")]
    pub(crate) fn is_undone(&self, id: &OperationId) -> bool {
        self.undone.is_undone(id)
    }
}
