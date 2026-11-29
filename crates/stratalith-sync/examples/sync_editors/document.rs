use std::error::Error;
use stratalith_core::collaboration::{ApplyError, ApplyOutcome, DocumentOperation};
use stratalith_core::{Command, EditorEngine, EditorError};
use stratalith_sync::{Apply, LocalChanges, Session, TargetId};

pub(super) type DocumentPeer = Session<EditorEngine, Box<dyn Error>>;

pub(super) fn share(
    mut editor: EditorEngine,
    target: TargetId,
    writer: [u8; 16],
) -> Result<DocumentPeer, EditorError> {
    editor.start_sharing(writer)?;
    Ok(Session::new(target, writer, editor, apply))
}

pub(super) fn dispatch(
    peer: &mut DocumentPeer,
    command: Command,
) -> Result<LocalChanges<Box<dyn Error>>, EditorError> {
    let committed = peer
        .replica
        .execute(command, peer.replica.selection(), None)?;
    let payloads: Vec<_> = committed.iter().map(DocumentOperation::to_bytes).collect();
    Ok(peer.publish(payloads))
}

fn apply(editor: &mut EditorEngine, bytes: &[u8]) -> Result<Apply, Box<dyn Error>> {
    let op = DocumentOperation::from_bytes(bytes)?;
    match editor.apply_remote(&op) {
        Ok(ApplyOutcome::Applied) => Ok(Apply::Applied),
        Ok(ApplyOutcome::Duplicate) => Ok(Apply::Unchanged),
        Err(EditorError::SharedOperation(ApplyError::MissingDependency(_))) => {
            Ok(Apply::MissingDependency)
        }
        Err(error) => Err(error.into()),
    }
}
