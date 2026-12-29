//! Document editing over the transport-independent sync protocol.

use crate::collaboration::{ApplyError, ApplyOutcome, DocumentOperation};
use crate::{Command, EditorEngine, EditorError, Selection};
use deltalith_protocol::{Apply, LocalChanges, Session, TargetId};
use std::{error::Error, time::Duration};

pub type DocumentSession = Session<EditorEngine, Box<dyn Error>>;

/// Start an origin from a local editor, or join it with an empty editor.
/// Existing operations are available for backfill on the first subscription.
/// Keep this session across reconnects and use a unique writer for each peer.
///
/// ```
/// use deltalith_protocol::{Message, Relay, TargetId};
/// use stratalith_core::{builder::*, Affinity, BlockSpan, EditorEngine, TextBlockPosition, collaboration::*};
/// let doc = document([paragraph([text("draft")])])?;
/// let at = TextBlockPosition { block: doc.blocks()[0], offset: 5, affinity: Affinity::Downstream };
/// let editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
/// let target = TargetId([1; 16]);
///
/// let session = share(editor, target, [2; 16])?;
///
/// let mut relay = Relay::default();
/// let replies = relay.route(1, &(), session.subscribe())?;
/// let Message::Subscribed(request) = &replies.last().unwrap().message else { unreachable!() };
/// let backfill = session.backfill(request)?;
///
/// assert_eq!(backfill.len(), 1);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub fn share(
    mut editor: EditorEngine,
    target: TargetId,
    writer: [u8; 16],
) -> Result<DocumentSession, EditorError> {
    editor.start_sharing(writer)?;
    let initial: Vec<_> = editor
        .operations()
        .iter()
        .map(DocumentOperation::to_bytes)
        .collect();
    let mut session = Session::new(target, writer, editor, apply);
    let _ = session.publish(initial);
    Ok(session)
}

/// Retain this command's committed operations for live delivery and reconnect.
///
/// ```
/// use deltalith_protocol::{Message, Relay, TargetId};
/// use stratalith_core::{builder::*, Affinity, BlockSpan, Command, EditorEngine, TextBlockPosition, collaboration::*};
/// let doc = document([paragraph([])])?;
/// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
/// let mut peer = share(EditorEngine::new(doc, BlockSpan::caret(at))?, TargetId([1; 16]), [2; 16])?;
/// let selection = peer.replica.selection();
///
/// let changes = execute(&mut peer, Command::InsertText("A".into()), selection, None)?;
///
/// assert_eq!(changes.outgoing.len(), 1);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub fn execute(
    session: &mut DocumentSession,
    command: Command,
    selection: Selection,
    now: Option<Duration>,
) -> Result<LocalChanges<Box<dyn Error>>, EditorError> {
    let operations = session.replica.execute(command, selection, now)?;
    let bytes: Vec<_> = operations.iter().map(DocumentOperation::to_bytes).collect();
    Ok(session.publish(bytes))
}

fn apply(editor: &mut EditorEngine, bytes: &[u8]) -> Result<Apply, Box<dyn Error>> {
    let operation = DocumentOperation::from_bytes(bytes)?;
    match editor.apply_remote(&operation) {
        Ok(ApplyOutcome::Applied) => Ok(Apply::Applied),
        Ok(ApplyOutcome::Duplicate) => Ok(Apply::Unchanged),
        Err(EditorError::SharedOperation(ApplyError::MissingDependency(_))) => {
            Ok(Apply::MissingDependency)
        }
        Err(error) => Err(error.into()),
    }
}
