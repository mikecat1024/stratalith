//! Document editing over the transport-independent sync protocol.

use crate::collaboration::{ApplyError, ApplyOutcome, DocumentOperation};
use crate::{Command, EditorEngine, EditorError, Selection};
use deltalith_protocol::{Apply, LocalChanges, LogEntry, Session, TargetId};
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
    Ok(open_session(editor, target))
}

/// Retain local edits before a transport is attached. Reopening a snapshot
/// restores each origin's receipt range, including locally unsent operations.
///
/// ```
/// use deltalith_protocol::TargetId;
/// use stratalith_core::{builder::*, Affinity, BlockSpan, TextBlockPosition, EditorEngine, collaboration::open_session};
/// let doc = document([paragraph([])])?;
/// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
/// let editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
///
/// let session = open_session(editor, TargetId([1;16]));
///
/// assert!(session.replica.operations().is_empty());
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub fn open_session(editor: EditorEngine, target: TargetId) -> DocumentSession {
    let writer = editor.writer;
    let runs = editor.replica.log.runs();
    Session::new(target, writer, editor, apply).with_archive(
        runs,
        EditorEngine::operation_count,
        |e, i| e.replica.log.payload(i),
    )
}

impl From<&DocumentOperation> for LogEntry {
    fn from(op: &DocumentOperation) -> Self {
        Self {
            writer: op.id.writer,
            payload: op.to_bytes(),
        }
    }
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

/// Apply a replay frame as one change to the editor and its receipt ranges.
/// A rejected frame preserves the live selection and open typing group.
///
/// ```
/// use stratalith_core::{builder::*, collaboration::*, Affinity, BlockSpan, Command, EditorEngine, TextBlockPosition};
/// use deltalith_protocol::TargetId;
/// let doc = document([paragraph([])])?;
/// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
/// let editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
/// let target = TargetId([1;16]);
/// let mut reader = open_session(EditorEngine::from_snapshot(&editor.snapshot())?, target);
/// let mut writer = open_session(editor, target);
/// let caret = writer.replica.selection();
/// let changes = execute(&mut writer, Command::InsertText("abc".into()), caret, None)?;
/// let cursor = reader.replica.selection();
///
/// let applied = receive_batch(&mut reader, changes.outgoing, cursor)?;
///
/// assert_eq!(applied, 1);
/// # Ok::<(),Box<dyn std::error::Error>>(())
/// ```
pub fn receive_batch(
    session: &mut DocumentSession,
    deltas: Vec<deltalith_protocol::Delta>,
    cursor: Selection,
) -> Result<usize, Box<dyn Error>> {
    let rollback = session.replica.rollback_remote();
    session.replica.set_selection(cursor)?;
    let report = session.receive_batch(deltas, rollback)?;
    if let Some(error) = report.rejected.into_iter().next() {
        return Err(error);
    }
    Ok(report.applied)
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
