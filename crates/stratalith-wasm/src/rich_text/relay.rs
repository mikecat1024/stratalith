use super::{EDITOR, convert, selection};
use std::{cell::RefCell, collections::VecDeque};
use stratalith_core::{
    EditorError, Selection,
    collaboration::{ApplyError, ApplyOutcome, DocumentOperation},
};
use stratalith_sync::{Apply, Delta, Message, RelayReply, Session, TargetId};

struct Peer {
    session: Session<Option<Selection>, String>,
    upload: VecDeque<Delta>,
}

thread_local! { static PEER: RefCell<Option<Peer>> = const { RefCell::new(None) }; }

fn apply(cursor: &mut Option<Selection>, bytes: &[u8]) -> Result<Apply, String> {
    let operation = DocumentOperation::from_bytes(bytes)?;
    EDITOR.with_borrow_mut(|editor| {
        let at = cursor.unwrap_or_else(|| editor.selection());
        match editor.apply_remote_with_selection(&operation, at) {
            Ok(ApplyOutcome::Applied) => {
                *cursor = None; // The engine now owns the transformed selection.
                Ok(Apply::Applied)
            }
            Ok(ApplyOutcome::Duplicate) => Ok(Apply::Unchanged),
            Err(EditorError::SharedOperation(ApplyError::MissingDependency(_))) => {
                Ok(Apply::MissingDependency)
            }
            Err(error) => Err(error.to_string()),
        }
    })
}

fn with_peer(f: impl FnOnce(&mut Peer, &[u8]) -> Result<Vec<u8>, String>) -> bool {
    convert(|input| PEER.with_borrow_mut(|peer| f(peer.as_mut().ok_or("No relay session")?, input)))
}

#[unsafe(no_mangle)]
extern "C" fn join_relay() -> bool {
    convert(|input| {
        let (target, writer) = input.split_first_chunk::<16>().ok_or("Missing target")?;
        let writer = writer.try_into().map_err(|_| "Expected a 16-byte writer")?;
        PEER.with_borrow_mut(|peer| {
            if peer.is_some() {
                return Err("Already joined a relay session".into());
            }
            let mut session = Session::new(TargetId(*target), writer, None, apply);
            EDITOR.with_borrow_mut(|editor| {
                editor.start_sharing(writer).map_err(|e| e.to_string())?;
                let _ =
                    session.publish(editor.operations().iter().map(DocumentOperation::to_bytes));
                Ok::<_, String>(())
            })?;
            *peer = Some(Peer {
                session,
                upload: VecDeque::new(),
            });
            Ok(Vec::new())
        })
    })
}

#[unsafe(no_mangle)]
extern "C" fn relay_subscribe() -> bool {
    with_peer(|peer, _| Ok(peer.session.subscribe().to_bytes()))
}

#[unsafe(no_mangle)]
extern "C" fn relay_publish() -> bool {
    with_peer(|peer, bytes| {
        let changes = peer.session.publish([bytes.to_vec()]);
        if let Some(error) = changes.received.rejected.into_iter().next() {
            return Err(error);
        }
        Ok(Message::Delta(changes.outgoing.into_iter().next().unwrap()).to_bytes())
    })
}

#[unsafe(no_mangle)]
extern "C" fn relay_receive(
    anchor: usize,
    start: usize,
    focus: usize,
    end: usize,
    affinity: usize,
) -> bool {
    with_peer(|peer, bytes| {
        let message = Message::from_bytes(bytes)?;
        if matches!(message, Message::Delta(_)) {
            peer.session.replica = Some(EDITOR.with_borrow(|editor| {
                let cursor = selection(editor.document(), [anchor, start, focus, end, affinity])?;
                editor
                    .view()
                    .track_selection(cursor)
                    .map_err(|e| e.to_string())
            })?);
        }
        let event = peer
            .session
            .receive_message(message)
            .map_err(|e| e.to_string())?;
        peer.session.replica = None;
        match event {
            RelayReply::Received(report) => {
                if let Some(error) = report.rejected.into_iter().next() {
                    return Err(error);
                }
                if report.applied == 0 {
                    return Ok(Vec::new());
                }
                Ok(EDITOR.with_borrow(|editor| editor.snapshot()))
            }
            RelayReply::Subscribed(deltas) => {
                peer.upload = deltas.into();
                // A snapshot is at least 20 bytes. One byte signals the end of replay.
                Ok(vec![1])
            }
            RelayReply::Persisted => Ok(Vec::new()),
        }
    })
}

#[unsafe(no_mangle)]
extern "C" fn relay_next_upload() -> bool {
    with_peer(|peer, _| {
        Ok(peer
            .upload
            .pop_front()
            .map_or_else(Vec::new, |d| Message::Delta(d).to_bytes()))
    })
}
