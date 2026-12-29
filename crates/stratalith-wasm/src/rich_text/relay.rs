use super::{STATE, State, convert, empty_editor, tracked};
use deltalith_protocol::{Apply, Delta, Message, RelayReply, Session, TargetId};
use std::collections::VecDeque;
use stratalith_core::EditorEngine;
use stratalith_core::{
    EditorError, Selection,
    collaboration::{ApplyError, ApplyOutcome, DocumentOperation},
};

struct Replica {
    editor: EditorEngine,
    cursor: Option<Selection>,
}

pub(super) struct Peer {
    session: Session<Replica, String>,
    upload: VecDeque<Delta>,
}

impl Peer {
    pub(super) fn editor(&mut self) -> &mut EditorEngine {
        &mut self.session.replica.editor
    }
}

fn apply(replica: &mut Replica, bytes: &[u8]) -> Result<Apply, String> {
    let operation = DocumentOperation::from_bytes(bytes)?;
    let Replica { editor, cursor } = replica;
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
}

fn with_peer(f: impl FnOnce(&mut Peer, &[u8]) -> Result<Vec<u8>, String>) -> bool {
    convert(|input| {
        STATE.with_borrow_mut(|state| match state {
            State::Relay(peer) => f(peer, input),
            State::Standalone(_) => Err("No relay session".into()),
        })
    })
}

#[unsafe(no_mangle)]
extern "C" fn join_relay() -> bool {
    convert(|input| {
        let (target, writer) = input.split_first_chunk::<16>().ok_or("Missing target")?;
        let writer = writer.try_into().map_err(|_| "Expected a 16-byte writer")?;
        STATE.with_borrow_mut(|state| {
            let State::Standalone(editor) = state else {
                return Err("Already joined a relay session".into());
            };
            editor.start_sharing(writer).map_err(|e| e.to_string())?;
            let initial: Vec<_> = editor
                .operations()
                .iter()
                .map(DocumentOperation::to_bytes)
                .collect();
            let replica = Replica {
                editor: std::mem::replace(editor, empty_editor()),
                cursor: None,
            };
            let mut session = Session::new(TargetId(*target), writer, replica, apply);
            let _ = session.publish(initial);
            *state = State::Relay(Box::new(Peer {
                session,
                upload: VecDeque::new(),
            }));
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
            peer.session.replica.cursor = Some(tracked(
                peer.editor(),
                [anchor, start, focus, end, affinity],
            )?);
        }
        let event = peer.session.receive_message(message);
        peer.session.replica.cursor = None;
        let event = event.map_err(|e| e.to_string())?;
        match event {
            RelayReply::Received(report) => {
                if let Some(error) = report.rejected.into_iter().next() {
                    return Err(error);
                }
                if report.applied == 0 {
                    return Ok(Vec::new());
                }
                Ok(peer.editor().snapshot())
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
