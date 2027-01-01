use super::{STATE, convert, tracked};
use deltalith_protocol::{DeltaRequest, Message, RelayReply, TargetId, UploadQueue, batch};
use stratalith_core::{
    EditorEngine,
    collaboration::{DocumentSession, open_session, receive_batch},
};

pub(super) struct Peer {
    pub(super) session: DocumentSession,
    pub(super) page: bool,
    pub(super) connected: bool,
    target: Option<TargetId>,
    backfill: Option<DeltaRequest>,
    pub(super) upload: UploadQueue,
}

impl Peer {
    pub(super) fn publish_since(&mut self, first: usize) {
        let editor = &self.session.replica;
        let committed: Vec<_> = (first..editor.operation_count())
            .map(|index| editor.operation_at(index).unwrap().to_bytes())
            .collect();
        let changes = self.session.publish(committed);
        if self.connected {
            self.upload
                .extend(changes.outgoing.into_iter().map(|delta| delta.id));
        }
    }

    pub(super) fn remote_view(&mut self) -> Result<Vec<u8>, String> {
        if self.page {
            let first = self.session.replica.operation_count();
            super::page::repair(&mut self.session.replica)?;
            if first != self.session.replica.operation_count() {
                self.publish_since(first);
            }
        }
        Ok(self.session.replica.view_bytes())
    }

    pub(super) fn new(editor: EditorEngine) -> Self {
        Self {
            session: open_session(editor, TargetId([0; 16])),
            page: false,
            connected: false,
            target: None,
            upload: UploadQueue::default(),
            backfill: None,
        }
    }
}

fn with_peer(f: impl FnOnce(&mut Peer, &[u8]) -> Result<Vec<u8>, String>) -> bool {
    convert(|input| {
        STATE.with_borrow_mut(|peer| {
            if !peer.connected {
                return Err("No relay session".into());
            }
            f(peer, input)
        })
    })
}

#[unsafe(no_mangle)]
extern "C" fn join_relay() -> bool {
    convert(|input| {
        let target = TargetId(input.try_into().map_err(|_| "Expected a 16-byte target")?);
        STATE.with_borrow_mut(|peer| {
            if peer.connected {
                return Err("Already joined a relay session".into());
            }
            if peer.target.is_some_and(|previous| previous != target) {
                return Err("Cannot switch document targets".into());
            }
            peer.session.bind_target(target);
            peer.target = Some(target);
            peer.connected = true;
            Ok(Vec::new())
        })
    })
}

#[unsafe(no_mangle)]
extern "C" fn leave_relay() -> bool {
    with_peer(|peer, _| {
        peer.connected = false;
        peer.upload = UploadQueue::default();
        peer.backfill = None;
        Ok(Vec::new())
    })
}

#[unsafe(no_mangle)]
extern "C" fn relay_subscribe() -> bool {
    with_peer(|peer, _| {
        // A new subscription advertises every committed operation, including
        // edits queued while the previous socket was backpressured.
        peer.backfill = None;
        peer.upload = UploadQueue::default();
        Ok(batch::request(&peer.session.subscribe()))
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
        let deltas = match batch::decode(bytes)? {
            batch::Frame::Deltas(deltas) => deltas,
            batch::Frame::Single(Message::Delta(delta)) => vec![delta],
            batch::Frame::Single(Message::Subscribed(request)) => {
                peer.backfill = Some(request);
                return Ok(vec![1]);
            }
            batch::Frame::Single(message @ Message::Persisted { .. }) => {
                let RelayReply::Persisted = peer
                    .session
                    .receive_message(message)
                    .map_err(|e| e.to_string())?
                else {
                    unreachable!()
                };
                return Ok(Vec::new());
            }
            _ => return Err("Unexpected relay subscription".into()),
        };
        let cursor = tracked(&peer.session.replica, [anchor, start, focus, end, affinity])?;
        let changed =
            receive_batch(&mut peer.session, deltas, cursor).map_err(|e| e.to_string())?;
        Ok(if changed > 0 {
            peer.remote_view()?
        } else {
            Vec::new()
        })
    })
}

#[unsafe(no_mangle)]
extern "C" fn relay_next_upload() -> bool {
    with_peer(|peer, _| {
        if let Some(request) = &mut peer.backfill {
            let deltas = peer
                .session
                .backfill_page(request)
                .map_err(|e| e.to_string())?;
            if let Some(frame) = batch::next(&mut deltas.into()) {
                return Ok(frame);
            }
            peer.backfill = None;
        }
        let deltas = peer
            .session
            .upload_page(&mut peer.upload)
            .map_err(|e| e.to_string())?;
        Ok(batch::next(&mut deltas.into()).unwrap_or_default())
    })
}
