use super::{BlockText, Command, EditingSession, Editor};
use gpui::{App, AppContext, AsyncApp, Context, Entity, WeakEntity, Window};
use std::{
    hash::{BuildHasher, RandomState},
    io,
    sync::mpsc,
    thread,
    time::Duration,
};
use stratalith::sync::{self, DocumentSession, Message, RelayReply, TargetId};
use stratalith_websocket_client::{
    Connection, Limits, Message as Frame, OpeningHandshakeRequest, connect,
};

pub(super) struct Peer {
    pub(super) session: DocumentSession,
    outgoing: Option<mpsc::Sender<Message>>,
}

impl Peer {
    fn attach(&mut self, connection: &Connection) {
        let (outgoing, frames) = mpsc::channel::<Message>();
        let sender = connection.sender();
        thread::spawn(move || {
            for message in frames {
                if sender.send(&Frame::Binary(message.to_bytes())).is_err() {
                    break;
                }
            }
        });
        self.outgoing = Some(outgoing);
        self.send(self.session.subscribe());
    }

    fn send(&self, message: Message) {
        if let Some(outgoing) = &self.outgoing {
            // The session retains every local delta for backfill if the socket closes.
            let _ = outgoing.send(message);
        }
    }

    pub(super) fn edit(&mut self, command: Command, now: Duration) -> Result<bool, String> {
        let selection = self.session.replica.selection();
        let changes = sync::execute(&mut self.session, command, selection, Some(now))
            .map_err(|e| e.to_string())?;
        let changed = !changes.outgoing.is_empty();
        for delta in changes.outgoing {
            self.send(Message::Delta(delta));
        }
        if let Some(error) = changes.received.rejected.into_iter().next() {
            return Err(error.to_string());
        }
        Ok(changed)
    }
}

fn open(address: &str) -> io::Result<Connection> {
    let request = OpeningHandshakeRequest::new(address, "/").map_err(io::Error::other)?;
    connect(address, request, Limits::default())
}

async fn exchange(host: String, view: &WeakEntity<Editor>, cx: &mut AsyncApp) -> io::Result<()> {
    let executor = cx.background_executor().clone();
    let mut connection = executor.spawn(async move { open(&host) }).await?;
    view.update(cx, |editor, _| editor.peer().attach(&connection))
        .map_err(io::Error::other)?;
    loop {
        let (socket, frame) = executor
            .spawn(async move {
                let frame = connection.next();
                (connection, frame)
            })
            .await;
        connection = socket;
        let frame = frame.ok_or(io::ErrorKind::UnexpectedEof)??;
        let Frame::Binary(bytes) = frame else {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "expected binary relay frame",
            ));
        };
        while view
            .update(cx, |editor, _| editor.composition.is_some())
            .map_err(io::Error::other)?
        {
            executor.timer(Duration::from_millis(25)).await;
        }
        view.update(cx, |editor, cx| editor.receive_frame(&bytes, cx))
            .map_err(io::Error::other)?
            .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))?;
    }
}

impl Editor {
    fn peer(&mut self) -> &mut Peer {
        let EditingSession::Shared(peer) = &mut self.engine else {
            unreachable!()
        };
        peer
    }

    pub(super) fn shared(
        address: String,
        target: [u8; 16],
        window: &mut Window,
        cx: &mut App,
    ) -> Result<Entity<Self>, String> {
        let random = RandomState::new();
        let mut writer = [0; 16];
        writer[..8].copy_from_slice(&random.hash_one(0u8).to_le_bytes());
        writer[8..].copy_from_slice(&random.hash_one(1u8).to_le_bytes());
        let session = sync::share(Self::empty_engine()?, TargetId(target), writer)
            .map_err(|error| error.to_string())?;
        let engine = EditingSession::Shared(Peer {
            session,
            outgoing: None,
        });
        Ok(cx.new(|cx| {
            let editor = Self::with_session(
                engine,
                None,
                "Connecting to shared document…".into(),
                window,
                cx,
            );
            Self::connect(address, cx);
            editor
        }))
    }

    fn connect(address: String, cx: &mut Context<Self>) {
        cx.spawn(async move |view, cx| {
            while let Err(error) = exchange(address.clone(), &view, cx).await {
                let retry = error.kind() != io::ErrorKind::InvalidData;
                let status = if retry {
                    format!("Reconnecting: {error}")
                } else {
                    format!("Sync failed: {error}")
                };
                if view
                    .update(cx, |editor, cx| {
                        editor.peer().outgoing = None;
                        editor.draft_status = status;
                        cx.notify();
                    })
                    .is_err()
                    || !retry
                {
                    return;
                }
                cx.background_executor().timer(Duration::from_secs(1)).await;
            }
        })
        .detach();
    }

    fn receive_frame(&mut self, bytes: &[u8], cx: &mut Context<Self>) -> Result<(), String> {
        let EditingSession::Shared(peer) = &mut self.engine else {
            unreachable!()
        };
        match peer
            .session
            .receive_message(Message::from_bytes(bytes)?)
            .map_err(|e| e.to_string())?
        {
            RelayReply::Received(report) => {
                if report.applied > 0 {
                    self.rows = BlockText::rows(peer.session.replica.document());
                    self.vertical_origin = None;
                    cx.notify();
                }
                if let Some(error) = report.rejected.into_iter().next() {
                    return Err(error.to_string());
                }
            }
            RelayReply::Subscribed(upload) => {
                for delta in upload {
                    peer.send(Message::Delta(delta));
                }
                self.draft_status = "Shared document · Connected".into();
                cx.notify();
            }
            RelayReply::Persisted => (),
        }
        Ok(())
    }
}
