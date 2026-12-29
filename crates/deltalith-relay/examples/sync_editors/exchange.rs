use deltalith_protocol::{Delta, Message, TargetId};
use std::io::{self, Read};
use stratalith_core::collaboration::{self, DocumentSession};
use stratalith_core::{Affinity, BlockSpan, Command, EditorEngine, TextBlockPosition, builder};
use websocket_client::{
    Connection, Limits, Message as WebSocketMessage, OpeningHandshakeRequest, connect,
};

type Error = Box<dyn std::error::Error>;

pub(super) fn editor(target: TargetId, writer: [u8; 16]) -> Result<DocumentSession, Error> {
    let doc = builder::document([builder::paragraph([])])?;
    let position = TextBlockPosition {
        block: doc.blocks()[0],
        offset: 0,
        affinity: Affinity::Downstream,
    };
    let editor = EditorEngine::new(doc, BlockSpan::caret(position))?;
    Ok(collaboration::share(editor, target, writer)?)
}

pub(super) struct Socket(Connection);

impl Socket {
    pub(super) fn open(address: &str, document: &mut DocumentSession) -> Result<Self, Error> {
        let request = OpeningHandshakeRequest::new(address, "/")?;
        let mut socket = Self(connect(address, request, Limits::default())?);
        socket.send(document.subscribe())?;
        loop {
            match socket.read()? {
                Message::Subscribed(request) => {
                    for delta in document.backfill(&request)? {
                        socket.send(Message::Delta(delta))?;
                    }
                    return Ok(socket);
                }
                Message::Delta(delta) => apply(document, delta)?,
                Message::Subscribe(_) => return Err("unexpected subscription request".into()),
                Message::Persisted { .. } => {
                    return Err("unexpected persistence confirmation before subscription".into());
                }
            }
        }
    }

    pub(super) fn receive(&mut self, document: &mut DocumentSession) -> Result<(), Error> {
        loop {
            match self.read()? {
                Message::Delta(delta) => return apply(document, delta),
                Message::Persisted { .. } => continue,
                _ => return Err("expected a delta".into()),
            }
        }
    }

    pub(super) fn read(&mut self) -> Result<Message, Error> {
        let frame = self
            .0
            .next()
            .transpose()?
            .ok_or_else(|| io::Error::from(io::ErrorKind::UnexpectedEof))?;
        let WebSocketMessage::Binary(bytes) = frame else {
            return Err("expected binary message".into());
        };
        Ok(Message::from_bytes(&bytes)?)
    }

    pub(super) fn send(&self, message: Message) -> Result<(), Error> {
        Ok(self
            .0
            .sender()
            .send(&WebSocketMessage::Binary(message.to_bytes()))?)
    }

    pub(super) fn close(self) -> io::Result<()> {
        self.0.close()
    }
}

fn apply(document: &mut DocumentSession, delta: Delta) -> Result<(), Error> {
    let report = document.receive(delta)?;
    if let Some(error) = report.rejected.into_iter().next() {
        return Err(error);
    }
    Ok(())
}

pub(super) fn edit(document: &mut DocumentSession, text: &str) -> Result<Vec<Delta>, Error> {
    let changes = collaboration::execute(
        document,
        Command::InsertText(text.into()),
        document.replica.selection(),
        None,
    )?;
    if let Some(error) = changes.received.rejected.into_iter().next() {
        return Err(error);
    }
    Ok(changes.outgoing)
}

pub(super) fn text(peer: &DocumentSession) -> String {
    let document = peer.replica.document();
    document.text_content(document.blocks()[0]).unwrap()
}

pub(super) struct Documents {
    pub alice: String,
    pub bob: String,
}

pub(super) fn edit_concurrently(address: &str) -> Result<Documents, Error> {
    // Give each demonstration a separate document on the relay.
    let mut id = [0; 16];
    std::fs::File::open("/dev/urandom")?.read_exact(&mut id)?;
    let target = TargetId(id);
    let mut alice = editor(target, [1; 16])?;
    let mut bob = editor(target, [2; 16])?;
    let mut alice_socket = Socket::open(address, &mut alice)?;
    let mut bob_socket = Socket::open(address, &mut bob)?;
    for delta in edit(&mut alice, "A")? {
        alice_socket.send(Message::Delta(delta))?;
    }
    for delta in edit(&mut bob, "B")? {
        bob_socket.send(Message::Delta(delta))?;
    }
    alice_socket.receive(&mut alice)?;
    bob_socket.receive(&mut bob)?;
    alice_socket.close()?;
    bob_socket.close()?;
    Ok(Documents {
        alice: text(&alice),
        bob: text(&bob),
    })
}
