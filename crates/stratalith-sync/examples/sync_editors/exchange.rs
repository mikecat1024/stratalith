use super::document::{self, DocumentPeer};
use std::io::{self, Read};
use stratalith_core::{Affinity, BlockSpan, Command, EditorEngine, TextBlockPosition, builder};
use stratalith_sync::{Message, TargetId};
use stratalith_websocket_client::{
    Connection, Limits, Message as WebSocketMessage, OpeningHandshakeRequest, connect,
};

type Error = Box<dyn std::error::Error>;

struct Peer {
    document: DocumentPeer,
    socket: Connection,
}

impl Peer {
    fn open(address: &str, target: TargetId, writer: [u8; 16]) -> Result<Self, Error> {
        let doc = builder::document([builder::paragraph([])])?;
        let position = TextBlockPosition {
            block: doc.blocks()[0],
            offset: 0,
            affinity: Affinity::Downstream,
        };
        let editor = EditorEngine::new(doc, BlockSpan::caret(position))?;
        let document = document::share(editor, target, writer)?;
        let request = OpeningHandshakeRequest::new(address, "/")?;
        let socket = connect(address, request, Limits::default())?;
        let mut peer = Self { document, socket };
        peer.send(peer.document.subscribe())?;
        loop {
            match peer.read()? {
                Message::Subscribed(request) => {
                    for delta in peer.document.backfill(&request)? {
                        peer.send(Message::Delta(delta))?;
                    }
                    return Ok(peer);
                }
                Message::Delta(delta) => peer.apply(delta)?,
                _ => return Err("unexpected subscription response".into()),
            }
        }
    }

    fn execute(&mut self, command: Command) -> Result<(), Error> {
        let changes = document::dispatch(&mut self.document, command)?;
        for delta in changes.outgoing {
            self.send(Message::Delta(delta))?;
        }
        if let Some(error) = changes.received.rejected.into_iter().next() {
            return Err(error);
        }
        Ok(())
    }

    fn receive(&mut self) -> Result<(), Error> {
        let Message::Delta(delta) = self.read()? else {
            return Err("expected a delta".into());
        };
        self.apply(delta)
    }

    fn apply(&mut self, delta: stratalith_sync::Delta) -> Result<(), Error> {
        let report = self.document.receive(delta)?;
        if let Some(error) = report.rejected.into_iter().next() {
            return Err(error);
        }
        Ok(())
    }

    fn read(&mut self) -> Result<Message, Error> {
        let frame = self
            .socket
            .next()
            .transpose()?
            .ok_or_else(|| io::Error::from(io::ErrorKind::UnexpectedEof))?;
        let WebSocketMessage::Binary(bytes) = frame else {
            return Err("expected binary message".into());
        };
        Ok(Message::from_bytes(&bytes)?)
    }

    fn send(&self, message: Message) -> Result<(), Error> {
        Ok(self
            .socket
            .sender()
            .send(&WebSocketMessage::Binary(message.to_bytes()))?)
    }

    fn text(&self) -> String {
        let document = self.document.replica.document();
        document.text_content(document.blocks()[0]).unwrap()
    }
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
    let mut alice = Peer::open(address, target, [1; 16])?;
    let mut bob = Peer::open(address, target, [2; 16])?;
    alice.execute(Command::InsertText("A".into()))?;
    bob.execute(Command::InsertText("B".into()))?;
    alice.receive()?;
    bob.receive()?;
    let result = Documents {
        alice: alice.text(),
        bob: bob.text(),
    };
    alice.socket.close()?;
    bob.socket.close()?;
    Ok(result)
}
