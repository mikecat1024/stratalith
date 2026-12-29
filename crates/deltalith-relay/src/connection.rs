use deltalith_protocol::Message;
use std::io;
use websocket_server::Message as WebSocketMessage;

#[cfg(not(target_os = "linux"))]
use {
    deltalith_protocol::Relay,
    deltalith_store::DeltaStore,
    std::{
        net::TcpListener,
        sync::{Arc, Mutex},
        thread::JoinHandle,
    },
    websocket_server::{Limits, Sender, accept},
};

pub(super) fn decode(message: WebSocketMessage) -> io::Result<Message> {
    let WebSocketMessage::Binary(bytes) = message else {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "expected binary sync message",
        ));
    };
    Message::from_bytes(&bytes).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
}

#[cfg(not(target_os = "linux"))]
pub(super) fn accept_peer<S: DeltaStore + Send + 'static>(
    listener: &TcpListener,
    id: u64,
    relay: Arc<Mutex<Relay<u64, Sender, S>>>,
) -> io::Result<JoinHandle<io::Result<()>>> {
    accept(listener, Limits::default(), move |connection| {
        let sender = connection.sender();
        let result = connection.try_for_each(|message| {
            let incoming = decode(message?)?;
            let replies = relay
                .lock()
                .unwrap()
                .route(id, &sender, incoming)
                .map_err(|e| io::Error::other(e.to_string()))?;
            for delivery in replies {
                let frame = WebSocketMessage::Binary(delivery.message.to_bytes());
                for to in delivery.recipients {
                    let _ = to.send(&frame);
                }
            }
            Ok(())
        });
        relay.lock().unwrap().disconnect(&id);
        if let Err(error) = &result {
            eprintln!("Peer {id}: {error}");
        }
        result
    })
}
