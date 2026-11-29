use std::io;
use std::net::TcpListener;
use std::sync::{Arc, Mutex};
use stratalith_store::DeltaStore;
use stratalith_sync::{Message, Relay};
use stratalith_websocket_server::{
    Connection, Limits, Message as WebSocketMessage, Sender, accept,
};

pub(super) type Routes<S> = Arc<Mutex<Relay<u64, Sender, S>>>;

fn serve<S: DeltaStore>(
    peer: u64,
    connection: &mut Connection,
    routes: &Routes<S>,
) -> io::Result<()> {
    let sender = connection.sender();
    for message in connection {
        let WebSocketMessage::Binary(bytes) = message? else {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "expected binary sync message",
            ));
        };
        let incoming = Message::from_bytes(&bytes).map_err(invalid_data)?;
        let deliveries = routes
            .lock()
            .unwrap()
            .route(peer, &sender, incoming)
            .map_err(|error| io::Error::other(error.to_string()))?;
        for delivery in deliveries {
            let outgoing = WebSocketMessage::Binary(delivery.message.to_bytes());
            for destination in delivery.recipients {
                // A failed writer closes its own connection. Other subscribers
                // still receive the delta and the publisher stays connected.
                let _ = destination.send(&outgoing);
            }
        }
    }
    Ok(())
}

fn invalid_data(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

pub(super) fn accept_peer<S: DeltaStore + Send + 'static>(
    listener: &TcpListener,
    peer: u64,
    routes: Routes<S>,
) -> io::Result<std::thread::JoinHandle<io::Result<()>>> {
    accept(listener, Limits::default(), move |connection| {
        let result = serve(peer, connection, &routes);
        routes.lock().unwrap().disconnect(&peer);
        if let Err(error) = &result {
            eprintln!("Peer {peer}: {error}");
        }
        result
    })
}
