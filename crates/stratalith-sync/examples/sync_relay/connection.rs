use std::{hash::Hash, io};
use stratalith_store::DeltaStore;
use stratalith_sync::{Delivery, Message, Relay};
use stratalith_websocket_server::Message as WebSocketMessage;

#[cfg(target_os = "linux")]
use stratalith_websocket_server::reactor::{Event, PeerId, Reactor};
#[cfg(not(target_os = "linux"))]
use {
    std::{
        net::TcpListener,
        sync::{Arc, Mutex},
        thread::JoinHandle,
    },
    stratalith_websocket_server::{Limits, Sender, accept},
};

fn route<P: Eq + Hash, T: Clone, S: DeltaStore>(
    relay: &mut Relay<P, T, S>,
    peer: P,
    sender: &T,
    message: WebSocketMessage,
) -> io::Result<Vec<Delivery<T>>> {
    let WebSocketMessage::Binary(bytes) = message else {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "expected binary sync message",
        ));
    };
    let incoming =
        Message::from_bytes(&bytes).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
    relay
        .route(peer, sender, incoming)
        .map_err(|e| io::Error::other(e.to_string()))
}

fn deliver<T>(deliveries: Vec<Delivery<T>>, mut send: impl FnMut(T, &WebSocketMessage)) {
    for delivery in deliveries {
        let message = WebSocketMessage::Binary(delivery.message.to_bytes());
        for recipient in delivery.recipients {
            send(recipient, &message);
        }
    }
}

#[cfg(target_os = "linux")]
pub(super) fn handle<S: DeltaStore>(
    event: Event,
    server: &mut Reactor,
    relay: &mut Relay<PeerId, PeerId, S>,
) {
    match event {
        Event::Opened(_) => {}
        Event::Message(id, message) => match route(relay, id, &id, message) {
            Ok(deliveries) => deliver(deliveries, |recipient, message| {
                // A slow recipient can reconnect and replay its missing deltas.
                let _ = server.send(recipient, message);
            }),
            Err(error) => {
                eprintln!("Peer {id:?}: {error}");
                let _ = server.close(id);
            }
        },
        Event::Disconnected(id) => relay.disconnect(&id),
    }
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
            let replies = route(&mut relay.lock().unwrap(), id, &sender, message?)?;
            deliver(replies, |to, message| {
                let _ = to.send(message);
            });
            Ok(())
        });
        relay.lock().unwrap().disconnect(&id);
        if let Err(error) = &result {
            eprintln!("Peer {id}: {error}");
        }
        result
    })
}
