use deltalith_protocol::{Delivery, Message, batch};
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

pub(super) fn decode(message: WebSocketMessage) -> io::Result<batch::Frame> {
    let WebSocketMessage::Binary(bytes) = message else {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "expected binary sync message",
        ));
    };
    batch::decode(&bytes).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
}

pub(super) struct Outgoing<S> {
    pub recipients: Vec<S>,
    pub bytes: Vec<u8>,
}

pub(super) fn encode<S: Clone>(replies: Vec<Delivery<S>>, replay: bool) -> Vec<Outgoing<S>> {
    if !replay
        || !matches!(
            replies.first(),
            Some(Delivery {
                message: Message::Delta(_),
                ..
            })
        )
    {
        return replies
            .into_iter()
            .map(|d| Outgoing {
                recipients: d.recipients,
                bytes: d.message.to_bytes(),
            })
            .collect();
    }
    // Each replay page belongs to one subscribing peer. The final
    // subscription acknowledgement is a separate page.
    let recipients = replies[0].recipients.clone();
    let mut queue = replies
        .into_iter()
        .map(|delivery| {
            let Message::Delta(delta) = delivery.message else {
                unreachable!("mixed replay page")
            };
            delta
        })
        .collect();
    let mut frames = Vec::new();
    while let Some(bytes) = batch::next(&mut queue) {
        frames.push(Outgoing {
            recipients: recipients.clone(),
            bytes,
        });
    }
    frames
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
            let input = decode(message?)?;
            let replay = matches!(input, batch::Frame::Replay(_));
            let mut route = deltalith_protocol::Route::from(input);
            loop {
                let replies = relay
                    .lock()
                    .unwrap()
                    .route_page(id, &sender, &mut route)
                    .map_err(|e| io::Error::other(e.to_string()))?;
                let Some(replies) = replies else {
                    break;
                };
                for delivery in encode(replies, replay) {
                    let frame = WebSocketMessage::Binary(delivery.bytes);
                    for to in delivery.recipients {
                        let result = to.send(&frame);
                        if replay {
                            result?;
                        }
                    }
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
