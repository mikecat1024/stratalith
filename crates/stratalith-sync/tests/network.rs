#![cfg(any(target_os = "macos", target_os = "linux"))]

#[path = "../examples/sync_relay/connection.rs"]
mod connection;
#[path = "../examples/sync_editors/document.rs"]
mod document;
#[path = "../examples/sync_editors/exchange.rs"]
mod exchange;

use std::{net::TcpListener, sync::mpsc, thread, time::Duration};
use stratalith_sync::{Message, TargetId};

fn over_websocket<T: Send + 'static>(
    connections: u64,
    run: impl FnOnce(&str) -> Result<T, Box<dyn std::error::Error>> + Send + 'static,
) -> T {
    let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    let address = listener.local_addr().unwrap().to_string();
    let server = thread::spawn(move || {
        let routes = connection::Routes::default();
        let peers: Vec<_> = (0..connections)
            .map(|id| connection::accept_peer(&listener, id, routes.clone()).unwrap())
            .collect();
        for peer in peers {
            peer.join().unwrap().unwrap();
        }
    });
    let (tx, rx) = mpsc::channel();
    thread::spawn(move || tx.send(run(&address).map_err(|e| e.to_string())).unwrap());
    let result = rx.recv_timeout(Duration::from_secs(10)).unwrap().unwrap();
    server.join().unwrap();
    result
}

#[test]
fn concurrent_document_edits_converge_through_the_websocket_relay() {
    let documents = over_websocket(2, exchange::edit_concurrently);

    assert_eq!(documents.alice, documents.bob);
    assert!(matches!(documents.alice.as_str(), "AB" | "BA"));
}

#[test]
fn disconnected_editors_exchange_their_independent_changes_on_new_connections() {
    let target = TargetId([1; 16]);
    let mut alice = exchange::editor(target, [1; 16]).unwrap();
    let mut bob = exchange::editor(target, [2; 16]).unwrap();

    let documents = over_websocket(5, move |address| {
        let alice_socket = exchange::Socket::open(address, &mut alice)?;
        let mut bob_socket = exchange::Socket::open(address, &mut bob)?;
        for delta in exchange::edit(&mut alice, "S")? {
            alice_socket.send(Message::Delta(delta))?;
        }
        bob_socket.receive(&mut bob)?;
        alice_socket.close()?;
        bob_socket.close()?;

        exchange::edit(&mut alice, "A")?;
        exchange::edit(&mut bob, "B")?;
        // Each close handshake completes after the relay processes the upload.
        // The two writers never need to be connected at the same time again.
        exchange::Socket::open(address, &mut alice)?.close()?;
        exchange::Socket::open(address, &mut bob)?.close()?;
        exchange::Socket::open(address, &mut alice)?.close()?;
        Ok(exchange::Documents {
            alice: exchange::text(&alice),
            bob: exchange::text(&bob),
        })
    });

    assert_eq!(documents.alice, documents.bob);
    assert!(matches!(documents.bob.as_str(), "SAB" | "SBA"));
}
