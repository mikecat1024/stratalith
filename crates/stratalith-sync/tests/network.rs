#![cfg(any(target_os = "macos", target_os = "linux"))]

#[path = "../examples/sync_relay/connection.rs"]
mod connection;
#[path = "../examples/sync_editors/document.rs"]
mod document;
#[path = "../examples/sync_editors/exchange.rs"]
mod exchange;

use std::{net::TcpListener, sync::mpsc, thread, time::Duration};

#[test]
fn concurrent_document_edits_converge_through_the_websocket_relay() {
    let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    let address = listener.local_addr().unwrap().to_string();
    let server = thread::spawn(move || {
        let routes = connection::Routes::default();
        let alice = connection::accept_peer(&listener, 1, routes.clone()).unwrap();
        let bob = connection::accept_peer(&listener, 2, routes).unwrap();
        alice.join().unwrap().unwrap();
        bob.join().unwrap().unwrap();
    });
    let (tx, rx) = mpsc::channel();

    thread::spawn(move || {
        tx.send(exchange::edit_concurrently(&address).map_err(|e| e.to_string()))
            .unwrap()
    });
    let documents = rx.recv_timeout(Duration::from_secs(10)).unwrap().unwrap();
    server.join().unwrap();

    assert_eq!(documents.alice, documents.bob);
    assert!(matches!(documents.alice.as_str(), "AB" | "BA"));
}
