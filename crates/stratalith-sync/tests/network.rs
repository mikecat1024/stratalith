#![cfg(any(target_os = "macos", target_os = "linux"))]

#[path = "../examples/sync_relay/connection.rs"]
mod connection;
#[path = "../examples/sync_editors/document.rs"]
mod document;
#[path = "../examples/sync_editors/exchange.rs"]
mod exchange;
#[cfg(target_os = "linux")]
#[path = "../examples/sync_relay/workers.rs"]
mod workers;

use std::{net::TcpListener, sync::mpsc, thread, time::Duration};
use stratalith_store::{DeltaStore, MemoryStore, SqliteStore};
use stratalith_sync::{Message, TargetId};

fn over_websocket<S: DeltaStore + Send + 'static, T: Send + 'static>(
    stores: Vec<S>,
    _connections: u64,
    run: impl FnOnce(&str) -> Result<T, Box<dyn std::error::Error>> + Send + 'static,
) -> T {
    let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    let address = listener.local_addr().unwrap().to_string();
    #[cfg(target_os = "linux")]
    let pool = workers::Pool::new(listener, stores).unwrap();
    #[cfg(target_os = "linux")]
    let shutdown = pool.shutdown();
    #[cfg(target_os = "linux")]
    let server = thread::spawn(move || pool.run().unwrap());
    #[cfg(not(target_os = "linux"))]
    let server = thread::spawn(move || {
        use std::sync::{Arc, Mutex};
        let store = stores.into_iter().next().unwrap();
        let routes = Arc::new(Mutex::new(stratalith_sync::Relay::with_store(store)));
        let peers: Vec<_> = (0.._connections)
            .map(|id| connection::accept_peer(&listener, id, routes.clone()).unwrap())
            .collect();
        for peer in peers {
            peer.join().unwrap().unwrap();
        }
    });
    let (tx, rx) = mpsc::channel();
    thread::spawn(move || tx.send(run(&address).map_err(|e| e.to_string())).unwrap());
    let result = rx.recv_timeout(Duration::from_secs(15));
    #[cfg(target_os = "linux")]
    shutdown();
    let result = result.unwrap().unwrap();
    server.join().unwrap();
    result
}

#[test]
fn concurrent_document_edits_converge_to_the_same_text_across_worker_counts() {
    #[cfg(target_os = "linux")]
    let counts = [1, 2, 4];
    #[cfg(not(target_os = "linux"))]
    let counts = [1];

    let documents = counts.map(|count| {
        over_websocket(
            (0..count).map(|_| MemoryStore::default()).collect(),
            2,
            exchange::edit_concurrently,
        )
    });

    assert!(matches!(documents[0].alice.as_str(), "AB" | "BA"));
    assert!(
        documents
            .iter()
            .all(|pair| pair.alice == documents[0].alice && pair.bob == documents[0].alice)
    );
}

#[test]
fn disconnected_editors_exchange_their_independent_changes_on_new_connections() {
    let target = TargetId([1; 16]);
    let mut alice = exchange::editor(target, [1; 16]).unwrap();
    let mut bob = exchange::editor(target, [2; 16]).unwrap();

    let documents = over_websocket(
        vec![MemoryStore::default(), MemoryStore::default()],
        5,
        move |address| {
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
        },
    );

    assert_eq!(documents.alice, documents.bob);
    assert!(matches!(documents.bob.as_str(), "SAB" | "SBA"));
}

#[test]
fn restarting_the_sqlite_relay_replays_missing_deltas_and_backfills_offline_edits() {
    let path =
        std::env::temp_dir().join(format!("stratalith-network-{}.sqlite3", std::process::id()));
    let target = TargetId([42; 16]);
    let mut alice = exchange::editor(target, [1; 16]).unwrap();
    let mut bob = exchange::editor(target, [2; 16]).unwrap();
    let mut bob = over_websocket(vec![SqliteStore::open(&path).unwrap()], 2, move |address| {
        let mut writer = exchange::Socket::open(address, &mut alice)?;
        let mut reader = exchange::Socket::open(address, &mut bob)?;
        let first = exchange::edit(&mut alice, "S")?.pop().unwrap();
        writer.send(Message::Delta(first.clone()))?;
        reader.receive(&mut bob)?;
        reader.close()?;
        let first_ack = writer.read()?;
        // A publisher may retry after losing the original commit confirmation.
        writer.send(Message::Delta(first.clone()))?;
        let retry_ack = writer.read()?;
        let last = exchange::edit(&mut alice, "A")?.pop().unwrap();
        writer.send(Message::Delta(last.clone()))?;
        let last_ack = writer.read()?;
        writer.close()?;
        assert_eq!(
            first_ack,
            Message::Persisted {
                target,
                id: first.id
            }
        );
        assert_eq!(retry_ack, first_ack);
        assert_eq!(
            last_ack,
            Message::Persisted {
                target,
                id: last.id
            }
        );
        Ok(bob)
    });
    exchange::edit(&mut bob, "B").unwrap();

    SqliteStore::open(&path)
        .unwrap()
        .compact(target, |_| Default::default())
        .unwrap();
    let documents = over_websocket(
        (0..3).map(|_| SqliteStore::open(&path).unwrap()).collect(),
        2,
        move |address| {
            exchange::Socket::open(address, &mut bob)?.close()?;
            let mut fresh = exchange::editor(target, [3; 16])?;
            exchange::Socket::open(address, &mut fresh)?.close()?;
            Ok([exchange::text(&bob), exchange::text(&fresh)])
        },
    );
    std::fs::remove_file(path).unwrap();

    assert_eq!(documents[0], documents[1]);
    assert!(matches!(documents[0].as_str(), "SAB" | "SBA"));
}

#[test]
fn simultaneous_writers_receive_every_other_edit_and_converge() {
    let writers = b'A'..=b'Z';
    let count = writers.len();
    let target = TargetId([18; 16]);
    let path =
        std::env::temp_dir().join(format!("stratalith-fanout-{}.sqlite3", std::process::id()));
    let stores = (0..4).map(|_| SqliteStore::open(&path).unwrap()).collect();

    let replicas = over_websocket(stores, count as u64, move |address| {
        let subscribed = std::sync::Barrier::new(count);
        let results = thread::scope(|scope| {
            let workers: Vec<_> = writers
                .map(|writer| {
                    let subscribed = &subscribed;
                    scope.spawn(move || {
                        let mut editor = exchange::editor(target, [writer; 16]).unwrap();
                        let mut socket = exchange::Socket::open(address, &mut editor).unwrap();
                        subscribed.wait();
                        for delta in
                            exchange::edit(&mut editor, &char::from(writer).to_string()).unwrap()
                        {
                            socket.send(Message::Delta(delta)).unwrap();
                        }
                        for _ in 1..count {
                            socket.receive(&mut editor).unwrap();
                        }
                        socket.close().unwrap();
                        exchange::text(&editor)
                    })
                })
                .collect();
            workers
                .into_iter()
                .map(|worker| worker.join().unwrap())
                .collect::<Vec<_>>()
        });
        Ok(results)
    });
    std::fs::remove_file(path).unwrap();

    assert!(replicas.iter().all(|text| text == &replicas[0]));
    let mut letters = replicas[0].as_bytes().to_vec();
    letters.sort_unstable();
    assert_eq!(letters, (b'A'..=b'Z').collect::<Vec<_>>());
}
