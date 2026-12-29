#[path = "../examples/support/register.rs"]
mod register;

use deltalith_protocol::{Delta, DeltaId, Message, Relay, Session, SyncError, TargetId};
use register::Register;
use stratalith_core::collaboration::{self, DocumentSession};
use stratalith_core::{Affinity, BlockSpan, Command, EditorEngine, TextBlockPosition, builder};

const TARGET: TargetId = TargetId([3; 16]);

fn editor(writer: u8) -> DocumentSession {
    let document = builder::document([builder::paragraph([])]).unwrap();
    let position = TextBlockPosition {
        block: document.blocks()[0],
        offset: 0,
        affinity: Affinity::Downstream,
    };
    let editor = EditorEngine::new(document, BlockSpan::caret(position)).unwrap();
    collaboration::share(editor, TARGET, [writer; 16]).unwrap()
}

fn edit(peer: &mut DocumentSession, command: Command) -> Vec<Delta> {
    let changes = collaboration::execute(peer, command, peer.replica.selection(), None).unwrap();
    assert!(changes.received.rejected.is_empty());
    changes.outgoing
}

fn insert(session: &mut DocumentSession, text: &str) -> Delta {
    let [delta] = edit(session, Command::InsertText(text.into()))
        .try_into()
        .unwrap();
    delta
}

fn text(peer: &DocumentSession) -> String {
    let doc = peer.replica.document();
    doc.text_content(doc.blocks()[0]).unwrap()
}

#[test]
fn reversed_causal_chain_and_duplicate_deliveries_converge_with_a_concurrent_edit() {
    let mut alice = editor(1);
    let mut bob = editor(2);
    let a = insert(&mut alice, "A");
    let b = insert(&mut alice, "B");
    let c = insert(&mut alice, "C");
    let x = insert(&mut bob, "X");

    let mut applied = Vec::new();
    for delta in [c.clone(), c, b.clone(), a.clone(), a, b] {
        let report = bob.receive(delta).unwrap();

        assert!(report.rejected.is_empty());
        applied.push(report.applied);
    }
    let imported = alice.receive(x).unwrap();

    assert_eq!(applied, [0, 0, 0, 3, 0, 0]);
    assert_eq!(imported.applied, 1);
    assert_eq!(text(&alice), text(&bob));
    assert!(matches!(text(&alice).as_str(), "ABCX" | "XABC"));
}

#[test]
fn local_undo_is_published_without_echoing_the_remote_edit() {
    let mut alice = editor(1);
    let mut bob = editor(2);
    let a = insert(&mut alice, "A");
    let b = insert(&mut bob, "B");
    assert_eq!(alice.receive(b).unwrap().applied, 1);
    assert_eq!(bob.receive(a).unwrap().applied, 1);

    let undo = edit(&mut alice, Command::Undo);
    let [undo] = undo.try_into().unwrap();
    let report = bob.receive(undo).unwrap();

    assert_eq!(report.applied, 1);
    assert_eq!(text(&alice), "B");
    assert_eq!(text(&bob), "B");
}

#[test]
fn a_shortcut_publishes_both_the_typed_marker_and_its_conversion() {
    let mut alice = editor(1);
    let mut bob = editor(2);

    let updates = edit(&mut alice, Command::InsertText("# ".into()));
    let [marker, conversion] = updates.try_into().unwrap();
    let deferred = bob.receive(conversion).unwrap();
    let resolved = bob.receive(marker).unwrap();

    assert_eq!(deferred.applied, 0);
    assert_eq!(resolved.applied, 2);
    assert!(resolved.rejected.is_empty());
    let document = bob.replica.document();
    assert!(matches!(
        document.node(document.blocks()[0]).unwrap().kind(),
        stratalith_core::NodeKind::Heading(_)
    ));
}

#[test]
fn a_register_converges_with_concurrent_older_and_replayed_writes() {
    let mut alice = Session::new(TARGET, [1; 16], Register::new(1), Register::apply);
    let mut bob = Session::new(TARGET, [2; 16], Register::new(2), Register::apply);
    let outgoing = |sync: &mut Session<Register, _>, value| {
        let write = sync.replica.write(value).unwrap();
        let [delta] = sync.publish([write]).outgoing.try_into().unwrap();
        delta
    };
    let old = outgoing(&mut alice, 30);
    let latest = outgoing(&mut alice, 10);
    let concurrent = outgoing(&mut bob, 20);

    let local_values = [alice.replica.value(), bob.replica.value()];
    let retained = alice.receive(concurrent).unwrap();
    let replaced = bob.receive(latest.clone()).unwrap();
    let stale = bob.receive(old).unwrap();
    let duplicate = bob.receive(latest).unwrap();

    assert_eq!(local_values, [10, 20]);
    assert_eq!(
        [
            retained.applied,
            replaced.applied,
            stale.applied,
            duplicate.applied
        ],
        [0, 1, 0, 0]
    );
    assert_eq!(alice.replica.value(), 10);
    assert_eq!(bob.replica.value(), alice.replica.value());
}

#[test]
fn wrong_target_is_rejected_before_applying_or_queueing_its_delta() {
    let delta = Delta {
        target: TargetId([4; 16]),
        id: DeltaId {
            writer: [1; 16],
            sequence: 0,
        },
        payload: Register::new(1).write(9).unwrap(),
    };
    let mut other = Session::new(TARGET, [2; 16], (), |_, _| -> Result<_, ()> {
        panic!("wrong target reached replica")
    });

    let received = other.receive(delta);

    assert!(matches!(received, Err(SyncError::WrongTarget)));
}

/// Capture the payloads selected by each side before they reach the transport.
/// A test can then drop the connection at a particular delivery.
struct Exchange {
    downloads: Vec<Delta>,
    uploads: Vec<Delta>,
}

fn subscribe<R, E, S: deltalith_store::DeltaStore>(
    relay: &mut Relay<u8, u8, S>,
    connection: u8,
    session: &Session<R, E>,
) -> Exchange {
    let mut deliveries = relay
        .route(connection, &connection, session.subscribe())
        .unwrap();
    let ack = deliveries.pop().unwrap();
    assert_eq!(ack.recipients, [connection]);
    let Message::Subscribed(request) = ack.message else {
        panic!("expected subscription response")
    };
    let downloads = deliveries
        .into_iter()
        .map(|delivery| {
            assert_eq!(delivery.recipients, [connection]);
            let Message::Delta(delta) = delivery.message else {
                panic!("expected replay delta")
            };
            delta
        })
        .collect();
    Exchange {
        downloads,
        uploads: session.backfill(&request).unwrap(),
    }
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
fn compacted_register_replay_preserves_offline_writes_and_future_merges() {
    use deltalith_store::SqliteStore;
    let path =
        std::env::temp_dir().join(format!("deltalith-register-{}.sqlite3", std::process::id()));
    let mut store = SqliteStore::open(&path).unwrap();
    let mut relay = Relay::with_store(SqliteStore::open(&path).unwrap());
    let peer = |writer| Session::new(TARGET, [writer; 16], Register::new(writer), Register::apply);
    let mut alice = peer(1);
    let mut offline = peer(2);
    let mut reference = peer(3);
    let mut fresh = peer(3);
    let write = |session: &mut Session<Register, _>, value| {
        let bytes = session.replica.write(value).unwrap();
        session.publish([bytes]).outgoing.pop().unwrap()
    };
    subscribe(&mut relay, 1, &alice);
    let first = write(&mut alice, 10);
    let middle = write(&mut alice, 20);
    let latest = write(&mut alice, 30);
    let _ = offline.receive(first.clone()).unwrap();
    let x = write(&mut offline, 80);
    let y = write(&mut offline, 90);
    for delta in [latest.clone(), first, middle] {
        let _ = relay.route(1, &1, Message::Delta(delta)).unwrap();
    }
    for delta in subscribe(&mut relay, 3, &reference).downloads {
        let _ = reference.receive(delta).unwrap();
    }
    relay.disconnect(&3);

    let retired = store.compact(TARGET, Register::subsumed).unwrap();
    let replay = subscribe(&mut relay, 4, &fresh);
    for delta in &replay.downloads {
        let _ = fresh.receive(delta.clone()).unwrap();
    }
    let restored_value = fresh.replica.value();
    let reconnect = subscribe(&mut relay, 2, &offline);
    for delta in &reconnect.downloads {
        let _ = offline.receive(delta.clone()).unwrap();
    }
    for delta in &reconnect.uploads {
        let _ = relay.route(2, &2, Message::Delta(delta.clone())).unwrap();
        let _ = reference.receive(delta.clone()).unwrap();
        let _ = fresh.receive(delta.clone()).unwrap();
    }
    let second = store.compact(TARGET, Register::subsumed).unwrap();
    let repeat = store.compact(TARGET, Register::subsumed).unwrap();
    let settled = subscribe(&mut relay, 2, &offline);
    let merged = [
        reference.replica.value(),
        fresh.replica.value(),
        offline.replica.value(),
    ];
    let next = write(&mut fresh, 42);
    let expected = write(&mut reference, 42);
    let _ = relay.route(4, &4, Message::Delta(next.clone())).unwrap();
    let subsequent = subscribe(&mut relay, 2, &offline);
    drop(relay);
    drop(store);
    std::fs::remove_file(path).unwrap();

    assert_eq!(retired, 2);
    assert_eq!(replay.downloads, std::slice::from_ref(&latest));
    assert_eq!(restored_value, 30);
    assert_eq!(reconnect.downloads, [latest]);
    assert_eq!(reconnect.uploads, [x, y]);
    assert_eq!(merged, [90; 3]);
    assert_eq!((second, repeat), (2, 0));
    assert!(settled.downloads.is_empty() && settled.uploads.is_empty());
    assert_eq!(next, expected);
    assert_eq!(subsequent.downloads, [next]);
    assert!(subsequent.uploads.is_empty());
}

#[test]
fn unknown_or_ambiguous_register_histories_retain_every_delta() {
    let target = TARGET;
    let mut alice = Session::new(target, [1; 16], Register::new(1), Register::apply);
    let write = alice.replica.write(10).unwrap();
    let conflict = Register::new(1).write(12).unwrap();
    for suspect in [conflict, vec![0xff]] {
        let history = alice
            .publish([write.clone(), suspect])
            .outgoing
            .into_iter()
            .map(|delta| (delta.id, delta.payload))
            .collect();

        let obsolete = Register::subsumed(&history);

        assert!(obsolete.is_empty());
    }
}

fn forward(
    relay: &mut Relay<u8, u8>,
    sender: u8,
    recipient: u8,
    session: &mut DocumentSession,
    delta: Delta,
) {
    let [delivery] = relay
        .route(sender, &sender, Message::Delta(delta))
        .unwrap()
        .try_into()
        .ok()
        .unwrap();
    assert_eq!(delivery.recipients, [recipient]);
    let Message::Delta(delta) = delivery.message else {
        panic!("expected forwarded delta")
    };
    let report = session.receive(delta).unwrap();
    assert!(report.rejected.is_empty());
}

#[test]
fn reconnect_after_partial_download_and_upload_exchanges_only_the_remaining_deltas() {
    let mut relay = Relay::default();
    let mut alice = editor(1);
    let mut bob = editor(2);
    subscribe(&mut relay, 1, &alice);
    subscribe(&mut relay, 2, &bob);
    let a = insert(&mut alice, "A");
    let b = insert(&mut alice, "B");
    let c = insert(&mut alice, "C");
    forward(&mut relay, 1, 2, &mut bob, c);
    relay.disconnect(&2);
    for delta in [&a, &b] {
        let _ = relay.route(1, &1, Message::Delta(delta.clone())).unwrap();
    }
    let x = insert(&mut bob, "X");
    let y = insert(&mut bob, "Y");

    let first = subscribe(&mut relay, 3, &bob);
    let deferred = bob.pending_count();
    let _ = bob.receive(first.downloads[0].clone()).unwrap();
    relay.disconnect(&3);

    let second = subscribe(&mut relay, 4, &bob);
    let resolved = bob.receive(second.downloads[0].clone()).unwrap();
    forward(&mut relay, 4, 1, &mut alice, second.uploads[0].clone());
    relay.disconnect(&4);

    let third = subscribe(&mut relay, 5, &bob);
    forward(&mut relay, 5, 1, &mut alice, third.uploads[0].clone());
    relay.disconnect(&5);
    let settled = subscribe(&mut relay, 6, &bob);

    assert_eq!(first.downloads, [a, b.clone()]);
    assert_eq!(first.uploads, [x.clone(), y.clone()]);
    assert_eq!(deferred, 1);
    assert_eq!(second.downloads, [b]);
    assert_eq!(second.uploads, [x, y.clone()]);
    assert_eq!(resolved.applied, 2);
    assert!(third.downloads.is_empty());
    assert_eq!(third.uploads, [y]);
    assert!(settled.downloads.is_empty());
    assert!(settled.uploads.is_empty());
    assert_eq!(alice.subscribe(), bob.subscribe());
    assert_eq!(text(&alice), text(&bob));
    assert!(matches!(text(&bob).as_str(), "ABCXY" | "XYABC"));
}
