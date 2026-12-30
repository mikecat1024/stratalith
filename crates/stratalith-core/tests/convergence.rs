#![cfg(feature = "collaboration")]

use deltalith_protocol::{Delta, Message, Relay, RelayReply, TargetId};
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

    let reports =
        [c.clone(), c, b.clone(), a.clone(), a, b].map(|delta| bob.receive(delta).unwrap());
    let imported = alice.receive(x).unwrap();

    assert!(reports.iter().all(|report| report.rejected.is_empty()));
    assert_eq!(reports.map(|report| report.applied), [0, 0, 0, 3, 0, 0]);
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
    let imported_by_alice = alice.receive(b).unwrap();
    let imported_by_bob = bob.receive(a).unwrap();

    let undo = edit(&mut alice, Command::Undo);
    let [undo] = undo.try_into().unwrap();
    let report = bob.receive(undo).unwrap();

    assert_eq!(imported_by_alice.applied, 1);
    assert_eq!(imported_by_bob.applied, 1);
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

/// Capture the payloads selected by each side before they reach the transport.
/// A test can then drop the connection at a particular delivery.
struct Exchange {
    downloads: Vec<Delta>,
    uploads: Vec<Delta>,
}

fn subscribe(relay: &mut Relay<u8, u8>, connection: u8, session: &mut DocumentSession) -> Exchange {
    let mut replies = relay
        .route(connection, &connection, session.subscribe())
        .unwrap()
        .into_iter();
    let ack = replies.next_back().unwrap();
    assert_eq!(ack.recipients, [connection]);
    let RelayReply::Subscribed(uploads) = session.receive_message(ack.message).unwrap() else {
        panic!("expected subscription response")
    };
    let downloads = replies
        .map(|reply| {
            assert_eq!(reply.recipients, [connection]);
            let Message::Delta(delta) = reply.message else {
                panic!("expected replay delta")
            };
            delta
        })
        .collect();
    Exchange { downloads, uploads }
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
    subscribe(&mut relay, 1, &mut alice);
    subscribe(&mut relay, 2, &mut bob);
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

    let first = subscribe(&mut relay, 3, &mut bob);
    let deferred = bob.pending_count();
    let _ = bob.receive(first.downloads[0].clone()).unwrap();
    relay.disconnect(&3);

    let second = subscribe(&mut relay, 4, &mut bob);
    let resolved = bob.receive(second.downloads[0].clone()).unwrap();
    forward(&mut relay, 4, 1, &mut alice, second.uploads[0].clone());
    relay.disconnect(&4);

    let third = subscribe(&mut relay, 5, &mut bob);
    forward(&mut relay, 5, 1, &mut alice, third.uploads[0].clone());
    relay.disconnect(&5);
    let settled = subscribe(&mut relay, 6, &mut bob);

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

#[test]
fn reopened_session_uploads_only_unsent_edits_with_their_original_delta_ids() {
    let mut relay = Relay::default();
    let mut alice = editor(1);
    let mut bob = editor(2);
    subscribe(&mut relay, 1, &mut alice);
    subscribe(&mut relay, 2, &mut bob);
    let first = insert(&mut alice, "A");
    forward(&mut relay, 1, 2, &mut bob, first);
    let second = insert(&mut bob, "B");
    forward(&mut relay, 2, 1, &mut alice, second);
    relay.disconnect(&1);
    let offline = insert(&mut alice, "C");
    let saved = alice.replica.snapshot();

    let editor = EditorEngine::from_snapshot(&saved).unwrap();
    let mut reopened = collaboration::open_session(editor, TARGET);
    let exchange = subscribe(&mut relay, 3, &mut reopened);

    assert_eq!(reopened.subscribe(), alice.subscribe());
    assert!(exchange.downloads.is_empty());
    assert_eq!(exchange.uploads, [offline]);
}
