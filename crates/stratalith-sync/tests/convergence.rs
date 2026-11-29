#[path = "../examples/sync_editors/document.rs"]
mod document;
#[path = "../examples/register/replica.rs"]
mod register;

use document::DocumentPeer;
use register::Register;
use stratalith_core::{Affinity, BlockSpan, Command, EditorEngine, TextBlockPosition, builder};
use stratalith_sync::{Delta, Session, TargetId, WrongTarget};

const TARGET: TargetId = TargetId([3; 16]);

fn editor(writer: u8) -> DocumentPeer {
    let document = builder::document([builder::paragraph([])]).unwrap();
    let position = TextBlockPosition {
        block: document.blocks()[0],
        offset: 0,
        affinity: Affinity::Downstream,
    };
    let editor = EditorEngine::new(document, BlockSpan::caret(position)).unwrap();
    document::share(editor, TARGET, [writer; 16]).unwrap()
}

fn edit(peer: &mut DocumentPeer, command: Command) -> Vec<Delta> {
    let changes = document::dispatch(peer, command).unwrap();
    assert!(changes.received.rejected.is_empty());
    changes.outgoing
}

fn insert(session: &mut DocumentPeer, text: &str) -> Delta {
    let [delta] = edit(session, Command::InsertText(text.into()))
        .try_into()
        .unwrap();
    delta
}

fn text(peer: &DocumentPeer) -> String {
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
    let mut alice = Session::new(TARGET, Register::new(1), Register::apply);
    let mut bob = Session::new(TARGET, Register::new(2), Register::apply);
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
        payload: Register::new(1).write(9).unwrap(),
    };
    let mut other = Session::new(TARGET, (), |_, _| -> Result<_, ()> {
        panic!("wrong target reached replica")
    });

    let received = other.receive(delta);

    assert!(matches!(received, Err(WrongTarget)));
}
