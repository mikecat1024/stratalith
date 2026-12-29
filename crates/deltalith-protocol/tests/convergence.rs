#[path = "../examples/support/register.rs"]
mod register;

use deltalith_protocol::{Delta, DeltaId, Session, SyncError, TargetId};
#[cfg(any(target_os = "macos", target_os = "linux"))]
use deltalith_protocol::{Message, Relay};
use register::Register;

const TARGET: TargetId = TargetId([3; 16]);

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

#[cfg(any(target_os = "macos", target_os = "linux"))]
struct Exchange {
    downloads: Vec<Delta>,
    uploads: Vec<Delta>,
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
fn subscribe(
    relay: &mut Relay<u8, u8, deltalith_store::SqliteStore>,
    connection: u8,
    session: &Session<Register, &'static str>,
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
