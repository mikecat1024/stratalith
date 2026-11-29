#[path = "../examples/register/replica.rs"]
mod register;

use register::Register;
use stratalith_sync::{Delta, Session, TargetId, WrongTarget};

const TARGET: TargetId = TargetId([3; 16]);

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
