mod replica;

use replica::Register;
use stratalith_sync::{Session, TargetId};

fn main() {
    let target = TargetId([1; 16]);
    let mut alice = Session::new(target, [1; 16], Register::new(1), Register::apply);
    let mut bob = Session::new(target, [2; 16], Register::new(2), Register::apply);
    let alice_write = alice.replica.write(42).unwrap();
    let bob_write = bob.replica.write(17).unwrap();
    let a = alice.publish([alice_write]);
    let b = bob.publish([bob_write]);
    for delta in a.outgoing {
        let report = bob.receive(delta).unwrap();
        assert!(report.rejected.is_empty());
    }
    for delta in b.outgoing {
        let report = alice.receive(delta).unwrap();
        assert!(report.rejected.is_empty());
    }
    println!(
        "Alice: {}\nBob: {}",
        alice.replica.value(),
        bob.replica.value()
    );
}
