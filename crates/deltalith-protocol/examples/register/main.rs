#[path = "../support/register.rs"]
mod register;

use deltalith_protocol::{Session, TargetId};
use register::Register;
use std::io;

#[cfg(any(target_os = "macos", target_os = "linux"))]
fn compact(args: impl Iterator<Item = std::ffi::OsString>) -> io::Result<()> {
    let usage = || {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "expected compact <database-path> <32-digit hex target>",
        )
    };
    let args: Vec<_> = args.collect();
    let [path, hex] = args.as_slice() else {
        return Err(usage());
    };
    let hex = hex.to_str().ok_or_else(usage)?;
    let target = hex.parse::<TargetId>().map_err(|_| usage())?;
    std::fs::metadata(path)?;
    let subsumed = deltalith_store::SqliteStore::open(path)?.compact(target, Register::subsumed)?;
    println!("Compacted {hex}. Removed {subsumed} deltas from replay.");
    Ok(())
}

fn main() -> io::Result<()> {
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    {
        let mut args = std::env::args_os().skip(1);
        if args.next().as_deref() == Some(std::ffi::OsStr::new("compact")) {
            return compact(args);
        }
    }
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
    Ok(())
}
