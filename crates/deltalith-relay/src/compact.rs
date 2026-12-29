use deltalith_store::{SqliteStore, TargetId};
use std::{ffi::OsString, io};

pub(super) fn run(mut args: impl Iterator<Item = OsString>) -> io::Result<()> {
    let usage = || {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "expected compact <database-path> <32-digit hex target>",
        )
    };
    let path = args.next().ok_or_else(usage)?;
    let hex = args
        .next()
        .and_then(|arg| arg.into_string().ok())
        .ok_or_else(usage)?;
    let target = hex.parse::<TargetId>().map_err(|_| usage())?;
    if args.next().is_some() {
        return Err(usage());
    }
    std::fs::metadata(&path)?;
    // This relay accepts opaque CRDTs. Every replay payload may still be needed.
    let subsumed = SqliteStore::open(path)?.compact(target, |_| Default::default())?;
    println!("Compacted {hex}. Removed {subsumed} deltas from replay.");
    Ok(())
}
