use std::{collections::BTreeSet, ffi::OsString, io, path::PathBuf};
use stratalith_store::{DeltaId, History, SqliteStore, TargetId};

pub(super) fn run(
    mut args: impl Iterator<Item = OsString>,
    policy: impl FnOnce(&History) -> BTreeSet<DeltaId>,
) -> io::Result<()> {
    let usage = || {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "expected compact <database-path> <32-digit hex target>",
        )
    };
    let path = PathBuf::from(args.next().ok_or_else(usage)?);
    let hex = args
        .next()
        .and_then(|arg| arg.into_string().ok())
        .ok_or_else(usage)?;
    if args.next().is_some() || hex.len() != 32 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(usage());
    }
    let mut target = [0; 16];
    for (index, byte) in target.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&hex[2 * index..2 * index + 2], 16).map_err(|_| usage())?;
    }
    std::fs::metadata(&path)?;
    let subsumed = SqliteStore::open(path)?.compact(TargetId(target), policy)?;
    println!("Compacted {hex}. Removed {subsumed} deltas from replay.");
    Ok(())
}
