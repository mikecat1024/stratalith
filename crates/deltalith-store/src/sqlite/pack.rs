//! A pack covers at most 256 sequence numbers of one writer. Gaps remain
//! available for late arrivals. Adjacent payloads share up to 255 prefix bytes.
use super::{Connection, receipt, visit_records};
use crate::{Delta, DeltaId, History, PutOutcome, TargetId};
use std::{collections::BTreeSet, io};

// Large replay payloads remain standalone so looking up one ID never reads
// a pack larger than about 16 MiB, even with 256 unrelated payloads.
const MAX_PACKED_PAYLOAD: usize = 64 * 1024;

fn start(sequence: u64) -> u64 {
    sequence & !255
}

pub(super) const DENSE: &[u8] = &[0, 3];

fn pack_page(rows: &[Vec<u8>]) -> Vec<u8> {
    if let Some(data) = crate::page::encode(rows) {
        let mut page = DENSE.to_vec();
        page.extend(data);
        return page;
    }
    let mut packed = Vec::new();
    for (i, row) in rows.iter().enumerate() {
        let previous = if i == 0 { &[][..] } else { &rows[i - 1] };
        append(&mut packed, i as u64, false, row, previous);
    }
    packed
}

fn append(out: &mut Vec<u8>, sequence: u64, subsumed: bool, bytes: &[u8], previous: &[u8]) {
    let prefix = bytes
        .iter()
        .zip(previous)
        .take(255)
        .take_while(|(a, b)| a == b)
        .count();
    let suffix = &bytes[prefix..];
    let packed = if subsumed {
        None
    } else {
        crate::compression::compress(suffix)
    };
    let flag = if packed.is_some() {
        2
    } else {
        u8::from(subsumed)
    };
    let suffix = packed.as_deref().unwrap_or(suffix);
    // SQLite limits each BLOB to at most i32::MAX bytes.
    out.extend([sequence as u8, flag, prefix as u8]);
    out.extend((suffix.len() as u32).to_be_bytes());
    out.extend_from_slice(suffix);
}

// On the common sequential write path, fold just the completed page into
// a pack in the insertion transaction. No database-wide scan or VACUUM.
pub(super) fn seal_page(db: &mut Connection, delta: &Delta) -> io::Result<()> {
    let end = delta.id.sequence;
    if end as u8 != u8::MAX {
        return Ok(());
    }
    let base = start(end).to_be_bytes();
    let last = end.to_be_bytes();
    let limit = MAX_PACKED_PAYLOAD.to_string();
    let keys: &[&[u8]] = &[
        &delta.target.0,
        &delta.id.writer,
        &base,
        &last,
        limit.as_bytes(),
    ];
    let mut payloads = Vec::new();
    {
        let mut rows = db.prepare(
            c"SELECT payload, raw_size FROM deltas WHERE target=?1 AND writer=?2
            AND sequence BETWEEN ?3 AND ?4 AND max(length(payload),raw_size)<=CAST(?5 AS INTEGER)
            ORDER BY sequence",
            keys,
        )?;
        for _ in 0..=u8::MAX {
            // A hole, oversized payload or prior partial compaction leaves
            // the remaining records for explicit compaction.
            let Some(row) = rows.next()? else {
                return Ok(());
            };
            let bytes = super::decode_payload(row.blob(0)?, row.integer(1)?)?;
            payloads.push(bytes.into_owned());
        }
    }
    let packed = pack_page(&payloads);
    db.execute(
        c"INSERT INTO packs (target,writer,start,records) VALUES (?1,?2,?3,?4)",
        &[keys[0], keys[1], keys[2], &packed],
    )?;
    db.execute(
        c"DELETE FROM deltas WHERE target=?1 AND writer=?2 AND sequence BETWEEN ?3 AND ?4",
        &keys[..4],
    )
}

pub(super) fn compact(
    db: &mut Connection,
    target: TargetId,
    subsumed: impl FnOnce(&History) -> BTreeSet<DeltaId>,
) -> io::Result<usize> {
    let mut replay = History::new();
    let mut receipts = History::new();
    visit_records(
        db,
        target,
        None,
        |_| false,
        |id, covered, bytes| {
            let records = if covered { &mut receipts } else { &mut replay };
            records.insert(id, bytes.to_vec());
        },
    )?;
    let covered = subsumed(&replay);
    let count = covered.len();
    for id in covered {
        let bytes = replay.remove(&id).ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidInput,
                "compaction selected an unknown delta",
            )
        })?;
        if bytes.len() > MAX_PACKED_PAYLOAD {
            db.execute(
                c"DELETE FROM deltas WHERE target = ?1 AND writer = ?2 AND sequence = ?3",
                &[&target.0, &id.writer, &id.sequence.to_be_bytes()],
            )?;
        }
        receipts.insert(id, receipt::for_payload(&bytes).into_owned());
    }
    replay.retain(|_, payload| payload.len() <= MAX_PACKED_PAYLOAD);
    let covered: BTreeSet<_> = receipts.keys().copied().collect();
    replay.append(&mut receipts);
    let mut records = replay.into_iter().peekable();
    while let Some(&(first, _)) = records.peek() {
        let base = start(first.sequence);
        let mut offsets = Vec::new();
        let mut rows = Vec::new();
        while let Some((id, bytes)) =
            records.next_if(|(id, _)| id.writer == first.writer && start(id.sequence) == base)
        {
            offsets.push(id);
            rows.push(bytes);
        }
        let packed = if rows.len() == 256 && offsets.iter().all(|id| !covered.contains(id)) {
            pack_page(&rows)
        } else {
            let mut packed = Vec::new();
            let mut previous = &[][..];
            for (id, row) in offsets.iter().zip(&rows) {
                append(
                    &mut packed,
                    id.sequence,
                    covered.contains(id),
                    row,
                    previous,
                );
                previous = row;
            }
            packed
        };
        db.execute(
            c"INSERT INTO packs (target, writer, start, records) VALUES (?1, ?2, ?3, ?4)
              ON CONFLICT(target, writer, start) DO UPDATE SET records = excluded.records
              WHERE records != excluded.records",
            &[&target.0, &first.writer, &base.to_be_bytes(), &packed],
        )?;
    }
    db.execute(
        c"DELETE FROM deltas WHERE target = ?1 AND max(length(payload), raw_size) <= CAST(?2 AS INTEGER)",
        &[&target.0, MAX_PACKED_PAYLOAD.to_string().as_bytes()],
    )?;
    Ok(count)
}

pub(super) fn check_retry(db: &mut Connection, delta: &Delta) -> io::Result<Option<PutOutcome>> {
    let base = start(delta.id.sequence);
    let start_bytes = base.to_be_bytes();
    let mut page = db.prepare(
        c"SELECT records FROM packs WHERE target = ?1 AND writer = ?2 AND start = ?3",
        &[&delta.target.0, &delta.id.writer, &start_bytes],
    )?;
    let mut outcome = None;
    if let Some(row) = page.next()? {
        visit(row.blob(0)?, base, |sequence, covered, bytes| {
            if sequence == delta.id.sequence {
                let identical = if covered {
                    bytes == receipt::for_payload(&delta.payload).as_ref()
                } else {
                    bytes == delta.payload
                };
                outcome = Some(if identical {
                    PutOutcome::AlreadyPresent
                } else {
                    PutOutcome::Conflict
                });
            }
        })?;
    }
    Ok(outcome)
}

pub(super) fn visit(
    mut pack: &[u8],
    start_sequence: u64,
    mut visit: impl FnMut(u64, bool, &[u8]),
) -> io::Result<()> {
    let invalid = || io::Error::new(io::ErrorKind::InvalidData, "invalid delta pack");
    if pack.is_empty() || start(start_sequence) != start_sequence {
        return Err(invalid());
    }
    if let Some(encoded) = pack.strip_prefix(DENSE) {
        let rows = crate::page::decode(encoded, 1024 * 1024).ok_or_else(invalid)?;
        if rows.len() != 256 || rows.iter().any(|r| r.len() > MAX_PACKED_PAYLOAD) {
            return Err(invalid());
        }
        for (offset, row) in rows.iter().enumerate() {
            visit(start_sequence + offset as u64, false, row);
        }
        return Ok(());
    }
    let mut payload = Vec::new();
    let mut previous = None;
    while !pack.is_empty() {
        let (&[offset, flag, prefix], rest) = pack.split_first_chunk().ok_or_else(invalid)?;
        let (len, rest) = rest.split_first_chunk().ok_or_else(invalid)?;
        let (suffix, rest) = rest
            .split_at_checked(u32::from_be_bytes(*len) as usize)
            .ok_or_else(invalid)?;
        let limit = match flag {
            0 | 2 => MAX_PACKED_PAYLOAD,
            1 => 32,
            _ => return Err(invalid()),
        };
        if previous >= Some(offset)
            || usize::from(prefix) > payload.len()
            || suffix.len() + usize::from(prefix) > limit
        {
            return Err(invalid());
        }
        payload.truncate(usize::from(prefix));
        if flag == 2 {
            let decoded = crate::compression::decompress(suffix, limit - payload.len())
                .ok_or_else(invalid)?;
            payload.extend_from_slice(&decoded);
        } else {
            payload.extend_from_slice(suffix);
        }
        visit(start_sequence + u64::from(offset), flag == 1, &payload);
        previous = Some(offset);
        pack = rest;
    }
    Ok(())
}
