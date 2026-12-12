#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// A failed read leaves the cursor in place.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct Reader<'a>(pub(super) &'a [u8]);

impl<'a> Reader<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.is_some() == (len <= old(self).0.len()),
            r.is_none() ==> final(self).0@ == old(self).0@,
            r.is_some() ==> r.unwrap()@ == old(self).0@.take(len as int)
                && final(self).0@ == old(self).0@.skip(len as int),
    ))]
    pub(super) fn read_bytes(&mut self, len: usize) -> Option<&'a [u8]> {
        if len > self.0.len() {
            return None;
        }
        let (bytes, remaining) = self.0.split_at(len);
        self.0 = remaining;
        Some(bytes)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.is_some() == (old(self).0.len() >= 4),
            r.is_none() ==> final(self).0@ == old(self).0@,
            r.is_some() ==> {
                let s = old(self).0@;
                &&& final(self).0@ == s.skip(4)
                &&& r.unwrap() == s[0] as int + 256 * (s[1] as int + 256 * (s[2] as int + 256 * s[3] as int))
            },
    ))]
    pub(super) fn read_word(&mut self) -> Option<u32> {
        let b = self.read_bytes(4)?;
        Some(b[0] as u32 + 256 * (b[1] as u32 + 256 * (b[2] as u32 + 256 * b[3] as u32)))
    }
}
