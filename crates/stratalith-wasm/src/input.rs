#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) struct Input {
    bytes: Vec<u8>,
    invalid: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
impl Input {
    pub(super) closed spec fn content(&self) -> Option<Seq<u8>> {
        if self.invalid { None } else { Some(self.bytes@) }
    }
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl Input {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.content() == Some(seq![]),
    ))]
    pub(super) const fn new() -> Self {
        Self {
            bytes: Vec::new(),
            invalid: false,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.is_none() == final(self).invalid,
            len > isize::MAX ==> r.is_none(),
            len <= isize::MAX && len <= old(self).bytes.len() ==> r.is_some(),
            r.is_none() ==> final(self).bytes.len() == 0,
            r.is_some() ==> r.unwrap()@.len() == len,
            r.is_some() ==> final(self).bytes@ == final(r.unwrap())@,
            r.is_some() ==> forall|i: int| 0 <= i < len ==> (#[trigger] r.unwrap()@[i])
                == if i < old(self).bytes.len() { old(self).bytes@[i] } else { 0u8 },
    ))]
    fn resize(&mut self, len: usize) -> Option<&mut [u8]> {
        let current = self.bytes.len();
        if len > isize::MAX as usize
            || len > current && self.bytes.try_reserve_exact(len - current).is_err()
        {
            self.bytes.clear();
            self.invalid = true;
            return None;
        }
        self.bytes.resize(len, 0);
        self.invalid = false;
        Some(self.bytes.as_mut_slice())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures self.content() == match r { None => None, Some(s) => Some(s@) },
    ))]
    pub(super) fn get(&self) -> Option<&[u8]> {
        if self.invalid {
            None
        } else {
            Some(self.bytes.as_slice())
        }
    }
}

impl Input {
    pub(super) fn prepare(&mut self, len: usize) -> *mut u8 {
        self.resize(len)
            .map_or(std::ptr::null_mut(), |bytes| bytes.as_mut_ptr())
    }
}
