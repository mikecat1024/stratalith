#[path = "utf8.rs"]
mod utf8;

#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, utf8::*};
#[cfg(verus_keep_ghost)]
use crate::field::word;

/// A failed read leaves the cursor in place.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct Reader<'a>(pub(super) &'a [u8]);

#[cfg(verus_keep_ghost)]
verus! {
impl<'a> Reader<'a> {
    pub closed spec fn bytes(&self) -> Seq<u8> { self.0@ }

    pub(super) proof fn expose(&self)
        ensures self.bytes() == self.0@,
    {}
}

pub open spec fn view(value: Option<&str>) -> Option<Seq<char>> {
    match value { Some(s) => Some(s@), None => None }
}

pub open spec fn fits(value: Option<Seq<char>>) -> bool {
    value.is_none() || encode_utf8(value.unwrap()).len() < u32::MAX
}

pub open spec fn encoded(value: Option<Seq<char>>) -> Seq<u8> {
    match value {
        None => word(u32::MAX),
        Some(s) => word(encode_utf8(s).len() as u32) + encode_utf8(s),
    }
}

pub open spec fn starts(s: Seq<u8>, value: Option<Seq<char>>, tail: Seq<u8>) -> bool {
    fits(value) && s == encoded(value) + tail
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl<'a> Reader<'a> {
    /// ```
    /// use stratalith_codec::Reader;
    /// let bytes = b"abc";
    ///
    /// let reader = Reader::new(bytes);
    ///
    /// assert_eq!(reader.remaining(), 3);
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.bytes() == bytes@))]
    pub fn new(bytes: &'a [u8]) -> Self {
        Self(bytes)
    }
}

impl<'a> Reader<'a> {
    /// ```
    /// use stratalith_codec::Reader;
    /// let mut reader = Reader::new(b"abc");
    /// reader.read_u8();
    ///
    /// let remaining = reader.remaining();
    ///
    /// assert_eq!(remaining, 2);
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.bytes().len()))]
    pub fn remaining(&self) -> usize {
        self.0.len()
    }

    /// ```
    /// use stratalith_codec::Reader;
    /// let mut reader = Reader::new(&[9]);
    ///
    /// let value = reader.read_u8();
    ///
    /// assert_eq!(value, Some(9));
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_some() == (old(self).bytes().len() >= 1),
            r.is_none() ==> *final(self) == *old(self),
            r.is_some() ==> r.unwrap() == old(self).bytes()[0]
                && final(self).bytes() == old(self).bytes().skip(1)
                && old(self).bytes() == seq![r.unwrap()] + final(self).bytes(),
    ))]
    pub fn read_u8(&mut self) -> Option<u8> {
        let byte = self.read_bytes(1)?[0];
        #[cfg(verus_keep_ghost)]
        proof! { assert(old(self).bytes() =~= seq![byte] + self.bytes()); }
        Some(byte)
    }

    /// ```
    /// use stratalith_codec::Reader;
    /// let mut reader = Reader::new(&[0, 1, 0, 0]);
    ///
    /// let value = reader.read_u32_le();
    ///
    /// assert_eq!(value, Some(256));
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_some() == (old(self).bytes().len() >= 4),
            r.is_none() ==> *final(self) == *old(self),
            r.is_some() ==> {
                let s = old(self).bytes();
                &&& final(self).bytes() == s.skip(4)
                &&& s == word(r.unwrap()) + final(self).bytes()
                &&& r.unwrap() == number(s)
            },
    ))]
    pub fn read_u32_le(&mut self) -> Option<u32> {
        let n = self.read_word()?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let s = old(self).bytes();
            assert(s.take(4) =~= word(n));
            assert(s =~= word(n) + self.bytes());
        }
        Some(n)
    }

    /// Read a length-prefixed UTF-8 string. A malformed field leaves the cursor in place.
    ///
    /// ```
    /// use stratalith_codec::Reader;
    /// let mut input = Reader::new(&[1, 0, 0, 0, 65, 1, 0, 0, 0, 255]);
    ///
    /// let first = input.read_optional_str()?;
    /// let second = input.read_optional_str();
    ///
    /// assert_eq!(first, Some("A"));
    /// assert!(second.is_err());
    /// assert_eq!(input.remaining(), 5);
    /// # Ok::<(), &'static str>(())
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures parsed(old(self).bytes(), final(self).bytes(), r),
            r.is_err() ==> *final(self) == *old(self),
            r.is_ok() ==> starts(old(self).bytes(), view(r.unwrap()), final(self).bytes()),
            forall|value: Option<Seq<char>>, tail: Seq<u8>|
                #[trigger] starts(old(self).bytes(), value, tail) ==>
                    r.is_ok() && view(r.unwrap()) == value && final(self).bytes() == tail,
    ))]
    pub fn read_optional_str(&mut self) -> Result<Option<&'a str>, &'static str> {
        let mut field = Self(self.0);
        let result = field.parse_optional();
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|value: Option<Seq<char>>, tail: Seq<u8>|
                #[trigger] starts(old(self).bytes(), value, tail) implies
                    result.is_ok() && view(result.unwrap()) == value && field.bytes() == tail by {
                expected(old(self).bytes(), field.bytes(), result, value, tail);
            }
        }
        if result.is_ok() {
            *self = field;
        }
        result
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures parsed(old(self).bytes(), final(self).bytes(), r),
            r.is_ok() ==> starts(old(self).bytes(), view(r.unwrap()), final(self).bytes()),
    ))]
    fn parse_optional(&mut self) -> Result<Option<&'a str>, &'static str> {
        let len = self.read_u32_le().ok_or("missing string length")?;
        if len == u32::MAX {
            return Ok(None);
        }
        let bytes = self.read_bytes(len as usize).ok_or("incomplete string")?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let src = old(self).bytes();
            assert(bytes@ =~= src.subrange(4, 4 + len));
            assert(self.bytes() =~= src.skip(4 + len));
            assert(src =~= (word(len) + bytes@) + self.bytes());
        }
        let s = utf8::checked(bytes)?;
        #[cfg(verus_keep_ghost)]
        proof! { encode_utf8_decode_utf8(s@); }
        Ok(Some(s))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.is_some() == (len <= old(self).0.len()),
            r.is_none() ==> *final(self) == *old(self),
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
            r.is_none() ==> *final(self) == *old(self),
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

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn number(s: Seq<u8>) -> int {
    s[0] as int + 256 * (s[1] as int + 256 * (s[2] as int + 256 * s[3] as int))
}

pub open spec fn parsed(src: Seq<u8>, rest: Seq<u8>, r: Result<Option<&str>, &'static str>) -> bool {
    if src.len() < 4 { r == Err("missing string length") }
    else {
        let n = number(src);
        if n == u32::MAX { r == Ok(None) && rest == src.skip(4) }
        else if src.len() < 4 + n { r == Err("incomplete string") }
        else {
            let body = src.subrange(4, 4 + n);
            if valid_utf8(body) {
                r.is_ok() && view(r.unwrap()) == Some(decode_utf8(body)) && rest == src.skip(4 + n)
            } else { r == Err("invalid UTF-8 string") }
        }
    }
}

proof fn expected(
    src: Seq<u8>, rest: Seq<u8>, r: Result<Option<&str>, &'static str>,
    value: Option<Seq<char>>, tail: Seq<u8>,
)
    requires starts(src, value, tail), parsed(src, rest, r),
    ensures r.is_ok(), view(r.unwrap()) == value, rest == tail,
{
    match value {
        None => {
            assert(number(src) == u32::MAX);
            assert(src.skip(4) =~= tail);
        },
        Some(text) => {
            let body = encode_utf8(text);
            assert(number(src) == body.len());
            assert(src.subrange(4, 4 + body.len() as int) =~= body);
            assert(src.skip(4 + body.len() as int) =~= tail);
            encode_utf8_valid_utf8(text);
            encode_utf8_decode_utf8(text);
        },
    }
}
}

#[cfg(test)]
mod tests {
    use super::Reader;

    #[test]
    fn errors_leave_the_input_at_the_start_of_the_field() {
        for (bytes, message) in [
            (&[1, 0, 0][..], "missing string length"),
            (&[2, 0, 0, 0, b'x'], "incomplete string"),
            (&[3, 0, 0, 0, 0xed, 0xa0, 0x80], "invalid UTF-8 string"),
            (&[2, 0, 0, 0, 0xe7, 0x8c, 0xab], "invalid UTF-8 string"),
        ] {
            let mut input = Reader::new(bytes);
            assert_eq!(input.read_optional_str(), Err(message));
            assert_eq!(input.0, bytes);
        }
    }
}
