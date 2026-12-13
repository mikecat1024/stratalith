#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, utf8::encode_utf8};

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Default)]
pub struct Writer(pub(super) Vec<u8>);

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn capacity_error(e: &str) -> bool {
    e == "byte stream too large" || e == "cannot reserve byte stream"
}

pub open spec fn payload(value: Option<&str>) -> Seq<u8> {
    match value { Some(s) => encode_utf8(s@), None => seq![] }
}

pub open spec fn word(n: u32) -> Seq<u8> {
    seq![(n % 256) as u8, (n / 256 % 256) as u8, (n / 65_536 % 256) as u8, (n / 16_777_216) as u8]
}

impl Writer {
    pub closed spec fn bytes(&self) -> Seq<u8> { self.0@ }

    pub(super) proof fn expose(&self)
        ensures self.bytes() == self.0@,
    {}
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() == (len < u32::MAX),
        r.is_ok() ==> r.unwrap() == len,
        r.is_err() ==> r == Err("string length reaches the reserved length"),
))]
fn checked_length(len: usize) -> Result<u32, &'static str> {
    if len >= u32::MAX as usize {
        return Err("string length reaches the reserved length");
    }
    Ok(len as u32)
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl Writer {
    /// Start a byte stream with a copy of the prefix. Returns an error if
    /// the output buffer cannot be allocated.
    ///
    /// ```
    /// use stratalith_codec::Writer;
    /// let mut out = Writer::try_from_prefix(b"draft")?;
    /// out.write_u8(1);
    /// assert_eq!(out.into_bytes(), b"draft\x01");
    /// # Ok::<(), &'static str>(())
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> r.unwrap().bytes() == prefix@,
            r matches Err(e) ==> capacity_error(e),
    ))]
    pub fn try_from_prefix(prefix: &[u8]) -> Result<Self, &'static str> {
        let mut out = Self(Vec::new());
        out.try_reserve(prefix.len())?;
        out.0.extend_from_slice(prefix);
        #[cfg(verus_keep_ghost)]
        proof! { assert(out.0@ =~= prefix@); }
        Ok(out)
    }
}

impl Writer {
    /// Reserve space for additional bytes without changing the output.
    /// Returns an error if the allocation is too large or fails.
    ///
    /// ```
    /// let mut out = stratalith_codec::Writer::default();
    /// out.write_u8(9);
    ///
    /// assert!(out.try_reserve(usize::MAX).is_err());
    /// assert_eq!(out.into_bytes(), [9]);
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures final(self).bytes() == old(self).bytes(),
            r.is_ok() ==> old(self).bytes().len() + additional <= isize::MAX,
            r.is_err() ==> capacity_error(r.unwrap_err()),
    ))]
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), &'static str> {
        if additional > isize::MAX as usize || self.0.len() > isize::MAX as usize - additional {
            return Err("byte stream too large");
        }
        match self.0.try_reserve(additional) {
            Ok(()) => Ok(()),
            Err(_) => Err("cannot reserve byte stream"),
        }
    }

    /// Write a UTF-8 byte count and the string, or the reserved count for absence.
    /// An oversized string or failed reservation leaves the output unchanged.
    ///
    /// ```
    /// let mut out = stratalith_codec::Writer::default();
    /// out.try_write_optional_str(Some("猫"))?;
    /// out.try_write_optional_str(Some(""))?;
    /// out.try_write_optional_str(None)?;
    ///
    /// let bytes = out.into_bytes();
    /// assert_eq!(&bytes[..4], &3u32.to_le_bytes());
    /// let mut reader = stratalith_codec::Reader::new(&bytes);
    /// assert_eq!(reader.read_optional_str()?, Some("猫"));
    /// assert_eq!(reader.read_optional_str()?, Some(""));
    /// assert_eq!(reader.read_optional_str()?, None);
    /// # Ok::<(), &'static str>(())
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_err() ==> final(self).bytes() == old(self).bytes(),
            payload(value).len() >= u32::MAX ==> r == Err("string length reaches the reserved length"),
            payload(value).len() < u32::MAX && r.is_err() ==> capacity_error(r.unwrap_err()),
            old(self).bytes().len() + 4 + payload(value).len() > isize::MAX ==> r.is_err(),
            r.is_ok() ==> {
                let body = payload(value);
                let tag = if value.is_some() { body.len() as u32 } else { u32::MAX };
                &&& body.len() < u32::MAX
                &&& final(self).bytes().len() <= isize::MAX
                &&& final(self).bytes() == old(self).bytes() + word(tag) + body
            },
    ))]
    pub fn try_write_optional_str(&mut self, value: Option<&str>) -> Result<(), &'static str> {
        let (tag, bytes): (u32, &[u8]) = match value {
            Some(s) => (checked_length(s.len())?, s.as_bytes()),
            None => (u32::MAX, &[]),
        };
        if bytes.len() > usize::MAX - 4 {
            return Err("byte stream too large");
        }
        self.try_reserve(4 + bytes.len())?;
        self.write_u32_le(tag);
        self.0.extend_from_slice(bytes);
        Ok(())
    }

    /// ```
    /// use stratalith_codec::Writer;
    /// let mut writer = Writer::default();
    ///
    /// writer.write_u8(9);
    ///
    /// assert_eq!(writer.into_bytes(), [9]);
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self).bytes() == old(self).bytes() + seq![value],
    ))]
    pub fn write_u8(&mut self, value: u8) {
        self.0.push(value);
        #[cfg(verus_keep_ghost)]
        proof! { assert(self.0@ =~= old(self).0@ + seq![value]); }
    }

    /// ```
    /// use stratalith_codec::Writer;
    /// let mut writer = Writer::default();
    ///
    /// writer.write_u32_le(256);
    ///
    /// assert_eq!(writer.into_bytes(), [0, 1, 0, 0]);
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self).bytes() == old(self).bytes() + word(value),
    ))]
    pub fn write_u32_le(&mut self, value: u32) {
        let bytes = [
            (value % 256) as u8,
            (value / 256 % 256) as u8,
            (value / 65_536 % 256) as u8,
            (value / 16_777_216) as u8,
        ];
        #[cfg(verus_keep_ghost)]
        proof! { assert(bytes@ =~= word(value)); }
        self.0.extend_from_slice(&bytes);
    }

    /// ```
    /// use stratalith_codec::Writer;
    /// let writer = Writer::default();
    ///
    /// let bytes = writer.into_bytes();
    ///
    /// assert!(bytes.is_empty());
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == self.bytes()))]
    pub fn into_bytes(self) -> Vec<u8> {
        self.0
    }
}
