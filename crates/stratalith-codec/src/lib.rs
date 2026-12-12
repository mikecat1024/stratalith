//! Byte streams with fixed-width, little-endian integers.

mod field;
pub use field::Writer;

impl Writer {
    /// Write a length-prefixed UTF-8 string, reserving the maximum u32 for absence.
    ///
    /// ```
    /// use stratalith_codec::Writer;
    /// let mut out = Writer::default();
    ///
    /// out.write_optional_str(Some("A"));
    /// out.write_optional_str(None);
    ///
    /// assert_eq!(out.into_bytes(), [1, 0, 0, 0, 65, 255, 255, 255, 255]);
    /// ```
    pub fn write_optional_str(&mut self, value: Option<&str>) {
        self.try_write_optional_str(value)
            .expect("failed to write optional string");
    }

    /// ```
    /// use stratalith_codec::Writer;
    /// let mut writer = Writer::default();
    ///
    /// writer.write_bytes(b"STAU");
    ///
    /// assert_eq!(writer.into_bytes(), b"STAU");
    /// ```
    pub fn write_bytes(&mut self, bytes: &[u8]) {
        self.0.extend_from_slice(bytes);
    }

    /// ```
    /// use stratalith_codec::Writer;
    /// let mut writer = Writer::default();
    ///
    /// writer.write_u64_le(1 << 32);
    ///
    /// assert_eq!(writer.into_bytes(), [0, 0, 0, 0, 1, 0, 0, 0]);
    /// ```
    pub fn write_u64_le(&mut self, value: u64) {
        self.write_bytes(&value.to_le_bytes());
    }
}

mod reader;
pub use reader::Reader;

impl<'a> Reader<'a> {
    /// ```
    /// use stratalith_codec::Reader;
    /// let mut reader = Reader::new(b"abc");
    ///
    /// let value = reader.read_array::<2>();
    ///
    /// assert_eq!(value, Some(*b"ab"));
    /// ```
    pub fn read_array<const N: usize>(&mut self) -> Option<[u8; N]> {
        let (bytes, rest) = self.0.split_first_chunk::<N>()?;
        self.0 = rest;
        Some(*bytes)
    }

    /// ```
    /// use stratalith_codec::Reader;
    /// let mut reader = Reader::new(&[0, 0, 0, 0, 1, 0, 0, 0]);
    ///
    /// let value = reader.read_u64_le();
    ///
    /// assert_eq!(value, Some(1 << 32));
    /// ```
    pub fn read_u64_le(&mut self) -> Option<u64> {
        self.read_array().map(u64::from_le_bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::Reader;

    #[test]
    fn oversized_read_preserves_input() {
        let mut reader = Reader::new(b"abc");
        assert_eq!(reader.read_bytes(4), None);
        assert_eq!(reader.read_bytes(2), Some(b"ab".as_slice()));
    }
}
