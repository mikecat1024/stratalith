//! Byte streams with fixed-width, little-endian integers.

#[derive(Default)]
pub struct Writer(Vec<u8>);

impl Writer {
    /// ```
    /// use stratalith_codec::Writer;
    /// let mut writer = Writer::default();
    /// writer.write_bytes(b"STAU");
    /// assert_eq!(writer.into_bytes(), b"STAU");
    /// ```
    pub fn write_bytes(&mut self, bytes: &[u8]) {
        self.0.extend_from_slice(bytes);
    }

    /// ```
    /// use stratalith_codec::Writer;
    /// let mut writer = Writer::default();
    /// writer.write_u8(9);
    /// assert_eq!(writer.into_bytes(), [9]);
    /// ```
    pub fn write_u8(&mut self, value: u8) {
        self.0.push(value);
    }

    /// ```
    /// use stratalith_codec::Writer;
    /// let mut writer = Writer::default();
    /// writer.write_u32_le(256);
    /// assert_eq!(writer.into_bytes(), [0, 1, 0, 0]);
    /// ```
    pub fn write_u32_le(&mut self, value: u32) {
        self.write_bytes(&value.to_le_bytes());
    }

    /// ```
    /// use stratalith_codec::Writer;
    /// let mut writer = Writer::default();
    /// writer.write_u64_le(1 << 32);
    /// assert_eq!(writer.into_bytes(), [0, 0, 0, 0, 1, 0, 0, 0]);
    /// ```
    pub fn write_u64_le(&mut self, value: u64) {
        self.write_bytes(&value.to_le_bytes());
    }

    /// ```
    /// use stratalith_codec::Writer;
    /// assert!(Writer::default().into_bytes().is_empty());
    /// ```
    pub fn into_bytes(self) -> Vec<u8> {
        self.0
    }
}

/// A failed read leaves the cursor in place.
pub struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    /// ```
    /// use stratalith_codec::Reader;
    /// assert_eq!(Reader::new(b"abc").remaining(), 3);
    /// ```
    pub fn new(bytes: &'a [u8]) -> Self {
        Self(bytes)
    }

    /// ```
    /// use stratalith_codec::Reader;
    /// let mut reader = Reader::new(b"abc");
    /// reader.read_u8();
    /// assert_eq!(reader.remaining(), 2);
    /// ```
    pub fn remaining(&self) -> usize {
        self.0.len()
    }

    /// ```
    /// use stratalith_codec::Reader;
    /// let mut reader = Reader::new(b"abc");
    /// assert_eq!(reader.read_bytes(4), None);
    /// assert_eq!(reader.read_bytes(2), Some(b"ab".as_slice()));
    /// ```
    pub fn read_bytes(&mut self, len: usize) -> Option<&'a [u8]> {
        let (bytes, rest) = self.0.split_at_checked(len)?;
        self.0 = rest;
        Some(bytes)
    }

    /// ```
    /// use stratalith_codec::Reader;
    /// assert_eq!(Reader::new(b"abc").read_array::<2>(), Some(*b"ab"));
    /// ```
    pub fn read_array<const N: usize>(&mut self) -> Option<[u8; N]> {
        let (bytes, rest) = self.0.split_first_chunk::<N>()?;
        self.0 = rest;
        Some(*bytes)
    }

    /// ```
    /// use stratalith_codec::Reader;
    /// assert_eq!(Reader::new(&[9]).read_u8(), Some(9));
    /// ```
    pub fn read_u8(&mut self) -> Option<u8> {
        Some(self.read_array::<1>()?[0])
    }

    /// ```
    /// use stratalith_codec::Reader;
    /// assert_eq!(Reader::new(&[0, 1, 0, 0]).read_u32_le(), Some(256));
    /// ```
    pub fn read_u32_le(&mut self) -> Option<u32> {
        self.read_array().map(u32::from_le_bytes)
    }

    /// ```
    /// use stratalith_codec::Reader;
    /// assert_eq!(Reader::new(&[0, 0, 0, 0, 1, 0, 0, 0]).read_u64_le(), Some(1 << 32));
    /// ```
    pub fn read_u64_le(&mut self) -> Option<u64> {
        self.read_array().map(u64::from_le_bytes)
    }
}
