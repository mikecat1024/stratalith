//! Byte streams with fixed-width, little-endian integers.

#[derive(Default)]
pub struct Writer(Vec<u8>);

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
        match value {
            Some(s) => {
                let len = u32::try_from(s.len())
                    .ok()
                    .filter(|&len| len < u32::MAX)
                    .expect("string length must fit below the reserved length");
                self.write_u32_le(len);
                self.write_bytes(s.as_bytes());
            }
            None => self.write_u32_le(u32::MAX),
        }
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
    /// writer.write_u8(9);
    ///
    /// assert_eq!(writer.into_bytes(), [9]);
    /// ```
    pub fn write_u8(&mut self, value: u8) {
        self.0.push(value);
    }

    /// ```
    /// use stratalith_codec::Writer;
    /// let mut writer = Writer::default();
    ///
    /// writer.write_u32_le(256);
    ///
    /// assert_eq!(writer.into_bytes(), [0, 1, 0, 0]);
    /// ```
    pub fn write_u32_le(&mut self, value: u32) {
        self.write_bytes(&value.to_le_bytes());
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

    /// ```
    /// use stratalith_codec::Writer;
    /// let writer = Writer::default();
    ///
    /// let bytes = writer.into_bytes();
    ///
    /// assert!(bytes.is_empty());
    /// ```
    pub fn into_bytes(self) -> Vec<u8> {
        self.0
    }
}

/// A failed read leaves the cursor in place.
pub struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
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
    pub fn read_optional_str(&mut self) -> Result<Option<&'a str>, &'static str> {
        let mut field = Self(self.0);
        let len = field.read_u32_le().ok_or("missing string length")?;
        let value = if len == u32::MAX {
            None
        } else {
            let bytes = field.read_bytes(len as usize).ok_or("incomplete string")?;
            Some(std::str::from_utf8(bytes).map_err(|_| "invalid UTF-8 string")?)
        };
        *self = field;
        Ok(value)
    }

    /// ```
    /// use stratalith_codec::Reader;
    /// let bytes = b"abc";
    ///
    /// let reader = Reader::new(bytes);
    ///
    /// assert_eq!(reader.remaining(), 3);
    /// ```
    pub fn new(bytes: &'a [u8]) -> Self {
        Self(bytes)
    }

    /// ```
    /// use stratalith_codec::Reader;
    /// let mut reader = Reader::new(b"abc");
    /// reader.read_u8();
    ///
    /// let remaining = reader.remaining();
    ///
    /// assert_eq!(remaining, 2);
    /// ```
    pub fn remaining(&self) -> usize {
        self.0.len()
    }

    /// ```
    /// use stratalith_codec::Reader;
    /// let mut reader = Reader::new(b"abc");
    ///
    /// let oversized = reader.read_bytes(4);
    /// let prefix = reader.read_bytes(2);
    ///
    /// assert_eq!(oversized, None);
    /// assert_eq!(prefix, Some(b"ab".as_slice()));
    /// ```
    pub fn read_bytes(&mut self, len: usize) -> Option<&'a [u8]> {
        let (bytes, rest) = self.0.split_at_checked(len)?;
        self.0 = rest;
        Some(bytes)
    }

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
    /// let mut reader = Reader::new(&[9]);
    ///
    /// let value = reader.read_u8();
    ///
    /// assert_eq!(value, Some(9));
    /// ```
    pub fn read_u8(&mut self) -> Option<u8> {
        Some(self.read_array::<1>()?[0])
    }

    /// ```
    /// use stratalith_codec::Reader;
    /// let mut reader = Reader::new(&[0, 1, 0, 0]);
    ///
    /// let value = reader.read_u32_le();
    ///
    /// assert_eq!(value, Some(256));
    /// ```
    pub fn read_u32_le(&mut self) -> Option<u32> {
        self.read_array().map(u32::from_le_bytes)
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
