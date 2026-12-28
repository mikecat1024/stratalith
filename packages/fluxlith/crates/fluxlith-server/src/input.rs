use std::error::Error;
use std::io::{self, Read, Write};
use std::net::TcpStream;
use std::time::Instant;

#[derive(Default)]
pub(super) struct Input {
    bytes: Vec<u8>,
    consumed: usize,
}

impl Input {
    // The engine advances past complete units and may produce a reply even on failure.
    pub(super) fn exchange<T, E: Error + Send + Sync + 'static>(
        &mut self,
        mut stream: &TcpStream,
        parse: impl FnOnce(&mut &[u8], &mut Vec<u8>) -> Result<T, E>,
    ) -> io::Result<T> {
        let mut remaining = &self.bytes[self.consumed..];
        let mut reply = Vec::new();
        let result = parse(&mut remaining, &mut reply);
        self.consumed = self.bytes.len() - remaining.len();
        stream.write_all(&reply)?;
        result.map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))
    }

    pub(super) fn read_more(
        &mut self,
        mut stream: &TcpStream,
        deadline: Option<Instant>,
    ) -> io::Result<()> {
        let mut chunk = [0; 8192];
        let size = loop {
            if let Some(end) = deadline {
                let remaining = end.saturating_duration_since(Instant::now());
                if remaining.is_zero() {
                    return Err(io::ErrorKind::TimedOut.into());
                }
                stream.set_read_timeout(Some(remaining))?;
            }
            match stream.read(&mut chunk) {
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                result => break result?,
            }
        };
        if size == 0 {
            return Err(io::ErrorKind::UnexpectedEof.into());
        }
        self.bytes.drain(..self.consumed);
        self.consumed = 0;
        self.bytes.extend_from_slice(&chunk[..size]);
        Ok(())
    }
}
