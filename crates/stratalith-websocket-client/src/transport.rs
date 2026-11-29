use std::io::{self, Read, Write};
use std::net::{Shutdown, TcpStream};
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

pub(super) type MaskingKeys = Box<dyn FnMut() -> [u8; 4] + Send>;

pub(super) struct Transport {
    socket: TcpStream,
    entropy_failure: Arc<OnceLock<io::ErrorKind>>,
}

impl Transport {
    pub(super) fn new(socket: TcpStream) -> io::Result<Self> {
        socket.set_write_timeout(Some(Duration::from_secs(10)))?;
        Ok(Self {
            socket,
            entropy_failure: Arc::default(),
        })
    }

    pub(super) fn masking_keys(&self, mut random: impl Read + Send + 'static) -> MaskingKeys {
        let failure = Arc::clone(&self.entropy_failure);
        Box::new(move || {
            let mut key = [0; 4];
            if let Err(error) = random.read_exact(&mut key) {
                // The engine's callback is infallible. Discard its entire output
                // at the write boundary if even one key could not be generated.
                failure.get_or_init(|| error.kind());
            }
            key
        })
    }

    pub(super) fn write(&self, bytes: &[u8]) -> io::Result<()> {
        if let Some(kind) = self.entropy_failure.get() {
            return Err(io::Error::new(
                *kind,
                "could not generate WebSocket masking key",
            ));
        }
        (&self.socket).write_all(bytes)
    }

    fn read(&self, bytes: &mut [u8], deadline: Option<Instant>) -> io::Result<usize> {
        loop {
            if let Some(deadline) = deadline {
                let remaining = deadline.saturating_duration_since(Instant::now());
                if remaining.is_zero() {
                    return Err(io::ErrorKind::TimedOut.into());
                }
                self.socket.set_read_timeout(Some(remaining))?;
            }
            match (&self.socket).read(bytes) {
                Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                result => return result,
            }
        }
    }

    pub(super) fn clear_read_timeout(&self) -> io::Result<()> {
        self.socket.set_read_timeout(None)
    }

    pub(super) fn shutdown(&self) {
        let _ = self.socket.shutdown(Shutdown::Both);
    }

    // RFC 6455 §7.1.1: normally the server closes TCP first. After exchanging
    // Close frames the client may close TCP itself following a reasonable wait.
    pub(super) fn wait_for_server_close(&self, deadline: Instant) -> io::Result<()> {
        let mut discard = [0; 1024];
        loop {
            match self.read(&mut discard, Some(deadline)) {
                Ok(0) => return Ok(()),
                Ok(_) => continue,
                Err(error)
                    if matches!(
                        error.kind(),
                        io::ErrorKind::TimedOut | io::ErrorKind::WouldBlock
                    ) =>
                {
                    return Ok(());
                }
                Err(error) => return Err(error),
            }
        }
    }
}

#[derive(Default)]
pub(super) struct Input {
    bytes: Vec<u8>,
    consumed: usize,
}

impl Input {
    pub(super) fn parse<T>(&mut self, parse: impl FnOnce(&mut &[u8]) -> T) -> T {
        let mut remaining = &self.bytes[self.consumed..];
        let result = parse(&mut remaining);
        self.consumed = self.bytes.len() - remaining.len();
        result
    }

    // A protocol error may produce a Close frame. Write it before returning the error.
    pub(super) fn receive<T>(
        &mut self,
        transport: &Transport,
        receive: impl FnOnce(&mut &[u8], &mut Vec<u8>) -> Result<T, stratalith_websocket::ProtocolError>,
    ) -> io::Result<T> {
        let mut reply = Vec::new();
        let progress = self.parse(|bytes| receive(bytes, &mut reply));
        transport.write(&reply)?;
        progress.map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))
    }

    pub(super) fn read_more(
        &mut self,
        transport: &Transport,
        deadline: Option<Instant>,
    ) -> io::Result<()> {
        let mut chunk = [0; 8192];
        let size = transport.read(&mut chunk, deadline)?;
        if size == 0 {
            return Err(io::ErrorKind::UnexpectedEof.into());
        }
        self.bytes.drain(..self.consumed);
        self.consumed = 0;
        self.bytes.extend_from_slice(&chunk[..size]);
        Ok(())
    }
}

#[cfg(all(test, any(target_os = "linux", target_os = "macos")))]
mod tests {
    use super::*;
    use std::net::TcpListener;

    #[test]
    fn incomplete_masking_key_prevents_any_frame_bytes_from_being_written() {
        let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
        let transport =
            Transport::new(TcpStream::connect(listener.local_addr().unwrap()).unwrap()).unwrap();
        let (mut peer, _) = listener.accept().unwrap();
        let mut keys = transport.masking_keys(io::Cursor::new([1, 2]));

        let _ = keys();
        let result = transport.write(b"encoded frame");
        drop(transport);
        let mut received = Vec::new();
        peer.read_to_end(&mut received).unwrap();

        assert_eq!(result.unwrap_err().kind(), io::ErrorKind::UnexpectedEof);
        assert!(received.is_empty());
    }
}
