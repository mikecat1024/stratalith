//! Level-triggered readiness. Closing the sole socket fd removes its registration.
#![allow(unsafe_code)]

use std::io;
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};

unsafe extern "C" {
    fn stratalith_epoll_open() -> i32;
    fn stratalith_epoll_watch(
        poller: i32,
        fd: i32,
        token: u64,
        add: i32,
        read: i32,
        write: i32,
    ) -> i32;
    fn stratalith_epoll_wait(poller: i32, tokens: *mut u64, capacity: i32, timeout_ms: i32) -> i32;
}

pub(super) struct Epoll(OwnedFd);

#[derive(PartialEq, Eq, Clone, Copy)]
pub(super) struct Interest {
    pub read: bool,
    pub write: bool,
}

impl Epoll {
    pub fn open() -> io::Result<Self> {
        // SAFETY: on success epoll_create1 transfers a new descriptor to us.
        let fd = unsafe { stratalith_epoll_open() };
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(Self(unsafe { OwnedFd::from_raw_fd(fd) }))
    }

    pub fn watch(
        &self,
        fd: &impl AsRawFd,
        token: u64,
        add: bool,
        interest: Interest,
    ) -> io::Result<()> {
        // SAFETY: both descriptors are live throughout the call, and the kernel
        // only copies the integer token. Registrations hold no Rust references.
        let result = unsafe {
            stratalith_epoll_watch(
                self.0.as_raw_fd(),
                fd.as_raw_fd(),
                token,
                add.into(),
                interest.read.into(),
                interest.write.into(),
            )
        };
        if result < 0 {
            Err(io::Error::last_os_error())
        } else {
            Ok(())
        }
    }

    pub fn wait(&self, tokens: &mut [u64; 64], timeout_ms: i32) -> io::Result<usize> {
        // SAFETY: the wrapper writes at most capacity initialized tokens.
        let count = unsafe {
            stratalith_epoll_wait(
                self.0.as_raw_fd(),
                tokens.as_mut_ptr(),
                tokens.len() as i32,
                timeout_ms,
            )
        };
        if count < 0 {
            let error = io::Error::last_os_error();
            if error.kind() == io::ErrorKind::Interrupted {
                return Ok(0);
            }
            Err(error)
        } else {
            Ok(count as usize)
        }
    }
}
