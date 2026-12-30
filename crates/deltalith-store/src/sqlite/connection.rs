//! The native handles and borrowed BLOB bindings are confined to this module.
#![allow(unsafe_code)]

use std::ffi::{CStr, CString, c_char, c_int, c_void};
use std::io;
use std::marker::PhantomData;
use std::path::Path;
use std::ptr::{self, NonNull};

// Distinct opaque C handle types, used only behind pointers.
#[repr(C)]
struct DbHandle {
    _private: [u8; 0],
}
#[repr(C)]
struct StmtHandle {
    _private: [u8; 0],
}

#[link(name = "sqlite3")]
unsafe extern "C" {
    fn sqlite3_open_v2(
        path: *const c_char,
        db: *mut *mut DbHandle,
        flags: c_int,
        vfs: *const c_char,
    ) -> c_int;
    fn sqlite3_close(db: *mut DbHandle) -> c_int;
    fn sqlite3_threadsafe() -> c_int;
    fn sqlite3_db_mutex(db: *mut DbHandle) -> *mut c_void;
    fn sqlite3_db_filename(db: *mut DbHandle, name: *const c_char) -> *const c_char;
    fn sqlite3_errmsg(db: *mut DbHandle) -> *const c_char;
    fn sqlite3_busy_timeout(db: *mut DbHandle, ms: c_int) -> c_int;
    fn sqlite3_prepare_v2(
        db: *mut DbHandle,
        sql: *const c_char,
        bytes: c_int,
        stmt: *mut *mut StmtHandle,
        tail: *mut *const c_char,
    ) -> c_int;
    fn sqlite3_bind_blob64(
        stmt: *mut StmtHandle,
        index: c_int,
        value: *const c_void,
        size: u64,
        destroy: Option<unsafe extern "C" fn(*mut c_void)>,
    ) -> c_int;
    fn sqlite3_step(stmt: *mut StmtHandle) -> c_int;
    fn sqlite3_column_type(stmt: *mut StmtHandle, column: c_int) -> c_int;
    fn sqlite3_column_count(stmt: *mut StmtHandle) -> c_int;
    fn sqlite3_column_int64(stmt: *mut StmtHandle, column: c_int) -> i64;
    fn sqlite3_column_blob(stmt: *mut StmtHandle, column: c_int) -> *const c_void;
    fn sqlite3_column_bytes(stmt: *mut StmtHandle, column: c_int) -> c_int;
    fn sqlite3_errcode(db: *mut DbHandle) -> c_int;
    fn sqlite3_changes(db: *mut DbHandle) -> c_int;
    fn sqlite3_finalize(stmt: *mut StmtHandle) -> c_int;
}

pub(super) struct Connection(NonNull<DbHandle>);

// Opened in serialized mode. A worker can take ownership, and a statement
// borrows the connection exclusively until it has been finalized.
unsafe impl Send for Connection {}

impl Connection {
    pub(super) fn open(path: &Path) -> io::Result<Self> {
        if unsafe { sqlite3_threadsafe() } == 0 {
            return Err(io::Error::other("SQLite was built without thread support"));
        }
        let bytes = path.as_os_str().as_encoded_bytes();
        // SQLite URI options can select an in-memory VFS even for a named file.
        if bytes.starts_with(b"file:") {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "expected a filesystem path, got a SQLite URI",
            ));
        }
        let path = CString::new(bytes)?;
        let mut db = ptr::null_mut();
        const READWRITE_CREATE_FULLMUTEX: c_int = 0x0002 | 0x0004 | 0x10000;
        // SQLite initializes the out pointer even on failure.
        let code = unsafe {
            sqlite3_open_v2(
                path.as_ptr(),
                &mut db,
                READWRITE_CREATE_FULLMUTEX,
                ptr::null(),
            )
        };
        let connection = Self(
            NonNull::new(db)
                .ok_or_else(|| io::Error::other("SQLite could not allocate a connection"))?,
        );
        connection.check(code)?;
        if unsafe { sqlite3_db_mutex(db) }.is_null() {
            return Err(io::Error::other("SQLite serialized mode is unavailable"));
        }
        // The returned name belongs to this open connection. Temporary and
        // in-memory databases have a null or empty filename.
        let filename = unsafe { sqlite3_db_filename(db, c"main".as_ptr()) };
        if filename.is_null() || unsafe { CStr::from_ptr(filename) }.to_bytes().is_empty() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "expected a file-backed SQLite database",
            ));
        }
        connection.check(unsafe { sqlite3_busy_timeout(db, 5000) })?;
        Ok(connection)
    }

    fn check(&self, code: c_int) -> io::Result<()> {
        if code == 0 {
            return Ok(());
        }
        Err(self.error(code))
    }

    fn error(&self, code: c_int) -> io::Error {
        // Copy the connection-owned message before the next SQLite call.
        let message = unsafe { CStr::from_ptr(sqlite3_errmsg(self.0.as_ptr())) };
        io::Error::other(format!(
            "SQLite error {code}: {}",
            message.to_string_lossy()
        ))
    }

    pub(super) fn prepare<'a>(
        &'a mut self,
        sql: &CStr,
        params: &[&'a [u8]],
    ) -> io::Result<Statement<'a>> {
        let mut handle = ptr::null_mut();
        // All queries are single, NUL-terminated statements owned by the adapter.
        self.check(unsafe {
            sqlite3_prepare_v2(
                self.0.as_ptr(),
                sql.as_ptr(),
                -1,
                &mut handle,
                ptr::null_mut(),
            )
        })?;
        let statement = Statement {
            handle: NonNull::new(handle).ok_or_else(|| io::Error::other("empty SQL statement"))?,
            connection: self,
            bindings: PhantomData,
        };
        for (index, bytes) in params.iter().enumerate() {
            // A null destructor is SQLITE_STATIC. The statement's lifetime holds
            // every byte slice until Drop finalizes it, including on bind errors.
            statement.connection.check(unsafe {
                sqlite3_bind_blob64(
                    statement.handle.as_ptr(),
                    (index + 1) as c_int,
                    bytes.as_ptr().cast(),
                    bytes.len() as u64,
                    None,
                )
            })?;
        }
        Ok(statement)
    }

    pub(super) fn execute(&mut self, sql: &CStr, params: &[&[u8]]) -> io::Result<()> {
        let mut statement = self.prepare(sql, params)?;
        if statement.next()?.is_some() {
            return Err(io::Error::other("unexpected row from SQLite write"));
        }
        Ok(())
    }

    pub(super) fn integer(&mut self, sql: &CStr, params: &[&[u8]]) -> io::Result<i64> {
        self.prepare(sql, params)?
            .next()?
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "expected a SQLite row"))?
            .integer(0)
    }

    pub(super) fn changes(&self) -> c_int {
        unsafe { sqlite3_changes(self.0.as_ptr()) }
    }

    pub(super) fn write_transaction<T>(
        &mut self,
        write: impl FnOnce(&mut Self) -> io::Result<T>,
    ) -> io::Result<T> {
        self.try_write(|db| write(db).map(std::ops::ControlFlow::Continue))
    }

    // A deliberate conflict rolls back like an error, but the caller can
    // distinguish that outcome from an uncertain I/O failure.
    pub(super) fn try_write<T>(
        &mut self,
        write: impl FnOnce(&mut Self) -> io::Result<std::ops::ControlFlow<T, T>>,
    ) -> io::Result<T> {
        struct Transaction<'a> {
            db: &'a mut Connection,
            finished: bool,
        }
        impl Drop for Transaction<'_> {
            fn drop(&mut self) {
                if !self.finished {
                    let _ = self.db.execute(c"ROLLBACK", &[]);
                }
            }
        }
        self.execute(c"BEGIN IMMEDIATE", &[])?;
        let mut transaction = Transaction {
            db: self,
            finished: false,
        };
        let result = match write(transaction.db)? {
            std::ops::ControlFlow::Continue(result) => result,
            std::ops::ControlFlow::Break(result) => {
                transaction.db.execute(c"ROLLBACK", &[])?;
                transaction.finished = true;
                return Ok(result);
            }
        };
        transaction.db.execute(c"COMMIT", &[])?;
        transaction.finished = true;
        Ok(result)
    }
}

impl Drop for Connection {
    fn drop(&mut self) {
        // All statements borrow this connection and have already been finalized.
        unsafe {
            sqlite3_close(self.0.as_ptr());
        }
    }
}

pub(super) struct Statement<'a> {
    handle: NonNull<StmtHandle>,
    connection: &'a mut Connection,
    bindings: PhantomData<&'a [u8]>,
}

impl Statement<'_> {
    pub(super) fn next(&mut self) -> io::Result<Option<Row<'_, '_>>> {
        match unsafe { sqlite3_step(self.handle.as_ptr()) } {
            100 => Ok(Some(Row(self))), // SQLITE_ROW
            101 => Ok(None),            // SQLITE_DONE
            code => Err(self.connection.error(code)),
        }
    }
}

impl Drop for Statement<'_> {
    fn drop(&mut self) {
        unsafe {
            sqlite3_finalize(self.handle.as_ptr());
        }
    }
}

pub(super) struct Row<'row, 'connection>(&'row Statement<'connection>);

impl Row<'_, '_> {
    fn column_type(&self, column: c_int) -> io::Result<c_int> {
        let handle = self.0.handle.as_ptr();
        if !(0..unsafe { sqlite3_column_count(handle) }).contains(&column) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "missing SQLite column",
            ));
        }
        Ok(unsafe { sqlite3_column_type(handle, column) })
    }

    pub(super) fn integer(&self, column: c_int) -> io::Result<i64> {
        let handle = self.0.handle.as_ptr();
        if self.column_type(column)? != 1 {
            // SQLITE_INTEGER
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "expected a SQLite integer",
            ));
        }
        Ok(unsafe { sqlite3_column_int64(handle, column) })
    }

    pub(super) fn blob(&self, column: c_int) -> io::Result<&[u8]> {
        let handle = self.0.handle.as_ptr();
        if self.column_type(column)? != 4 {
            // SQLITE_BLOB
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "expected a SQLite blob",
            ));
        }
        let bytes = unsafe { sqlite3_column_blob(handle, column) }.cast::<u8>();
        if bytes.is_null() {
            let code = unsafe { sqlite3_errcode(self.0.connection.0.as_ptr()) };
            if code == 7 {
                // SQLITE_NOMEM can also return null
                self.0.connection.check(code)?;
            }
            return Ok(&[]);
        }
        let len = unsafe { sqlite3_column_bytes(handle, column) } as usize;
        // The row borrows the statement, preventing stepping/finalizing while
        // this slice is live. Only native BLOB reads are allowed (no conversion).
        Ok(unsafe { std::slice::from_raw_parts(bytes, len) })
    }
}
