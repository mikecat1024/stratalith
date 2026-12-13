use crate::input::Input;
use std::{borrow::Cow, cell::RefCell};
use stratalith_document::binary;

struct Buffers {
    input: Input,
    output: Cow<'static, [u8]>,
}

thread_local! {
    static BUFFERS: RefCell<Buffers> = const { RefCell::new(Buffers {
        input: Input::new(),
        output: Cow::Borrowed(&[]),
    }) };
}

/// The shared input starts empty. On success write `len` bytes to the returned
/// non-null pointer before dispatch. The next `prepare_markdown_input` call
/// invalidates the pointer. Zero length succeeds and permits no writes.
/// Lengths above `isize::MAX` and failed reservations return null. After a
/// failure and until the next successful prepare, Markdown, rich-text and relay
/// operations return false and set a UTF-8 diagnostic without dispatch.
#[unsafe(no_mangle)]
extern "C" fn prepare_markdown_input(len: usize) -> *mut u8 {
    BUFFERS.with_borrow_mut(|buffers| buffers.input.prepare(len))
}

/// Converts Markdown to a tree (0) or a tree to Markdown (1).
/// On failure the output contains a UTF-8 diagnostic. The output remains valid
/// until the next conversion.
#[unsafe(no_mangle)]
extern "C" fn convert_markdown(direction: u32) -> bool {
    convert(|input| match direction {
        0 => std::str::from_utf8(input)
            .map_err(|error| error.to_string())
            .and_then(|source| {
                stratalith_markdown::parse(source).map_err(|error| error.to_string())
            })
            .and_then(|document| binary::encode(&document)),
        1 => binary::decode(input).and_then(|document| {
            stratalith_markdown::serialize(&document)
                .map(String::into_bytes)
                .map_err(|error| error.to_string())
        }),
        _ => Err("Unknown conversion".into()),
    })
}

pub(super) fn convert(operation: impl FnOnce(&[u8]) -> Result<Vec<u8>, String>) -> bool {
    BUFFERS.with_borrow_mut(|buffers| {
        let Some(input) = buffers.input.get() else {
            buffers.output = Cow::Borrowed(b"Failed to reserve Markdown input buffer");
            return false;
        };
        match operation(input) {
            Ok(output) => {
                buffers.output = Cow::Owned(output);
                true
            }
            Err(message) => {
                buffers.output = Cow::Owned(message.into_bytes());
                false
            }
        }
    })
}

#[unsafe(no_mangle)]
extern "C" fn markdown_output_pointer() -> *const u8 {
    BUFFERS.with_borrow(|buffers| buffers.output.as_ptr())
}

#[unsafe(no_mangle)]
extern "C" fn markdown_output_length() -> usize {
    BUFFERS.with_borrow(|buffers| buffers.output.len())
}
