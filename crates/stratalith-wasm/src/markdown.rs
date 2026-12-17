use std::cell::{OnceCell, RefCell};
use stratalith_document::binary;
use stratalith_markdown::{Markdown, plugins::CommonMark};

#[derive(Default)]
struct Buffers {
    input: Vec<u8>,
    output: Vec<u8>,
}

thread_local! { static BUFFERS: RefCell<Buffers> = RefCell::default(); }
thread_local! { static MARKDOWN: OnceCell<Markdown<'static>> = const { OnceCell::new() }; }

/// Installs the application's Markdown configuration before its first Markdown
/// operation. Each Wasm instance uses one configuration for parsing and export.
/// Returns an error if the conversion engine has already been configured or used.
pub fn configure_markdown(markdown: Markdown<'static>) -> Result<(), &'static str> {
    MARKDOWN.with(|current| {
        current
            .set(markdown)
            .map_err(|_| "Markdown was already initialized")
    })
}

pub(super) fn with_markdown<T>(run: impl FnOnce(&Markdown<'static>) -> T) -> T {
    MARKDOWN.with(|current| {
        run(current.get_or_init(|| {
            Markdown::builder()
                .plugin(CommonMark)
                .build()
                .expect("valid CommonMark rules")
        }))
    })
}

/// The returned input buffer is writable until the next call to this function.
#[unsafe(no_mangle)]
extern "C" fn prepare_markdown_input(len: usize) -> *mut u8 {
    BUFFERS.with_borrow_mut(|buffers| {
        buffers.input.resize(len, 0);
        buffers.input.as_mut_ptr()
    })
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
                with_markdown(|markdown| markdown.parse(source)).map_err(|error| error.to_string())
            })
            .map(|document| binary::encode(&document)),
        1 => binary::decode(input).and_then(|document| {
            with_markdown(|markdown| markdown.serialize(&document))
                .map(String::into_bytes)
                .map_err(|error| error.to_string())
        }),
        _ => Err("Unknown conversion".into()),
    })
}

/// Use the host input and output buffers for an application-defined Wasm export.
/// Errors replace the output with their UTF-8 message. The callback must not
/// re-enter the buffer API.
///
/// ```
/// let echo = |input: &[u8]| Ok(input.to_vec());
///
/// let success = stratalith_wasm::convert(echo);
///
/// assert!(success);
/// ```
pub fn convert(operation: impl FnOnce(&[u8]) -> Result<Vec<u8>, String>) -> bool {
    BUFFERS.with_borrow_mut(|buffers| {
        let result = operation(&buffers.input);
        match result {
            Ok(output) => {
                buffers.output = output;
                true
            }
            Err(message) => {
                buffers.output = message.into_bytes();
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
