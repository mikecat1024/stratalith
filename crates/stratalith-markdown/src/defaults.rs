use crate::{Markdown, MarkdownError, plugins::CommonMark};
use stratalith_core::{Command, EditorEngine, Selection};
use stratalith_document::{BlockSpan, Document};

thread_local! {
    static DEFAULT: Markdown<'static> = Markdown::builder()
        .plugin(CommonMark)
        .build()
        .expect("valid CommonMark rules");
}

/// Allocates fresh document-local node IDs. Deeply nested input returns
/// [`MarkdownError::NestingLimit`] to bound parser stack usage.
pub fn parse(markdown: &str) -> Result<Document, MarkdownError> {
    DEFAULT.with(|md| md.parse(markdown))
}

/// Emits canonical Markdown using LF line endings. Returns an error for Core
/// states whose content or structure cannot be preserved by the rendering,
/// such as empty code spans. Adjacent text nodes are one run of literal text.
pub fn serialize(doc: &Document) -> Result<String, MarkdownError> {
    DEFAULT.with(|md| md.serialize(doc))
}

/// Formats selected content without appending a document terminator or requiring
/// a standalone parse to reconstruct every clipped node boundary.
///
/// ```
/// use stratalith_markdown::{parse, serialize_fragment};
///
/// let fragment = parse("😀**O**").unwrap();
///
/// let markdown = serialize_fragment(&fragment).unwrap();
///
/// assert_eq!(markdown, "😀**O**");
/// ```
pub fn serialize_fragment(doc: &Document) -> Result<String, MarkdownError> {
    DEFAULT.with(|md| md.serialize_fragment(doc))
}

/// Formats a selection for the clipboard. A selection inside one code block
/// copies its literal text so it can be pasted back into code without fences.
pub fn serialize_selection(doc: &Document, selection: BlockSpan) -> Result<String, MarkdownError> {
    DEFAULT.with(|md| md.serialize_selection(doc, selection))
}

/// Prepares an edit for clipboard text at the target selection. Empty text returns
/// `None` so pasting an empty clipboard preserves the selection. Code blocks
/// receive literal text. Other blocks accept Markdown formatting.
///
/// ```
/// use stratalith_core::{Affinity, TextBlockPosition, EditorEngine, BlockSpan};
/// use stratalith_markdown::{parse, paste_command, serialize_fragment};
///
/// let doc = parse("Start")?;
/// let target = BlockSpan::caret(TextBlockPosition {
///     block: doc.blocks()[0], offset: 5, affinity: Affinity::Upstream,
/// });
/// let mut editor = EditorEngine::new(doc, target)?;
///
/// let command = paste_command(&editor, editor.selection(), "**bold**")?.unwrap();
/// editor.execute(command, editor.selection(), None)?;
/// let output = serialize_fragment(editor.document())?;
///
/// assert_eq!(output, "Start**bold**");
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub fn paste_command(
    editor: &EditorEngine,
    target: Selection,
    text: &str,
) -> Result<Option<Command>, MarkdownError> {
    DEFAULT.with(|md| md.paste_command(editor, target, text))
}
