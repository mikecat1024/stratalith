use crate::{Markdown, MarkdownError};
use stratalith_core::{Command, EditorEngine};
use stratalith_document::{BlockSpan, Node, NodeKind, TextBlockPosition, kind};

impl Markdown<'_> {
    pub(super) fn inline_shortcut(
        &self,
        editor: &EditorEngine,
        span: BlockSpan,
        text: &str,
    ) -> Result<Option<Command>, MarkdownError> {
        use stratalith_document::{TextBlock, builder};
        let at = span.focus();
        if text.is_empty()
            || span.anchor().block != at.block
            || span.anchor().offset != at.offset
            || !self
                .inline_extensions()
                .any(|codec| codec.finishes_input(text))
        {
            return Ok(None);
        }
        let doc = editor.document();
        let block = TextBlock::new(doc, at.block).map_err(MarkdownError::Position)?;
        let mut offset = 0;
        for leaf in block.cursor_walk() {
            let end = offset + usize::from(leaf.cursor_len());
            if offset < at.offset
                && at.offset <= end
                && let Some(NodeKind::Text(kind::Text(value))) = doc.node(leaf.id()).map(Node::kind)
            {
                let mut prefix: String = value.chars().take(at.offset - offset).collect();
                let typed = prefix.len();
                prefix.push_str(text);
                let Ok(Some(atom)) = crate::parser::parse_inline_shortcut(&prefix, &self.inlines)
                else {
                    return Ok(None);
                };
                if atom.start > typed
                    || !self
                        .inline_extensions()
                        .any(|codec| codec.id() == atom.value.id && codec.finishes_input(text))
                {
                    return Ok(None);
                }
                let start = TextBlockPosition {
                    offset: offset + prefix[..atom.start].chars().count(),
                    ..at
                };
                let target = editor
                    .view()
                    .track_selection(BlockSpan::new(start, at))
                    .map_err(MarkdownError::Position)?;
                let fragment =
                    builder::document([builder::paragraph([builder::inline(atom.value, [])])])?;
                return Ok(Some(Command::Paste { target, fragment }));
            }
            offset = end;
        }
        Ok(None)
    }
}
