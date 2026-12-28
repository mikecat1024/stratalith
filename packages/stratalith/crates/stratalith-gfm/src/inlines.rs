use stratalith_markdown_core::{
    InlineExtension, InlineInput, InlineMatch, InlineValue, MarkdownError,
};

pub(super) struct Strike;

impl InlineExtension for Strike {
    fn id(&self) -> &'static str {
        "gfm.strikethrough"
    }
    fn marker(&self) -> char {
        '~'
    }

    fn escape_literal(&self, text: &str, offset: usize) -> bool {
        text[offset..].starts_with('~')
    }

    fn scan(&self, input: &mut InlineInput<'_>) -> Option<InlineMatch> {
        if input.source[..input.offset].ends_with('~') {
            return None;
        }
        self.parse(&input.source[input.offset..])
    }

    fn parse(&self, source: &str) -> Option<InlineMatch> {
        let width = source.bytes().take_while(|b| *b == b'~').count();
        let body = &source[width..];
        if !(1..=2).contains(&width) || body.starts_with(char::is_whitespace) {
            return None;
        }
        let mut chars = body.char_indices().peekable();
        while let Some((i, c)) = chars.next() {
            match c {
                '\\' => {
                    chars.next();
                }
                '~' => {
                    let mut count = 1;
                    while chars.next_if(|(_, c)| *c == '~').is_some() {
                        count += 1;
                    }
                    if count == width && !body[..i].ends_with(char::is_whitespace) {
                        return Some(InlineMatch {
                            bytes: width + i + width,
                            value: InlineValue::Atom(body[..i].into()),
                        });
                    }
                }
                _ => {}
            }
        }
        None
    }

    fn write(&self, data: &str) -> Result<String, MarkdownError> {
        for mark in ["~~", "~"] {
            let source = format!("{mark}{data}{mark}");
            if self.parse(&source).is_some_and(|m| m.bytes == source.len()) {
                return Ok(source);
            }
        }
        Err(MarkdownError::Unrepresentable(
            "Invalid strikethrough content",
        ))
    }
}
