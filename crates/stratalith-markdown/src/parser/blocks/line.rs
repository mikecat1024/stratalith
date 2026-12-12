//! A cursor in indentation columns. Consuming part of a tab leaves virtual
//! spaces; unconsumed tabs in literal code or HTML keep their spelling.

#[derive(Clone, Copy)]
pub(super) struct Line<'a> {
    rest: &'a str,
    column: usize,
    spaces: usize,
}

impl<'a> Line<'a> {
    pub(super) fn new(rest: &'a str) -> Self {
        Self {
            rest,
            column: 0,
            spaces: 0,
        }
    }
    pub(super) fn content(self) -> &'a str {
        self.rest.trim_start_matches([' ', '\t'])
    }
    pub(super) fn blank(self) -> bool {
        self.content().is_empty()
    }

    pub(super) fn indent(self) -> usize {
        super::columns::indentation(self.rest.as_bytes(), self.column, self.spaces)
    }

    pub(super) fn skip(self, n: usize) -> Self {
        let (bytes, spaces) =
            super::columns::skip(self.rest.as_bytes(), self.column, self.spaces, n);
        Self {
            rest: &self.rest[bytes..],
            column: self.column + n,
            spaces,
        }
    }

    pub(super) fn write(self, output: &mut String) {
        output.extend(std::iter::repeat_n(' ', self.spaces));
        output.push_str(self.rest);
        output.push('\n');
    }
}
