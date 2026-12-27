use super::*;
use text::byte_for_utf16;

/// The OS may replace marked text repeatedly. Keep it outside the engine until
/// commit so an IME conversion occupies a single undo step.
pub(super) struct Composition {
    pub(super) target: Range<usize>,
    pub(super) text: String,
    pub(super) selected: Range<usize>,
}

impl Editor {
    fn plain_text(&self) -> String {
        if self.preview.is_some() {
            return String::new();
        }
        if let Some(menu) = &self.slash {
            return menu.query.clone();
        }
        self.rows
            .iter()
            .map(|row| row.text.as_str())
            .collect::<Vec<_>>()
            .join("\n")
    }

    pub(super) fn input_text(&self) -> String {
        let mut text = self.plain_text();
        if let Some(mark) = &self.composition {
            text.replace_range(mark.target.clone(), &mark.text);
        }
        text
    }

    pub(super) fn global_byte(&self, pos: TextBlockPosition) -> usize {
        let index = self.row_index(pos);
        self.rows[index].start + self.rows[index].boundaries[pos.offset]
    }

    fn position_at_byte(&self, mut byte: usize) -> TextBlockPosition {
        for row in &self.rows {
            if byte <= row.text.len() {
                return row.position(byte);
            }
            byte -= row.text.len() + 1;
        }
        self.rows.last().unwrap().position(usize::MAX)
    }

    pub(super) fn selected_roots(&self) -> Option<Range<usize>> {
        let selection @ Selection::Block(_) = self.engine.selection() else {
            return None;
        };
        self.engine.selected_block_range(selection).ok()
    }

    pub(super) fn selected_bytes(&self) -> Range<usize> {
        if let Some(range) = self.selected_roots() {
            let doc = self.engine.document();
            let roots: std::collections::HashSet<_> = doc.blocks()[range].iter().copied().collect();
            let mut rows = self.rows.iter().filter(|row| {
                doc.find_ancestor_or_self(row.id, |node| node.parent().is_none())
                    .is_ok_and(|root| roots.contains(&root.id()))
            });
            if let Some(first) = rows.next() {
                let last = rows.next_back().unwrap_or(first);
                return first.start..last.start + last.text.len();
            }
        }
        let selection = self.engine.view().selection_positions();
        let a = self.global_byte(selection.anchor());
        let b = self.global_byte(selection.focus());
        a.min(b)..a.max(b)
    }

    fn input_selection(&self) -> Range<usize> {
        if self.preview.is_some() {
            return 0..0;
        }
        if let Some(menu) = &self.slash {
            let end = menu.query.len();
            end..end
        } else {
            self.selected_bytes()
        }
    }

    fn replacement(&self, range: Option<Range<usize>>, new: &str) -> (Range<usize>, String, usize) {
        if range.is_none() && self.composition.is_none() {
            return (self.input_selection(), new.into(), 0);
        }
        let text = self.input_text();
        let requested = range.map(|r| byte_for_utf16(&text, r.start)..byte_for_utf16(&text, r.end));
        let Some(mark) = &self.composition else {
            return (
                requested.unwrap_or_else(|| self.input_selection()),
                new.into(),
                0,
            );
        };
        let marked = mark.target.start..mark.target.start + mark.text.len();
        let r = requested.unwrap_or(marked.clone());
        let start = r.start.min(marked.start);
        let end = r.end.max(marked.end);
        let mut replacement = text[start..r.start].to_owned();
        let prefix = replacement.len();
        replacement.push_str(new);
        replacement.push_str(&text[r.end..end]);
        (
            start..end - marked.len() + mark.target.len(),
            replacement,
            prefix,
        )
    }

    fn commit(&mut self, range: Range<usize>, text: String) {
        if self.preview.is_some() {
            self.composition = None;
            if !text.is_empty() {
                self.insert_exit(&text);
            }
            return;
        }
        if let Some(menu) = &mut self.slash {
            menu.query.replace_range(range, &text);
            menu.index = 0;
            menu.scroll.scroll_to_item(0);
            self.composition = None;
            return;
        }
        if let Some(query) = text.strip_prefix(['/', '／'])
            && self.markdown.search_slash(query).next().is_some()
            && range == self.selected_bytes()
            && self
                .markdown
                .can_slash(&self.engine, self.engine.selection())
        {
            self.controls.clear();
            self.composition = None;
            self.slash = Some(slash::Menu {
                query: query.into(),
                ..Default::default()
            });
            return;
        }
        let target = if range == self.selected_bytes() {
            self.engine.selection()
        } else {
            self.engine
                .view()
                .track_selection(BlockSpan::new(
                    self.position_at_byte(range.start),
                    self.position_at_byte(range.end),
                ))
                .unwrap()
        };
        self.action(target, BlockAction::Input(&text));
    }

    pub(super) fn finish_composition(&mut self) {
        if let Some(mark) = self.composition.take() {
            self.commit(mark.target, mark.text);
        }
    }
}

impl EntityInputHandler for Editor {
    fn text_for_range(
        &mut self,
        range: Range<usize>,
        actual: &mut Option<Range<usize>>,
        _: &mut Window,
        _: &mut Context<Self>,
    ) -> Option<String> {
        let text = self.input_text();
        let range = byte_for_utf16(&text, range.start)..byte_for_utf16(&text, range.end);
        *actual = Some(
            text[..range.start].encode_utf16().count()..text[..range.end].encode_utf16().count(),
        );
        Some(text[range].into())
    }

    fn selected_text_range(
        &mut self,
        _: bool,
        _: &mut Window,
        _: &mut Context<Self>,
    ) -> Option<UTF16Selection> {
        let text = self.input_text();
        let (bytes, reversed) = if let Some(m) = &self.composition {
            (
                m.target.start + m.selected.start..m.target.start + m.selected.end,
                false,
            )
        } else if self.slash.is_some() || self.preview.is_some() {
            (self.input_selection(), false)
        } else {
            let sel = self.engine.view().selection_positions();
            (
                self.selected_bytes(),
                self.global_byte(sel.anchor()) > self.global_byte(sel.focus()),
            )
        };
        Some(UTF16Selection {
            range: text[..bytes.start].encode_utf16().count()
                ..text[..bytes.end].encode_utf16().count(),
            reversed,
        })
    }

    fn marked_text_range(&self, _: &mut Window, _: &mut Context<Self>) -> Option<Range<usize>> {
        let mark = self.composition.as_ref()?;
        let start = self.plain_text()[..mark.target.start]
            .encode_utf16()
            .count();
        Some(start..start + mark.text.encode_utf16().count())
    }

    fn unmark_text(&mut self, _: &mut Window, cx: &mut Context<Self>) {
        self.finish_composition();
        cx.notify();
    }

    fn replace_text_in_range(
        &mut self,
        range: Option<Range<usize>>,
        new: &str,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if range.is_none()
            && self.composition.is_none()
            && self.preview.is_none()
            && self.slash.is_none()
            && !new.starts_with(['/', '／'])
        {
            self.action(self.engine.selection(), BlockAction::Input(new));
        } else {
            let (target, text, _) = self.replacement(range, new);
            self.commit(target, text);
        }
        cx.notify();
    }

    fn replace_and_mark_text_in_range(
        &mut self,
        range: Option<Range<usize>>,
        new: &str,
        selected: Option<Range<usize>>,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let (target, text, prefix) = self.replacement(range, new);
        let selected = selected
            .map(|r| prefix + byte_for_utf16(new, r.start)..prefix + byte_for_utf16(new, r.end))
            .unwrap_or(prefix + new.len()..prefix + new.len());
        self.composition = Some(Composition {
            target,
            text,
            selected,
        });
        self.reveal = true;
        cx.notify();
    }

    fn bounds_for_range(
        &mut self,
        range: Range<usize>,
        _: Bounds<Pixels>,
        _: &mut Window,
        _: &mut Context<Self>,
    ) -> Option<Bounds<Pixels>> {
        let text = self.input_text();
        let byte = byte_for_utf16(&text, range.start);
        if let Some(preview) = &self.preview {
            let layout = preview.layout.as_ref()?;
            return Some(Bounds::new(
                layout.position_for_index(byte)?,
                size(px(1.), layout.line_height()),
            ));
        }
        let (pos, delta) = if self.slash.is_some() {
            (self.engine.view().selection_positions().focus(), 0)
        } else if let Some(m) = &self.composition
            && byte >= m.target.start
        {
            let end = m.target.start + m.text.len();
            if byte <= end {
                (self.position_at_byte(m.target.start), byte - m.target.start)
            } else {
                (self.position_at_byte(byte - end + m.target.end), 0)
            }
        } else {
            (self.position_at_byte(byte), 0)
        };
        let row = &self.rows[self.row_index(pos)];
        let layout = row.layout.as_ref()?;
        Some(Bounds::new(
            layout.position_for_index(row.boundaries[pos.offset] + delta)?,
            size(px(1.), layout.line_height()),
        ))
    }

    fn character_index_for_point(
        &mut self,
        p: Point<Pixels>,
        _: &mut Window,
        _: &mut Context<Self>,
    ) -> Option<usize> {
        if self.slash.is_some() || self.preview.is_some() {
            return None;
        }
        let byte = self.global_byte(self.hit(p)?);
        Some(self.plain_text()[..byte].encode_utf16().count())
    }
}
