use super::*;
use stratalith::markdown::ParagraphIntent;

pub(super) struct Preview {
    pub(super) after: NodeId,
    pub(super) level: usize,
    pub(super) layout: Option<TextLayout>,
}

impl Editor {
    pub(super) fn preview_exit(&mut self, level: usize) -> bool {
        let at = self.engine.view().selection_positions().focus();
        let Some(stop) = self.markdown.paragraph_exit(
            self.engine.document(),
            at.block,
            ParagraphIntent::Down(level),
            "",
        ) else {
            return false;
        };
        self.preview = Some(Preview {
            after: stop.after,
            level,
            layout: None,
        });
        self.reveal = true;
        self.controls.clear();
        true
    }

    pub(super) fn insert_exit(&mut self, text: &str) {
        let at = self.engine.view().selection_positions().focus();
        let intent = self
            .preview
            .take()
            .map_or(ParagraphIntent::Insert, |preview| {
                ParagraphIntent::Down(preview.level)
            });
        if let Some(stop) =
            self.markdown
                .paragraph_exit(self.engine.document(), at.block, intent, text)
        {
            self.edit(stop.command);
        }
    }

    pub(super) fn preview_key(
        &mut self,
        key: &str,
        shortcut: bool,
        cx: &mut Context<Self>,
    ) -> bool {
        let Some(preview) = &self.preview else {
            return false;
        };
        let level = preview.level;
        match key {
            "down" => {
                self.preview_exit(level + 1);
            }
            "up" if level > 0 => {
                self.preview_exit(level - 1);
            }
            "up" | "left" | "escape" | "backspace" | "delete" => {
                self.preview = None;
                self.reveal = true;
            }
            "enter" => self.insert_exit(""),
            "right" | "tab" => {}
            "v" if shortcut => {
                if let Some(text) = cx.read_from_clipboard().and_then(|item| item.text()) {
                    self.insert_exit(&text);
                }
            }
            _ => return false,
        }
        true
    }

    pub(super) fn preview_element(&mut self, foreground: Hsla, window: &Window) -> Div {
        let after = self.preview.as_ref().unwrap().after;
        let index = self.rows.len();
        self.rows.push(BlockText::empty(after));
        let selection = RenderSelection {
            bytes: 0..0,
            caret: Some(TextBlockPosition {
                block: after,
                offset: 0,
                affinity: Affinity::Downstream,
            }),
        };
        let element = self.text_element(index, &selection, false, foreground, window);
        self.preview.as_mut().unwrap().layout = self.rows.pop().unwrap().layout;
        element
    }
}
