use super::*;

#[derive(Default)]
pub(super) struct Menu {
    pub(super) query: String,
    pub(super) index: usize,
    pub(super) scroll: ScrollHandle,
}

impl Editor {
    fn choose_slash(&mut self, index: usize) {
        let Some(menu) = self.slash.as_ref() else {
            return;
        };
        let Some(name) = self
            .markdown
            .search_slash(&menu.query)
            .nth(index)
            .map(|item| item.name)
        else {
            return;
        };
        self.slash = None;
        let target = self.engine.selection();
        match self.markdown.slash_command(&self.engine, target, name) {
            Ok(Some(command)) => self.edit(command),
            Ok(None) => {}
            Err(error) => self.message = Some(error.to_string()),
        }
    }

    pub(super) fn slash_key(&mut self, event: &KeyDownEvent, cx: &mut Context<Self>) -> bool {
        let Some(menu) = &mut self.slash else {
            return false;
        };
        let count = self.markdown.search_slash(&menu.query).count();
        match event.keystroke.key.as_str() {
            "escape" => self.slash = None,
            "backspace" if menu.query.is_empty() => self.slash = None,
            "backspace" => {
                menu.query.pop();
                menu.index = 0;
            }
            "up" if count > 0 => menu.index = (menu.index + count - 1) % count,
            "down" if count > 0 => menu.index = (menu.index + 1) % count,
            "enter" => {
                let index = menu.index;
                self.choose_slash(index);
            }
            "v" if event.keystroke.modifiers.platform || event.keystroke.modifiers.control => {
                if let Some(text) = cx.read_from_clipboard().and_then(|item| item.text()) {
                    menu.query.push_str(&text);
                    menu.index = 0;
                }
            }
            "left" | "right" | "tab" | "delete" | "up" | "down" => {}
            _ => return event.keystroke.modifiers.platform || event.keystroke.modifiers.control,
        }
        if let Some(menu) = &self.slash {
            menu.scroll.scroll_to_item(menu.index);
        }
        true
    }

    pub(super) fn slash_panel(&self, background: u32, cx: &Context<Self>) -> Option<AnyElement> {
        let menu = self.slash.as_ref()?;
        let caret = self.engine.view().selection_positions().focus();
        let row = &self.rows[self.row_index(caret)];
        let position = row
            .layout
            .as_ref()
            .and_then(|layout| layout.position_for_index(0))
            .unwrap_or(point(px(32.), px(32.)));
        let query = self.input_text();
        let panel = div()
            .w(px(280.))
            .p_1()
            .bg(rgba(background))
            .rounded_md()
            .shadow_lg()
            .text_sm()
            .child(div().p_2().child(format!("/{query}│")));
        let mut list = div()
            .id("slash-list")
            .max_h(px(245.))
            .overflow_y_scroll()
            .track_scroll(&menu.scroll);
        let items = self.markdown.search_slash(&query).collect::<Vec<_>>();
        if items.is_empty() {
            list = list.child(div().p_2().child("候補なし / No matches"));
        }
        for (index, item) in items.iter().enumerate() {
            list = list.child(
                div()
                    .id(("slash", index))
                    .rounded_sm()
                    .cursor_pointer()
                    .px_2()
                    .py_1()
                    .flex()
                    .justify_between()
                    .when(index == menu.index, |el| el.bg(rgba(0x508cf633)))
                    .hover(|el| el.bg(rgba(0x508cf622)))
                    .child(item.label)
                    .child(format!("/{}", item.name))
                    .on_mouse_down(
                        MouseButton::Left,
                        cx.listener(move |editor, _, window, cx| {
                            cx.stop_propagation();
                            window.prevent_default();
                            if editor.composition.is_none() {
                                editor.choose_slash(index);
                            }
                            cx.notify();
                        }),
                    ),
            );
        }
        Some(
            deferred(
                anchored()
                    .position(position + point(px(0.), px(24.)))
                    .snap_to_window()
                    .child(panel.child(list)),
            )
            .into_any_element(),
        )
    }
}
