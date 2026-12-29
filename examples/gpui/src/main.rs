mod images;
mod input;
mod navigation;
mod notes;
mod paragraph_exit;
mod presentation;
#[cfg(feature = "sync")]
mod relay;
mod save;
mod slash;
mod text;
mod toolbar;

use gpui::prelude::*;
use gpui::*;
use presentation::STYLES;
use std::ops::{Deref, DerefMut, Range};
use std::time::Instant;
use stratalith_core::builder::{document, paragraph};
use stratalith_core::{
    Affinity, BlockSpan, Command, EditorEngine, NodeId, NodeKind, TextBlockPosition,
};
use stratalith_core::{Selection, SelectionAction, kind};
use stratalith_markdown::{BlockAction, Markdown};
use text::{BlockText, EditorText};

const PLACEHOLDER: &str =
    "Start typing. Type # followed by a space for a heading, or **text** for bold.";

enum EditingSession {
    Local(EditorEngine),
    #[cfg(feature = "sync")]
    Shared(relay::Peer),
}

impl Deref for EditingSession {
    type Target = EditorEngine;
    fn deref(&self) -> &EditorEngine {
        match self {
            Self::Local(engine) => engine,
            #[cfg(feature = "sync")]
            Self::Shared(peer) => &peer.session.replica,
        }
    }
}

impl DerefMut for EditingSession {
    fn deref_mut(&mut self) -> &mut EditorEngine {
        match self {
            Self::Local(engine) => engine,
            #[cfg(feature = "sync")]
            Self::Shared(peer) => &mut peer.session.replica,
        }
    }
}

impl EditingSession {
    fn edit(
        &mut self,
        command: Command,
        now: Option<std::time::Duration>,
        markdown: &Markdown<'_>,
    ) -> Result<bool, String> {
        let selection = self.selection();
        #[cfg(feature = "sync")]
        let shared = matches!(self, Self::Shared(_));
        let operations = self
            .execute_with_structure_check(command, selection, now, |before, after| {
                markdown.accepts_structure(before, after)
            })
            .map_err(|e| e.to_string())?;
        let changed = !operations.is_empty();
        #[cfg(feature = "sync")]
        if shared && changed {
            let bytes = operations.iter().map(|op| op.to_bytes()).collect();
            if let Self::Shared(peer) = self {
                peer.publish(bytes)?;
            }
        }
        Ok(changed)
    }
}

struct Editor {
    engine: EditingSession,
    markdown: Markdown<'static>,
    focus: FocusHandle,
    rows: Vec<BlockText>,
    started: Instant,
    message: Option<String>,
    draft: Option<save::Autosave>,
    draft_status: String,
    saving: bool,
    preview: Option<paragraph_exit::Preview>,
    slash: Option<slash::Menu>,
    composition: Option<input::Composition>,
    scroll: ScrollHandle,
    controls: toolbar::Controls,
    pressing_task: bool,
    reveal: bool,
    vertical_origin: Option<TextBlockPosition>,
}

impl Editor {
    fn new(
        storage: std::io::Result<save::Draft>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Self {
        let (engine, draft, draft_status) =
            match storage.and_then(|draft| Ok((draft.restore()?, draft))) {
                Ok((engine, draft)) => match draft.start(cx) {
                    Ok(draft) => (engine, Some(draft), String::new()),
                    Err(error) => (engine, None, format!("Autosave unavailable: {error}")),
                },
                Err(error) => (None, None, format!("Autosave unavailable: {error}")),
            };
        let engine = engine.unwrap_or_else(Self::empty_engine);
        Self::with_session(
            EditingSession::Local(engine),
            draft,
            draft_status,
            window,
            cx,
        )
    }

    fn empty_engine() -> EditorEngine {
        let doc = document([paragraph([])]).unwrap();
        let at = TextBlockPosition {
            block: doc.blocks()[0],
            offset: 0,
            affinity: Affinity::Downstream,
        };
        EditorEngine::new(doc, BlockSpan::caret(at)).unwrap()
    }

    fn with_session(
        mut engine: EditingSession,
        draft: Option<save::Autosave>,
        draft_status: String,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Self {
        engine.set_text_boundary(navigation::unicode_boundary);
        let focus = cx.focus_handle();
        window.focus(&focus);
        let rows = BlockText::rows(engine.document());
        Self {
            engine,
            markdown: stratalith_example_markdown::dialect(),
            draft,
            draft_status,
            focus,
            rows,
            started: Instant::now(),
            message: None,
            saving: false,
            preview: None,
            slash: None,
            composition: None,
            scroll: ScrollHandle::new(),
            controls: toolbar::Controls::default(),
            pressing_task: false,
            reveal: false,
            vertical_origin: None,
        }
    }

    fn action(&mut self, target: stratalith_core::Selection, action: BlockAction<'_>) {
        match self.markdown.command(&self.engine, target, action) {
            Ok(command) => self.edit(command),
            Err(error) => self.message = Some(error.to_string()),
        }
    }

    fn edit(&mut self, command: Command) {
        self.edit_at(command, Some(self.started.elapsed()));
    }

    fn edit_at(&mut self, command: Command, now: Option<std::time::Duration>) {
        self.controls.clear();
        self.preview = None;
        self.slash = None;
        self.composition = None;
        self.vertical_origin = None;
        self.reveal = matches!(command, Command::MoveCaret(_) | Command::Select(_));
        match self.engine.edit(command, now, &self.markdown) {
            Ok(changed) => {
                self.message = None;
                if changed {
                    self.rows = BlockText::rows(self.engine.document());
                    self.reveal = true;
                    if let Some(draft) = &self.draft {
                        draft.enqueue(self.engine.snapshot());
                    }
                }
            }
            Err(e) => self.message = Some(e.to_string()),
        }
    }

    fn select(&mut self, pos: TextBlockPosition, extend: bool) {
        self.vertical_origin = None;
        self.preview = None;
        let anchor = if extend {
            self.engine.view().selection_positions().anchor()
        } else {
            pos
        };
        if let Err(e) = self
            .engine
            .view()
            .track_selection(BlockSpan::new(anchor, pos))
            .and_then(|s| self.engine.set_selection(s))
        {
            self.message = Some(e.to_string());
        }
    }

    fn row_index(&self, pos: TextBlockPosition) -> usize {
        self.rows.iter().position(|r| r.id == pos.block).unwrap()
    }

    fn hit(&self, point: Point<Pixels>) -> Option<TextBlockPosition> {
        let mut nearest = None;
        for row in &self.rows {
            let Some(layout) = &row.layout else { continue };
            let byte = layout.index_for_position(point).unwrap_or_else(|i| i);
            let bounds = layout.bounds();
            let distance = (bounds.top() - point.y)
                .max(point.y - bounds.bottom())
                .max(px(0.));
            let horizontal = (bounds.left() - point.x)
                .max(point.x - bounds.right())
                .max(px(0.));
            let distance = (distance, horizontal);
            if nearest.is_none_or(|(d, _)| distance < d) {
                nearest = Some((distance, row.position(byte)));
            }
        }
        nearest.map(|(_, p)| p)
    }

    fn activate_task(&mut self, row: usize, point: Point<Pixels>) -> bool {
        let row = &self.rows[row];
        if row.task.is_none() {
            return false;
        }
        let Some(layout) = &row.layout else {
            return false;
        };
        let Some(left) = layout.position_for_index(0) else {
            return false;
        };
        if point.x < left.x
            || point.x >= left.x + px(presentation::CHECKBOX_SIZE)
            || point.y < left.y
            || point.y >= left.y + layout.line_height()
        {
            return false;
        }
        let at = row.position(row.boundaries[1]);
        let Some(command) = self
            .markdown
            .activate_leading_inline(self.engine.document(), at)
        else {
            return false;
        };
        self.select(at, false);
        self.edit(command);
        true
    }

    fn navigate(&mut self, key: &str, shift: bool, edge: bool, word: bool) {
        let selection = self.engine.view().selection_positions();
        let pos = selection.focus();
        let index = self.row_index(pos);
        let row = &self.rows[index];
        let byte = row.boundaries[pos.offset];
        let vertical = matches!(key, "up" | "down") && !edge;
        let origin = self.vertical_origin.unwrap_or(pos);
        let next = match key {
            "left" | "right" if !shift && selection.anchor() != pos => {
                let [start, end] = selection.ordered_endpoints(self.engine.document()).unwrap();
                if key == "left" { start } else { end }
            }
            "home" if edge || word => self.rows[0].position(0),
            "end" if edge || word => self.rows.last().unwrap().position(usize::MAX),
            "home" => row.line_edge(byte, false),
            "end" => row.line_edge(byte, true),
            "left" if edge => row.line_edge(byte, false),
            "right" if edge => row.line_edge(byte, true),
            "up" if edge => self.rows[0].position(0),
            "down" if edge => self.rows.last().unwrap().position(usize::MAX),
            "up" | "down" => self.vertical_position(index, pos, origin, key == "up"),
            _ => pos,
        };
        if key == "down"
            && !shift
            && !word
            && !edge
            && next == pos
            && selection.anchor() == pos
            && self.preview_exit(0)
        {
            return;
        }
        self.select(next, shift);
        if vertical {
            self.vertical_origin = Some(origin);
        }
        self.reveal = true;
    }

    fn vertical_position(
        &self,
        index: usize,
        pos: TextBlockPosition,
        origin: TextBlockPosition,
        up: bool,
    ) -> TextBlockPosition {
        let row = &self.rows[index];
        let source = &self.rows[self.row_index(origin)];
        let byte = row.boundaries[pos.offset];
        let source_byte = source.boundaries[origin.offset];
        let step = presentation::vertical_step(self.engine.document(), row.id, up).unwrap_or(1);
        let neighbor = if up {
            index.checked_sub(step)
        } else {
            Some(index + step)
        }
        .and_then(|i| self.rows.get(i));
        if let Some(layout) = &row.layout
            && let Some(mut point) = layout.position_for_index(byte)
            && let Some(goal) = source
                .layout
                .as_ref()
                .and_then(|l| l.position_for_index(source_byte))
        {
            point.x = goal.x;
            point.y += layout.line_height() * if up { -0.5 } else { 1.5 };
            let target = if point.y < layout.bounds().top() || point.y >= layout.bounds().bottom() {
                neighbor.and_then(|row| row.layout.as_ref().map(|layout| (row, layout)))
            } else {
                Some((row, layout))
            };
            if let Some((target, target_layout)) = target {
                if target.id != row.id {
                    let bounds = target_layout.bounds();
                    point.y = if up {
                        bounds.bottom() - px(1.)
                    } else {
                        bounds.top() + px(1.)
                    };
                }
                return target.position(
                    target_layout
                        .index_for_position(point)
                        .unwrap_or_else(|i| i),
                );
            }
        }

        // After an edit the rows exist before their layouts are measured again.
        let column = origin.offset
            - source
                .position(source.logical_line(source_byte).start)
                .offset;
        let current = row.logical_line(byte);
        let destination = if up && current.start > 0 {
            Some((row, row.logical_line(current.start - 1)))
        } else if !up && current.end < row.text.len() {
            Some((row, row.logical_line(current.end + 1)))
        } else {
            neighbor.map(|row| (row, row.logical_line(if up { row.text.len() } else { 0 })))
        };
        destination.map_or(pos, |(row, line)| {
            let offset =
                (row.position(line.start).offset + column).min(row.position(line.end).offset);
            row.position(row.boundaries[offset])
        })
    }

    fn paste(&mut self, text: &str) {
        match self
            .markdown
            .paste_command(&self.engine, self.engine.selection(), text)
        {
            // A plain paste uses ReplaceRange, but must not join adjacent typing.
            Ok(Some(command)) => self.edit_at(command, None),
            Ok(None) => (),
            Err(error) => self.message = Some(error.to_string()),
        }
    }

    fn key(&mut self, event: &KeyDownEvent, window: &mut Window, cx: &mut Context<Self>) {
        if self.composition.is_some() {
            return;
        }
        if self.slash.is_some() {
            if self.slash_key(event, cx) {
                window.prevent_default();
                cx.stop_propagation();
                cx.notify();
            }
            return;
        }
        let key = event.keystroke.key.as_str();
        if key == "escape" && self.controls.cancel() {
            window.prevent_default();
            cx.stop_propagation();
            cx.notify();
            return;
        }
        let mods = event.keystroke.modifiers;
        let shortcut = mods.platform || mods.control;
        let word = if cfg!(target_os = "macos") {
            mods.alt
        } else {
            mods.control
        };
        let sel = self.engine.view().selection_positions();
        let target = self.engine.selection();
        if mods.shift && matches!(key, "left" | "right" | "up" | "down") {
            self.preview = None;
        }
        if self.preview_key(key, shortcut, cx) {
            window.prevent_default();
            cx.stop_propagation();
            cx.notify();
            return;
        }
        match (key, shortcut) {
            ("enter", true)
                if !mods.shift
                    && !mods.alt
                    && matches!(target, Selection::Text(_))
                    && sel.anchor() == sel.focus() =>
            {
                if let Some(command) = self
                    .markdown
                    .activate_leading_inline(self.engine.document(), sel.focus())
                {
                    self.edit(command);
                } else {
                    self.insert_exit("")
                }
            }
            ("s", true) if !mods.shift && !mods.alt => {
                if !event.is_held {
                    self.save_markdown(cx);
                }
            }
            ("z", true) if !mods.shift => self.edit(Command::Undo),
            ("z" | "y", true) => self.edit(Command::Redo),
            ("a", true) if !mods.shift && !mods.alt => {
                self.edit(Command::Select(SelectionAction::SelectAll));
            }
            ("up" | "down", false) if mods.alt && mods.shift => {
                self.edit(if key == "up" {
                    Command::MoveBlocksUp
                } else {
                    Command::MoveBlocksDown
                });
            }
            ("escape", false) => self.edit(Command::Select(SelectionAction::ToggleBlock)),
            ("up" | "down" | "enter", false) if matches!(target, Selection::Block(_)) => {
                let action = match (key, mods.shift) {
                    ("up", true) => SelectionAction::ExtendBlockUp,
                    ("down", true) => SelectionAction::ExtendBlockDown,
                    ("up", false) => SelectionAction::PreviousBlock,
                    ("down", false) => SelectionAction::NextBlock,
                    _ => SelectionAction::ToggleBlock,
                };
                self.edit(Command::Select(action));
            }
            ("left" | "right", _) if word && !mods.platform => {
                self.edit(Command::Select(match (key, mods.shift) {
                    ("left", false) => SelectionAction::WordLeft,
                    ("right", false) => SelectionAction::WordRight,
                    ("left", true) => SelectionAction::ExtendWordLeft,
                    _ => SelectionAction::ExtendWordRight,
                }));
            }
            ("left" | "right", _) if !mods.platform => match (key, mods.shift) {
                ("left", false) => self.action(target, BlockAction::Left),
                ("right", false) => self.action(target, BlockAction::Right),
                ("left", true) => self.edit(Command::Select(SelectionAction::ExtendLeft)),
                _ => self.edit(Command::Select(SelectionAction::ExtendRight)),
            },
            ("c" | "x", true)
                if matches!(target, Selection::Block(_)) || sel.anchor() != sel.focus() =>
            {
                match self.markdown.copy_selection(&self.engine, target) {
                    Ok(text) => {
                        cx.write_to_clipboard(ClipboardItem::new_string(text));
                        if key == "x" {
                            self.edit(Command::ReplaceRange {
                                target: self.engine.selection(),
                                text: String::new(),
                            });
                        }
                    }
                    Err(e) => self.message = Some(e.to_string()),
                }
            }
            ("v", true) => {
                if let Some(text) = cx.read_from_clipboard().and_then(|i| i.text()) {
                    self.paste(&text);
                }
            }
            ("left" | "right" | "up" | "down" | "home" | "end", _) => {
                self.navigate(key, mods.shift, mods.platform, word)
            }
            ("backspace" | "delete", _) if word || mods.platform => {
                let backward = key == "backspace";
                let at = sel.focus();
                let row = &self.rows[self.row_index(at)];
                let edge = row.position(if backward { 0 } else { row.text.len() });
                if matches!(target, Selection::Block(_))
                    || !self.selected_bytes().is_empty()
                    || edge.offset == at.offset
                {
                    self.action(
                        target,
                        if backward {
                            BlockAction::Backspace
                        } else {
                            BlockAction::Delete
                        },
                    );
                } else if !mods.platform {
                    self.edit(if backward {
                        Command::DeleteWordBackward
                    } else {
                        Command::DeleteWordForward
                    });
                } else {
                    self.edit(Command::ReplaceRange {
                        target: self
                            .engine
                            .view()
                            .track_selection(BlockSpan::new(at, edge))
                            .unwrap(),
                        text: String::new(),
                    });
                }
            }
            ("backspace", false) => self.action(target, BlockAction::Backspace),
            ("delete", false) => self.action(target, BlockAction::Delete),
            ("enter", false) if mods.shift => self.edit(Command::InsertHardBreak),
            ("enter", false) => self.action(target, BlockAction::Enter),
            ("tab", false) if mods.shift => self.action(target, BlockAction::BackTab),
            ("tab", false) => self.action(target, BlockAction::Tab),
            _ => return,
        }
        window.prevent_default();
        cx.stop_propagation();
        cx.notify();
    }
}

struct RenderSelection {
    bytes: Range<usize>,
    caret: Option<TextBlockPosition>,
}

impl Editor {
    fn text_element(
        &mut self,
        index: usize,
        selection: &RenderSelection,
        placeholder: bool,
        foreground: Hsla,
        window: &Window,
    ) -> Div {
        let start = self.rows[index].start;
        let preview_row = self.preview.is_some() && selection.caret.is_some();
        let row = &mut self.rows[index];
        let len = row.text.len();
        let local = |byte: usize| byte.saturating_sub(start).min(len);
        let selected = local(selection.bytes.start)..local(selection.bytes.end);
        let mut highlights = Vec::new();
        for (range, style) in &row.styles {
            for (slice, active) in [
                (range.start..range.end.min(selected.start), false),
                (
                    range.start.max(selected.start)..range.end.min(selected.end),
                    true,
                ),
                (range.start.max(selected.end)..range.end, false),
            ] {
                if !slice.is_empty() {
                    let mut style = *style;
                    if active {
                        style.background_color = Some(rgba(STYLES.selection).into());
                    }
                    highlights.push((slice, style));
                }
            }
        }
        let mut text = row.text.clone();
        let mut caret = selection
            .caret
            .filter(|focus| row.id == focus.block)
            .map(|focus| row.boundaries[focus.offset]);
        if let Some(mark) = &self.composition
            && self.slash.is_none()
            && (self.preview.is_none() || preview_row)
        {
            let replaced = local(mark.target.start)..local(mark.target.end);
            let first = (start..=start + len).contains(&mark.target.start);
            if first || !replaced.is_empty() {
                let insert = if first { mark.text.as_str() } else { "" };
                text.replace_range(replaced.clone(), insert);
                highlights.clear();
                if first {
                    highlights.push((
                        replaced.start..replaced.start + insert.len(),
                        HighlightStyle {
                            underline: Some(UnderlineStyle {
                                thickness: px(1.),
                                ..Default::default()
                            }),
                            ..Default::default()
                        },
                    ));
                }
                caret = first.then_some(replaced.start + mark.selected.end);
            }
        } else if placeholder {
            text = PLACEHOLDER.into();
            highlights = vec![(
                0..text.len(),
                HighlightStyle {
                    color: Some(rgba(STYLES.placeholder).into()),
                    ..Default::default()
                },
            )];
        }
        if text.is_empty() || text.ends_with('\n') {
            text.push('\u{200b}');
        }
        let styled = StyledText::new(text).with_highlights(highlights);
        let layout = styled.layout().clone();
        row.layout = Some(layout.clone());
        let mut element = div().relative().w_full().child(EditorText(styled));
        if let Some(checked) = row.task {
            element = element.child(presentation::checkbox(checked, foreground));
        }
        if let Some(caret) = caret
            && self.focus.is_focused(window)
        {
            let scroll = self.scroll.clone();
            let reveal = self.reveal;
            element = element.child(
                canvas(
                    |_, _, _| (),
                    move |_, _, window, _| {
                        if let Some(origin) = layout.position_for_index(caret) {
                            let h = layout.line_height();
                            window.paint_quad(fill(
                                Bounds::new(origin, size(px(1.5), h)),
                                foreground,
                            ));
                            if reveal {
                                let viewport = scroll.bounds();
                                let delta = if origin.y < viewport.top() {
                                    viewport.top() - origin.y
                                } else {
                                    (viewport.bottom() - origin.y - h).min(px(0.))
                                };
                                if delta != px(0.) {
                                    let mut offset = scroll.offset();
                                    offset.y += delta;
                                    scroll.set_offset(offset);
                                    window.refresh();
                                }
                            }
                        }
                    },
                )
                .absolute()
                .inset_0(),
            );
        }
        element
    }

    fn block(
        &mut self,
        id: NodeId,
        list_depth: usize,
        next: &mut usize,
        selection: &RenderSelection,
        foreground: Hsla,
        window: &Window,
    ) -> Div {
        let doc = self.engine.document();
        let node = doc.node(id).unwrap();
        let kind = node.kind();
        assert!(kind.is_block(), "expected a block");
        use presentation::{frame, rule};
        match kind {
            NodeKind::Paragraph(_) | NodeKind::Heading(_) | NodeKind::CodeBlock(_) => {
                let placeholder = matches!(kind, NodeKind::Paragraph(_))
                    && doc.blocks() == [id]
                    && self.rows[*next].text.is_empty();
                let style = match kind {
                    NodeKind::Heading(h) => Some(STYLES.headings[h.level as usize]),
                    NodeKind::CodeBlock(_) => Some(STYLES.code),
                    _ => None,
                };
                let mut block = self
                    .text_element(*next, selection, placeholder, foreground, window)
                    .when_some(style, frame);
                for url in &self.rows[*next].images {
                    block = block.child(img(url.clone()).max_w_full());
                }
                *next += 1;
                block
            }
            NodeKind::ThematicBreak(_) => rule(),
            NodeKind::BlockHtml(kind::BlockHtml(value)) => {
                frame(div().w_full(), STYLES.code).child(value.clone())
            }
            _ => {
                let mut group = presentation::Group::new(doc, id);
                let measurement = match kind {
                    NodeKind::ExtensionBlock(ext) if ext.id == "gfm.table" => {
                        if ext.data.is_empty() {
                            node.parent().map(|parent| (parent, true))
                        } else {
                            Some((id, false))
                        }
                    }
                    _ => None,
                };
                let children = node.children().to_vec();
                for (i, child) in children.into_iter().enumerate() {
                    let task = self.rows.get(*next).is_some_and(|row| {
                        row.task.is_some()
                            && self
                                .engine
                                .document()
                                .node(child)
                                .is_some_and(|item| item.children().first() == Some(&row.id))
                    });
                    let body = self.block(
                        child,
                        group.child_depth(list_depth),
                        next,
                        selection,
                        foreground,
                        window,
                    );
                    group = group.child(list_depth, i, body, task);
                    if self
                        .preview
                        .as_ref()
                        .is_some_and(|preview| preview.after == child)
                    {
                        group = group.child(
                            list_depth,
                            i + 1,
                            self.preview_element(foreground, window),
                            false,
                        );
                    }
                }
                if let Some((table, row)) = measurement {
                    self.controls.measure_table(group.element, table, row)
                } else {
                    group.element
                }
            }
        }
    }
}

impl Render for Editor {
    fn render(&mut self, window: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let dark = matches!(
            window.appearance(),
            WindowAppearance::Dark | WindowAppearance::VibrantDark
        );
        let palette = if dark { &STYLES.dark } else { &STYLES.light };
        let foreground = rgba(palette.foreground).into();
        let slash_panel = self.slash_panel(palette.background, cx);
        let page = &STYLES.page;
        let padding = (window.viewport_size().height * page.viewport_fraction)
            .clamp(px(page.min_padding), px(page.max_padding));
        // Resolve the page width on the horizontal flex axis before measuring
        // its height. Otherwise wrapping can outgrow the scrollable area.
        let mut column = div()
            .flex_1()
            .min_w_0()
            .max_w(px(STYLES.page.width))
            .block()
            .py(padding)
            .children(self.message.clone());
        self.controls.begin_frame();
        if self.composition.is_some() {
            self.controls.clear();
        }
        let mut next = 0;
        let bytes = self.selected_bytes();
        let selected = self.selected_roots();
        let selection = RenderSelection {
            caret: (self.preview.is_none() && selected.is_none() && bytes.is_empty())
                .then(|| self.engine.view().selection_positions().focus()),
            bytes,
        };
        for (index, id) in self
            .engine
            .document()
            .blocks()
            .to_vec()
            .into_iter()
            .enumerate()
        {
            let block = self
                .block(id, 0, &mut next, &selection, foreground, window)
                .when(index > 0 || self.message.is_some(), |block| {
                    block.mt(px(STYLES.gap))
                });
            column = column.child(
                block.when(
                    self.composition.is_none()
                        && selected
                            .as_ref()
                            .is_some_and(|range| range.contains(&index)),
                    |block| block.bg(rgba(STYLES.selection)),
                ),
            );
            if self
                .preview
                .as_ref()
                .is_some_and(|preview| preview.after == id)
            {
                column = column.child(self.preview_element(foreground, window).mt(px(STYLES.gap)));
            }
        }
        let reveal_block = if self.reveal
            && let Selection::Block(range) = self.engine.selection()
            && let Ok([_, focus]) = self.engine.view().resolve_blocks(range)
        {
            self.engine
                .document()
                .blocks()
                .iter()
                .position(|id| *id == focus)
        } else {
            None
        };
        let column = self.controls.measure_blocks(
            column,
            usize::from(self.message.is_some()),
            reveal_block,
            self.scroll.clone(),
        );
        self.reveal = false;
        let entity = cx.entity();
        let focus = self.focus.clone();
        let editor = div()
            .id("editor")
            .flex()
            .justify_center()
            .items_start()
            .flex_1()
            .min_h_0()
            .relative()
            .overflow_y_scroll()
            .track_scroll(&self.scroll)
            .px(px(STYLES.page.gutter))
            .text_size(px(STYLES.body.size))
            .line_height(px(STYLES.body.line_height))
            .cursor_text()
            .track_focus(&self.focus)
            .on_key_down(cx.listener(Self::key))
            .on_mouse_down(
                MouseButton::Left,
                cx.listener(|view, event: &MouseDownEvent, window, cx| {
                    view.pressing_task = false;
                    window.focus(&view.focus);
                    if view.preview.is_some() {
                        view.finish_composition();
                        view.preview = None;
                    }
                    if view.slash.take().is_some() {
                        view.composition = None;
                    }
                    if view.composition.is_none() && view.controls.down(event.position) {
                        cx.notify();
                        return;
                    }
                    let pos = view.hit(event.position);
                    view.finish_composition();
                    if let Some(pos) = pos
                        && pos.to_node_position(view.engine.document()).is_ok()
                    {
                        let index = view.row_index(pos);
                        if view.activate_task(index, event.position) {
                            view.pressing_task = true;
                            cx.notify();
                            return;
                        }
                        let row = &view.rows[index];
                        if (event.modifiers.platform || event.modifiers.control)
                            && let Some((_, url)) = row
                                .links
                                .iter()
                                .find(|(range, _)| range.contains(&row.boundaries[pos.offset]))
                        {
                            cx.open_url(url);
                        } else if event.click_count >= 3 {
                            let end = row.position(usize::MAX);
                            view.select(row.position(0), false);
                            view.select(end, true);
                        } else if event.click_count == 2 {
                            let byte = row.boundaries[pos.offset];
                            let left = row.text[..byte]
                                .trim_end_matches(char::is_alphanumeric)
                                .len();
                            let right = row.text.len()
                                - row.text[byte..]
                                    .trim_start_matches(char::is_alphanumeric)
                                    .len();
                            let end = row.position(right);
                            view.select(row.position(left), false);
                            view.select(end, true);
                        } else {
                            view.select(pos, event.modifiers.shift);
                        }
                    }
                    cx.notify();
                }),
            )
            .on_mouse_move(cx.listener(|view, event: &MouseMoveEvent, _, cx| {
                if view.pressing_task && event.dragging() {
                    return;
                }
                if view.controls.pressed() || !event.dragging() {
                    if view.composition.is_none()
                        && view.move_control(event.position, event.dragging())
                    {
                        cx.notify();
                    }
                } else if let Some(pos) = view.hit(event.position) {
                    view.select(pos, true);
                    cx.notify();
                }
            }))
            .on_mouse_up(
                MouseButton::Left,
                cx.listener(|view, event: &MouseUpEvent, _, cx| {
                    view.pressing_task = false;
                    if view.controls.pressed() {
                        view.release_control(event.position);
                        cx.notify();
                    }
                }),
            )
            .on_mouse_up_out(
                MouseButton::Left,
                cx.listener(|view, _, _, cx| {
                    view.pressing_task = false;
                    if view.controls.clear() {
                        cx.notify();
                    }
                }),
            )
            .on_scroll_wheel(cx.listener(|view, _, _, cx| {
                if view.controls.clear() {
                    cx.notify();
                }
            }))
            .on_hover(cx.listener(|view, hovered: &bool, _, cx| {
                if !hovered && !view.controls.pressed() && view.controls.clear() {
                    cx.notify();
                }
            }))
            .child(column)
            .child(self.control_layer(palette.background, palette.foreground))
            .child(
                canvas(
                    |_, _, _| (),
                    move |bounds, _, window, cx| {
                        window.handle_input(&focus, ElementInputHandler::new(bounds, entity), cx);
                    },
                )
                .absolute()
                .inset_0(),
            );
        let save = div()
            .id("save-markdown")
            .cursor_pointer()
            .px_3()
            .py_1()
            .on_click(cx.listener(|view, _, _, cx| view.save_markdown(cx)))
            .child("Export Markdown…");
        div()
            .size_full()
            .flex()
            .flex_col()
            .bg(rgba(palette.background))
            .text_color(foreground)
            .child(editor)
            .children(slash_panel)
            .child(
                div()
                    .flex()
                    .items_center()
                    .justify_end()
                    .child(self.draft_status.clone())
                    .child(save),
            )
    }
}

fn main() {
    #[cfg(feature = "sync")]
    let relay = match std::env::args().skip(1).collect::<Vec<_>>().as_slice() {
        [] => None,
        [flag, address] if flag == "--relay" => Some(address.clone()),
        _ => {
            eprintln!("Usage: stratalith-gpui-example [--relay HOST:PORT]");
            std::process::exit(2);
        }
    };
    let app = Application::new();
    let client = images::ImageClient(app.background_executor());
    app.with_http_client(std::sync::Arc::new(client))
        .run(move |cx| {
            cx.on_window_closed(|cx| cx.quit()).detach();
            cx.open_window(WindowOptions::default(), move |window, cx| {
                #[cfg(not(feature = "sync"))]
                let relay = None;
                window.set_window_title("Stratalith Notes");
                cx.new(|cx| notes::Notebook::new(relay, window, cx))
            })
            .expect("open the Markdown editor window");
            cx.activate(true);
        });
}
