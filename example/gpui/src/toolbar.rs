//! Controls are laid out after the document. Their hit areas never change text wrapping.
use super::*;
use std::{cell::RefCell, collections::HashMap, rc::Rc};

type Rect = Bounds<Pixels>;
type PointPx = Point<Pixels>;

#[derive(Default)]
struct Table {
    rows: Vec<Rect>,
    columns: Vec<Rect>,
}

#[derive(Default)]
struct Layout {
    blocks: Vec<Rect>,
    tables: HashMap<NodeId, Table>,
    buttons: Vec<Button>,
}

#[derive(Clone, Copy, PartialEq)]
struct Cell {
    table: NodeId,
    row: usize,
    column: usize,
}

#[derive(Clone, Copy, PartialEq)]
struct Target {
    block: usize,
    cell: Option<Cell>,
}

#[derive(Clone, Copy, PartialEq)]
enum Handle {
    Block,
    Row,
    Column,
}

#[derive(Clone, Copy, PartialEq)]
enum Tool {
    Grip(Handle),
    Edit(BlockAction<'static>),
}

struct Button {
    bounds: Rect,
    tool: Tool,
    label: &'static str,
    enabled: bool,
}

#[derive(Clone, Copy)]
enum Gesture {
    Hover,
    Gutter {
        start: PointPx,
    },
    Pressed {
        tool: Tool,
        start: PointPx,
        menu: Option<Handle>,
    },
    Drag {
        handle: Handle,
        gap: usize,
    },
    Menu(Handle),
}

#[derive(Clone, Copy)]
struct Active {
    target: Target,
    gesture: Gesture,
}

#[derive(Default)]
pub(super) struct Controls {
    layout: Rc<RefCell<Layout>>,
    active: Option<Active>,
}

impl Gesture {
    fn menu(self) -> Option<Handle> {
        match self {
            Self::Menu(handle) => Some(handle),
            Self::Pressed { menu, .. } => menu,
            _ => None,
        }
    }
}

impl Layout {
    fn hit(&self, p: PointPx) -> Option<&Button> {
        self.buttons.iter().rev().find(|b| b.bounds.contains(&p))
    }

    fn target(&self, p: PointPx) -> Option<Target> {
        let block = self.blocks.iter().position(|b| {
            p.y >= b.top() - px(STYLES.gap / 2.) && p.y < b.bottom() + px(STYLES.gap / 2.)
        })?;
        let cell = self.tables.iter().find_map(|(&table, t)| {
            let row = t
                .rows
                .iter()
                .position(|r| r.top() <= p.y && p.y < r.bottom())?;
            let column = t
                .columns
                .iter()
                .position(|c| c.left() <= p.x && p.x < c.right())?;
            Some(Cell { table, row, column })
        });
        Some(Target { block, cell })
    }

    fn items(&self, target: Target, handle: Handle) -> Option<&[Rect]> {
        match handle {
            Handle::Block => Some(&self.blocks),
            Handle::Row => Some(&self.tables.get(&target.cell?.table)?.rows),
            Handle::Column => Some(&self.tables.get(&target.cell?.table)?.columns),
        }
    }

    fn gap(&self, target: Target, handle: Handle, p: PointPx) -> Option<usize> {
        let items = self.items(target, handle)?;
        Some(items.partition_point(|b| {
            if handle == Handle::Column {
                b.center().x <= p.x
            } else {
                b.center().y <= p.y
            }
        }))
    }

    fn marker(&self, target: Target, handle: Handle, gap: usize) -> Option<Rect> {
        let items = self.items(target, handle)?;
        let last = items.last()?;
        let area = items.first()?.union(last);
        if handle == Handle::Column {
            let rows = self.items(target, Handle::Row)?;
            let table = rows.first()?.union(rows.last()?);
            let x = items.get(gap).map_or(last.right(), |b| b.left());
            Some(Bounds::new(
                point(x - px(1.), table.top()),
                size(px(2.), table.size.height),
            ))
        } else {
            let y = items.get(gap).map_or(last.bottom(), |b| b.top());
            Some(Bounds::new(
                point(area.left(), y - px(1.)),
                size(area.size.width, px(2.)),
            ))
        }
    }

    fn buttons(&self, active: Active, viewport: Rect) -> Option<Vec<Button>> {
        use BlockAction::*;
        let target = active.target;
        let block = self.blocks.get(target.block)?;
        let grip = |x, y, tool, label| Button {
            bounds: Bounds::new(point(x, y), size(px(20.), px(20.))),
            tool,
            label,
            enabled: true,
        };
        let mut buttons = vec![grip(
            block.left() - px(46.),
            block.top(),
            Tool::Grip(Handle::Block),
            "⠿",
        )];
        let Some(cell) = target.cell else {
            return Some(buttons);
        };
        let table = self.tables.get(&cell.table)?;
        let row = table.rows.get(cell.row)?;
        let column = table.columns.get(cell.column)?;
        let area = table.rows.first()?.union(table.rows.last()?);
        let row_handle = grip(
            area.left() - px(21.),
            row.center().y - px(10.),
            Tool::Grip(Handle::Row),
            "⠿",
        );
        let column_handle = grip(
            column.center().x - px(10.),
            area.top() - px(21.),
            Tool::Grip(Handle::Column),
            "⠿",
        );
        if let Some(handle) = active.gesture.menu() {
            let (anchor, options, can_delete) = match handle {
                Handle::Row => (
                    row_handle,
                    [
                        ("Insert row above", InsertRow(cell.row)),
                        ("Insert row below", InsertRow(cell.row + 1)),
                        ("Delete row", DeleteRow),
                    ],
                    table.rows.len() > 1,
                ),
                Handle::Column => (
                    column_handle,
                    [
                        ("Insert column left", InsertColumn(cell.column)),
                        ("Insert column right", InsertColumn(cell.column + 1)),
                        ("Delete column", DeleteColumn),
                    ],
                    table.columns.len() > 1,
                ),
                Handle::Block => return None,
            };
            let x = anchor
                .bounds
                .left()
                .min(viewport.right() - px(166.))
                .max(viewport.left());
            let y = anchor
                .bounds
                .bottom()
                .min(viewport.bottom() - px(96.))
                .max(viewport.top());
            return Some(
                options
                    .into_iter()
                    .enumerate()
                    .map(|(i, (label, action))| Button {
                        bounds: Bounds::new(
                            point(x, y + px(i as f32 * 32.)),
                            size(px(166.), px(32.)),
                        ),
                        tool: Tool::Edit(action),
                        label,
                        enabled: i != 2 || can_delete,
                    })
                    .collect(),
            );
        }
        buttons.extend([
            row_handle,
            column_handle,
            grip(
                area.center().x - px(10.),
                area.bottom(),
                Tool::Edit(AppendRow),
                "+",
            ),
            grip(
                area.right(),
                area.center().y - px(10.),
                Tool::Edit(AppendColumn),
                "+",
            ),
        ]);
        Some(buttons)
    }
}

impl Controls {
    pub(super) fn begin_frame(&mut self) {
        self.layout = Default::default();
    }

    pub(super) fn measure_blocks(
        &self,
        column: Div,
        skip: usize,
        reveal: Option<usize>,
        scroll: ScrollHandle,
    ) -> Div {
        let layout = self.layout.clone();
        column.on_children_prepainted(move |bounds, window, _| {
            if let Some(block) = reveal.and_then(|index| bounds.get(index + skip)) {
                let viewport = scroll.bounds();
                let bottom = block.bottom().min(block.top() + viewport.size.height);
                let delta = (viewport.top() - block.top()).max(px(0.))
                    + (viewport.bottom() - bottom).min(px(0.));
                if delta != px(0.) {
                    let mut offset = scroll.offset();
                    offset.y += delta;
                    scroll.set_offset(offset);
                    window.refresh();
                }
            }
            layout.borrow_mut().blocks = bounds.into_iter().skip(skip).collect();
        })
    }

    pub(super) fn measure_table(&self, element: Div, table: NodeId, row: bool) -> Div {
        let layout = self.layout.clone();
        element.on_children_prepainted(move |bounds, _, _| {
            let mut layout = layout.borrow_mut();
            let t = layout.tables.entry(table).or_default();
            if row {
                t.columns = bounds
            } else {
                t.rows = bounds
            }
        })
    }

    pub(super) fn clear(&mut self) -> bool {
        self.active.take().is_some()
    }

    pub(super) fn cancel(&mut self) -> bool {
        self.active
            .take()
            .is_some_and(|a| !matches!(a.gesture, Gesture::Hover))
    }

    pub(super) fn move_pointer(&mut self, p: PointPx, dragging: bool) -> bool {
        let layout = self.layout.borrow();
        if let Some(active) = &mut self.active {
            let handle = match active.gesture {
                Gesture::Menu(_) => return false,
                Gesture::Pressed {
                    tool: Tool::Grip(handle),
                    start,
                    ..
                } if dragging => {
                    if (p.x - start.x).abs().max((p.y - start.y).abs()) < px(4.) {
                        return false;
                    }
                    Some(handle)
                }
                Gesture::Drag { handle, .. } if dragging => Some(handle),
                _ => None,
            };
            if let Some(handle) = handle {
                if let Some(gap) = layout.gap(active.target, handle, p) {
                    active.gesture = Gesture::Drag { handle, gap };
                }
                return true;
            }
            if dragging
                || layout
                    .buttons
                    .iter()
                    .any(|b| b.bounds.dilate(px(2.)).contains(&p))
            {
                return false;
            }
        }
        let target = layout.target(p);
        if target == self.active.map(|a| a.target) {
            return false;
        }
        self.active = target.map(|target| Active {
            target,
            gesture: Gesture::Hover,
        });
        true
    }

    pub(super) fn pressed(&self) -> bool {
        self.active.is_some_and(|a| {
            matches!(
                a.gesture,
                Gesture::Pressed { .. } | Gesture::Drag { .. } | Gesture::Gutter { .. }
            )
        })
    }

    pub(super) fn down(&mut self, p: PointPx) -> bool {
        let layout = self.layout.borrow();
        let Some(button) = layout.hit(p).filter(|_| self.active.is_some()) else {
            self.active = layout.target(p).and_then(|target| {
                let block = &layout.blocks[target.block];
                (p.x < block.left() || p.x > block.right()).then_some(Active {
                    target,
                    gesture: Gesture::Gutter { start: p },
                })
            });
            return self.active.is_some();
        };
        let Some(active) = &mut self.active else {
            return false;
        };
        if button.enabled {
            let menu = active.gesture.menu();
            active.gesture = Gesture::Pressed {
                tool: button.tool,
                start: p,
                menu,
            };
        }
        true
    }
}

impl Editor {
    pub(super) fn move_control(&mut self, p: PointPx, dragging: bool) -> bool {
        if let Some(Active {
            target,
            gesture: Gesture::Gutter { start },
        }) = self.controls.active
            && dragging
        {
            if (start.y - p.y).abs().max((start.x - p.x).abs()) < px(4.) {
                return false;
            }
            let focus = self.controls.layout.borrow().target(p);
            if let Some(focus) = focus {
                self.select_blocks(target.block, focus.block);
                return true;
            }
            return false;
        }
        self.controls.move_pointer(p, dragging)
    }

    pub(super) fn release_control(&mut self, p: PointPx) {
        if !self.controls.pressed() {
            return;
        }
        let Some(active) = self.controls.active.take() else {
            return;
        };
        let target = active.target;
        let tool = match active.gesture {
            Gesture::Pressed { tool, .. } => {
                if !self
                    .controls
                    .layout
                    .borrow()
                    .hit(p)
                    .is_some_and(|b| b.tool == tool)
                {
                    return;
                }
                tool
            }
            Gesture::Drag { handle, gap } => match handle {
                Handle::Block => {
                    self.select_block(target.block);
                    self.edit(Command::MoveBlocksTo(gap));
                    return;
                }
                Handle::Row => Tool::Edit(BlockAction::MoveRow(gap)),
                Handle::Column => Tool::Edit(BlockAction::MoveColumn(gap)),
            },
            _ => return,
        };
        match tool {
            Tool::Grip(Handle::Block) => self.select_block(target.block),
            Tool::Grip(handle) => {
                self.controls.active = Some(Active {
                    target,
                    gesture: Gesture::Menu(handle),
                })
            }
            Tool::Edit(action) => {
                let Some(cell) = target.cell else { return };
                let doc = self.engine.document();
                let Some(&id) = doc
                    .node(cell.table)
                    .and_then(|table| table.children().get(cell.row))
                    .and_then(|row| doc.node(*row))
                    .and_then(|row| row.children().get(cell.column))
                else {
                    return;
                };
                let Ok(selection) =
                    self.engine
                        .view()
                        .track_selection(BlockSpan::caret(TextBlockPosition {
                            block: id,
                            offset: 0,
                            affinity: Affinity::Downstream,
                        }))
                else {
                    return;
                };
                // A previous block selection must not intercept the cell transaction.
                if self.engine.set_selection(selection).is_ok() {
                    self.action(selection, action);
                }
            }
        }
    }

    fn select_block(&mut self, index: usize) {
        if self
            .selected_roots()
            .is_some_and(|range| range.contains(&index))
        {
            return;
        }
        self.select_blocks(index, index);
    }

    fn select_blocks(&mut self, anchor: usize, focus: usize) {
        let blocks = self.engine.document().blocks();
        if let Ok(selection) = self
            .engine
            .view()
            .track_blocks(blocks[anchor], blocks[focus])
        {
            let _ = self.engine.set_selection(selection);
            self.vertical_origin = None;
        }
    }

    pub(super) fn control_layer(&self, background: u32, foreground: u32) -> impl IntoElement {
        let active = self.controls.active;
        let layout = self.controls.layout.clone();
        let scroll = self.scroll.clone();
        canvas(
            move |_, window, cx| {
                let mut elements = Vec::new();
                let mut layout = layout.borrow_mut();
                let Some(active) = active else {
                    return elements;
                };
                layout.buttons = layout.buttons(active, scroll.bounds()).unwrap_or_default();
                let mut place = |element: Div, bounds: &Rect| {
                    let mut element = element.into_any_element();
                    element.prepaint_as_root(
                        bounds.origin,
                        bounds.size.map(AvailableSpace::Definite),
                        window,
                        cx,
                    );
                    elements.push(element);
                };
                let menu = active.gesture.menu().is_some();
                if menu && let [first, .., last] = layout.buttons.as_slice() {
                    let panel = first.bounds.union(&last.bounds).dilate(px(4.));
                    place(
                        div()
                            .size_full()
                            .rounded_lg()
                            .shadow_md()
                            .bg(rgba(background)),
                        &panel,
                    );
                }
                for button in &layout.buttons {
                    let grip = matches!(button.tool, Tool::Grip(_));
                    let element = div()
                        .size_full()
                        .flex()
                        .items_center()
                        .text_size(px(14.))
                        .line_height(px(18.))
                        .text_color(rgba(foreground))
                        .rounded_md()
                        .when(!menu, |s| {
                            s.justify_center().bg(rgba(background)).shadow_sm()
                        })
                        .when(grip, |s| s.text_color(rgba(STYLES.rule.color)))
                        .when(menu, |s| s.px_2())
                        .when(!button.enabled, |s| s.opacity(0.45))
                        .when(button.enabled, |s| {
                            s.cursor(if grip {
                                CursorStyle::OpenHand
                            } else {
                                CursorStyle::PointingHand
                            })
                            .hover(|s| s.bg(rgba(STYLES.selection)))
                        })
                        .child(button.label);
                    place(element, &button.bounds);
                }
                if let Gesture::Drag { handle, gap } = active.gesture
                    && let Some(line) = layout.marker(active.target, handle, gap)
                {
                    place(
                        div()
                            .size_full()
                            .bg(rgba(STYLES.link.color.unwrap_or(0x387acaff))),
                        &line,
                    );
                }
                elements
            },
            |_, mut elements, window, cx| {
                for element in &mut elements {
                    element.paint(window, cx);
                }
            },
        )
        .absolute()
        .inset_0()
    }
}

#[cfg(test)]
impl Controls {
    pub(super) fn button_center(&self, name: &str) -> Option<PointPx> {
        let layout = self.layout.borrow();
        let button = layout.buttons.iter().find(|b| {
            b.enabled
                && match b.tool {
                    Tool::Grip(Handle::Block) => name == "Block",
                    Tool::Grip(Handle::Row) => name == "Row",
                    Tool::Grip(Handle::Column) => name == "Column",
                    Tool::Edit(BlockAction::AppendColumn) => name == "+ Column",
                    Tool::Edit(BlockAction::AppendRow) => name == "+ Row",
                    _ => b.label == name,
                }
        })?;
        Some(button.bounds.center())
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn single_cell_menu_disables_deletion() {
        use super::*;
        let doc = document([paragraph([])]).unwrap();
        let id = doc.blocks()[0];
        let area = Bounds::new(point(px(50.), px(50.)), size(px(200.), px(50.)));
        let controls = Controls::default();
        let mut layout = controls.layout.borrow_mut();
        layout.blocks.push(area);
        layout.tables.insert(
            id,
            Table {
                rows: vec![area],
                columns: vec![area],
            },
        );
        let target = layout.target(area.center()).unwrap();

        layout.buttons = layout
            .buttons(
                Active {
                    target,
                    gesture: Gesture::Menu(Handle::Row),
                },
                area,
            )
            .unwrap();
        drop(layout);

        assert!(controls.button_center("Insert row below").is_some());
        assert!(controls.button_center("Delete row").is_none());
    }
}
