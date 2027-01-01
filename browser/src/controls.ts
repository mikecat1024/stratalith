import {
  type DocumentSelection,
  EditCommand,
  type Markdown,
  blockSelectionTag,
} from "./wasm.js";
import { renderedBlock, renderedIndex, rootAtHeight } from "./rich-text.js";
import { scrollAtEdge } from "./block-drag.js";

type Edit = Markdown["edit"];
type Axis = "row" | "column" | "block" | "item";

type Move = {
  selection: () => DocumentSelection | null;
} & (
  | {
      axis: "item";
      item: HTMLLIElement;
      container: HTMLElement;
      command: typeof EditCommand.MoveListItem;
    }
  | {
      axis: "row" | "column" | "block";
      items: Element[];
      container: Element;
      command: EditCommand;
    }
);

function position(element: HTMLElement, left: number, top: number) {
  Object.assign(element.style, {
    position: "fixed",
    zIndex: "10",
    left: left + "px",
    top: top + "px",
  });
}

function place(element: HTMLElement, left: number, top: number) {
  position(
    element,
    Math.max(0, Math.min(innerWidth - element.offsetWidth, left)),
    Math.max(0, Math.min(innerHeight - element.offsetHeight, top)),
  );
}

function button(label: string, title: string, controlLabel: (label: string) => string) {
  const control = document.createElement("button");
  control.type = "button";
  control.textContent = controlLabel(label);
  control.title = controlLabel(title);
  control.setAttribute("aria-label", control.title);
  control.addEventListener("mousedown", (event) => event.preventDefault());
  return control;
}

function insertion(
  items: Element[],
  axis: Axis,
  event: PointerEvent,
  line: HTMLElement,
  bounds: DOMRect,
) {
  const vertical = axis === "column";
  const boxes = items.map((item) => item.getBoundingClientRect());
  let gap = boxes.findIndex((box, index) => {
    if (vertical) {
      return event.clientX < box.left + box.width / 2;
    }
    if (axis === "item") {
      // A nested list belongs to the item, but is not part of its label.
      const first = items[index].firstElementChild?.getBoundingClientRect();
      if (first) {
        return event.clientY < first.top + first.height / 2;
      }
    }
    return event.clientY < box.top + box.height / 2;
  });
  if (gap < 0) {
    gap = boxes.length;
  }
  const last = boxes[boxes.length - 1];
  line.setAttribute("data-axis", axis);
  if (vertical) {
    Object.assign(line.style, { width: "2px", height: bounds.height + "px" });
    place(line, boxes[gap]?.left ?? last.right, bounds.top);
  } else {
    Object.assign(line.style, { width: bounds.width + "px", height: "2px" });
    const lower = boxes[gap]?.top ?? last.bottom;
    const upper = boxes[gap - 1]?.bottom ?? lower;
    place(line, bounds.left, (upper + lower) / 2 - 1);
  }
  return gap;
}

function listAtHeight(editor: HTMLElement, clientY: number) {
  const root = rootAtHeight(editor, clientY)?.element;
  if (root instanceof HTMLElement && root.matches("ul,ol")) {
    const bounds = root.getBoundingClientRect();
    if (clientY >= bounds.top && clientY <= bounds.bottom) {
      return root;
    }
  }
  return undefined;
}

function destinationList(
  editor: HTMLElement,
  move: Extract<Move, { axis: "item" }>,
  event: PointerEvent,
) {
  // A straight drag along the gutter stays at the original nesting level.
  const source = move.container.getBoundingClientRect();
  if (
    event.clientX < source.left &&
    event.clientY >= source.top &&
    event.clientY <= source.bottom
  ) {
    return move.container;
  }

  // Pointer capture keeps event.target on the grip while crossing list levels.
  const hit = document.elementFromPoint(event.clientX, event.clientY);
  const hovered = hit?.closest<HTMLElement>("ul,ol");
  if (hovered && editor.contains(hovered)) {
    if (move.item.contains(hovered)) {
      return move.container;
    }
    return hovered;
  }
  return listAtHeight(editor, event.clientY);
}

function afterParent(editor: HTMLElement, list: HTMLElement, line?: HTMLElement) {
  const parent = list.parentElement;
  const outer = parent?.parentElement;
  if (!(parent instanceof HTMLLIElement) || !outer) {
    return undefined;
  }
  const index = renderedIndex(editor, outer);
  if (index !== undefined) {
    if (line) {
      itemGuide(
        line,
        outer.getBoundingClientRect().left,
        parent.getBoundingClientRect(),
      );
    }
    return { list: index, gap: Array.from(outer.children).indexOf(parent) + 1 };
  }
  return undefined;
}

function itemGuide(line: HTMLElement, left: number, bounds: DOMRect) {
  line.setAttribute("data-axis", "item");
  Object.assign(line.style, { width: bounds.right - left + "px", height: "2px" });
  place(line, left, bounds.bottom);
}

function underItem(editor: HTMLElement, parent: Element | null, line?: HTMLElement) {
  if (!(parent instanceof HTMLLIElement)) {
    return undefined;
  }
  const index = renderedIndex(editor, parent);
  if (index === undefined) {
    return undefined;
  }
  if (line) {
    const bounds = parent.getBoundingClientRect();
    const left = parent.firstElementChild?.getBoundingClientRect().left ?? bounds.left;
    itemGuide(line, left, bounds);
  }
  return { parent: index };
}

function siblingAtPoint(item: HTMLLIElement, event: PointerEvent) {
  const hovered = document
    .elementFromPoint(event.clientX, event.clientY)
    ?.closest("li");
  if (hovered && hovered !== item && hovered.parentElement === item.parentElement) {
    return hovered;
  }
  return null;
}

function changeDepth(
  editor: HTMLElement,
  move: Extract<Move, { axis: "item" }>,
  event: PointerEvent,
  line: HTMLElement,
  delta: number,
) {
  const label = move.item.firstElementChild?.getBoundingClientRect();
  if (!label || Math.abs(delta) < 16) {
    return undefined;
  }
  const sameRow = event.clientY >= label.top - 4 && event.clientY <= label.bottom + 4;
  if (sameRow) {
    if (delta < 0) {
      return afterParent(editor, move.container, line);
    }
    return underItem(editor, move.item.previousElementSibling, line);
  }

  // Leave the start of another label available for ordinary reordering.
  if (event.clientX < label.left + 20) {
    return undefined;
  }
  return underItem(editor, siblingAtPoint(move.item, event), line);
}

function documentBlocks(editor: HTMLElement) {
  return Array.from(editor.children).filter(
    (element) => !element.hasAttribute("data-paragraph-exit"),
  );
}

function itemRootGap(editor: HTMLElement, event: PointerEvent, line: HTMLElement) {
  const blocks = documentBlocks(editor);
  const tail = blocks.at(-1);
  // The trailing caret stays after the last block, even on a drop below it.
  if (
    tail instanceof HTMLParagraphElement &&
    tail.childNodes.length === 1 &&
    tail.firstChild instanceof HTMLBRElement
  ) {
    blocks.pop();
  }
  return insertion(blocks, "block", event, line, blocks[0].getBoundingClientRect());
}

function dropTarget(
  editor: HTMLElement,
  move: Move,
  event: PointerEvent,
  line: HTMLElement,
  startX: number,
) {
  if (move.axis !== "item") {
    let bounds = move.container.getBoundingClientRect();
    if (move.axis === "block") {
      bounds = move.items[0].getBoundingClientRect();
    }
    return { gap: insertion(move.items, move.axis, event, line, bounds) };
  }

  const itemIndex = renderedIndex(editor, move.item);
  if (itemIndex === undefined) {
    return undefined;
  }
  const depth = changeDepth(editor, move, event, line, event.clientX - startX);
  if (depth) {
    return { item: itemIndex, ...depth };
  }

  const list = destinationList(editor, move, event);
  if (!list) {
    return { item: itemIndex, rootGap: itemRootGap(editor, event, line) };
  }
  const listIndex = renderedIndex(editor, list);
  if (listIndex === undefined || !list.children.length) {
    return undefined;
  }
  const gap = insertion(
    Array.from(list.children),
    "item",
    event,
    line,
    list.getBoundingClientRect(),
  );
  return { item: itemIndex, list: listIndex, gap };
}

function followDrop(
  editor: HTMLElement,
  move: Move,
  line: HTMLElement,
  start: PointerEvent,
  signal: AbortSignal,
) {
  let pointer = start;
  let frame = 0;
  const redraw = () => {
    if (line.isConnected) {
      dropTarget(editor, move, pointer, line, start.clientX);
    }
  };
  const scroll = () => {
    frame = 0;
    if (scrollAtEdge(pointer.clientY)) {
      frame = requestAnimationFrame(scroll);
    }
  };
  signal.addEventListener("abort", () => cancelAnimationFrame(frame), { once: true });
  window.addEventListener("scroll", redraw, { capture: true, signal });
  return (event: PointerEvent) => {
    pointer = event;
    redraw();
    if (
      !frame &&
      move.axis !== "column" &&
      Math.abs(pointer.clientY - start.clientY) > 4
    ) {
      frame = requestAnimationFrame(scroll);
    }
  };
}

function hoverTarget(element: HTMLElement, target: Element, clientY: number) {
  const box = element.getBoundingClientRect();
  if (clientY < box.top - 12 || clientY > box.bottom + 12) {
    return undefined;
  }
  if (element.hasAttribute("data-block-selected")) {
    return element;
  }
  if (target !== element.parentElement && !target.matches("ul,ol,li")) {
    return target.closest("td, th, pre[data-code-block], li") ?? element;
  }
  // Hit-test inside the content column even when approaching from the gutter.
  const row = document.elementFromPoint(box.right - 1, clientY)?.closest("li");
  if (row && element.contains(row)) {
    return row;
  }
  return element;
}

function aligned(offset: { left: number; top: number } | undefined) {
  return offset?.left === window.scrollX && offset.top === window.scrollY;
}

export interface ControlHost {
  editor: HTMLElement;
  signal: AbortSignal;
  controlLabel: (label: string) => string;
}

export function bindControls(
  { editor, signal, controlLabel }: ControlHost,
  current: () => DocumentSelection,
  at: (element: Element) => DocumentSelection | null,
  edit: (...args: Parameters<Edit>) => boolean,
) {
  const layer = document.createElement("div");
  layer.style.position = "fixed";
  layer.className = "editor-controls";
  const line = document.createElement("div");
  Object.assign(line.style, {
    background: "var(--stratalith-drop-color, Highlight)",
    pointerEvents: "none",
  });
  const holder = document.createElement("div");
  const tools = document.createElement("div");
  layer.append(holder, tools);
  document.body.append(layer);
  let dragging: AbortController | undefined;
  let pinned = false;
  let active: Element | undefined;
  let shownAt: { left: number; top: number } | undefined;
  let tableHover:
    | { area: DOMRect; table: HTMLTableElement; alignColumn: () => void }
    | undefined;
  const overTable = ({ clientX, clientY }: PointerEvent) => {
    const area = tableHover?.area;
    return (
      area &&
      clientX >= area.left &&
      clientX <= area.right &&
      clientY >= area.top &&
      clientY <= area.bottom
    );
  };
  const stopDrag = () => {
    dragging?.abort();
    dragging = undefined;
  };
  const hide = () => {
    stopDrag();
    pinned = false;
    tableHover = undefined;
    active?.removeAttribute("data-item-active");
    active = undefined;
    shownAt = undefined;
    layer.hidden = true;
    holder.replaceChildren();
    tools.replaceChildren();
    line.remove();
  };
  hide();
  signal.addEventListener(
    "abort",
    () => {
      stopDrag();
      layer.remove();
    },
    { once: true },
  );
  window.addEventListener(
    "scroll",
    (event) => {
      if (dragging) {
        return;
      }
      if (tableHover && event.target === tableHover.table && !pinned) {
        tableHover.alignColumn();
        return;
      }
      // The pointer can enter a newly visible block before the browser sends
      // the scroll event for the viewport we used to position its handle.
      if (event.target === document && !pinned && aligned(shownAt)) {
        return;
      }
      hide();
    },
    { signal, capture: true },
  );
  window.addEventListener("resize", hide, { signal });
  window.addEventListener("blur", hide, { signal });
  document.addEventListener(
    "keydown",
    (event) => {
      if (event.key === "Escape" && (pinned || dragging)) {
        event.preventDefault();
        event.stopPropagation();
        hide();
        editor.focus();
      }
    },
    { signal, capture: true },
  );
  document.addEventListener(
    "pointerdown",
    (event) => {
      if (event.target instanceof Node && !layer.contains(event.target)) {
        if (
          document.activeElement instanceof HTMLInputElement &&
          layer.contains(document.activeElement)
        ) {
          document.activeElement.blur();
        }
        hide();
      }
    },
    { signal, capture: true },
  );

  const handle = (control: HTMLButtonElement, move: Move, click: () => void) => {
    control.classList.add("drag-handle");
    Object.assign(control.style, { touchAction: "none" });
    control.addEventListener("pointerdown", (start) => {
      if (start.button !== 0 || !start.isPrimary) {
        return;
      }
      start.preventDefault();
      if (pinned) {
        hide();
        editor.focus({ preventScroll: true });
        return;
      }
      const source = move.selection();
      if (!source) {
        return;
      }
      const gesture = new AbortController();
      dragging = gesture;
      control.setPointerCapture(start.pointerId);
      const track = followDrop(editor, move, line, start, gesture.signal);
      control.addEventListener(
        "pointermove",
        (event) => {
          if (!dragging || event.pointerId !== start.pointerId) {
            return;
          }
          if (
            !line.isConnected &&
            Math.hypot(event.clientX - start.clientX, event.clientY - start.clientY) < 4
          ) {
            return;
          }
          if (!line.isConnected) {
            layer.append(line);
            if (move.axis === "item") {
              move.item.setAttribute("data-item-active", "");
            }
          }
          track(event);
        },
        { signal: gesture.signal },
      );
      control.addEventListener("lostpointercapture", hide, { signal: gesture.signal });
      control.addEventListener(
        "pointerup",
        (event) => {
          if (!dragging || event.pointerId !== start.pointerId) {
            return;
          }
          if (!line.isConnected) {
            stopDrag();
            click();
            return;
          }
          const destination = dropTarget(editor, move, event, line, start.clientX);
          hide();
          editor.focus({ preventScroll: true });
          if (destination) {
            edit(move.command, source, undefined, undefined, destination);
          }
        },
        { signal: gesture.signal },
      );
    });
    control.addEventListener("click", (event) => {
      if (event.detail === 0) {
        click();
      }
    });
  };
  const showMenu = (anchor: HTMLElement, panel: HTMLElement) => {
    pinned = true;
    panel.classList.add("editor-menu");
    const rect = anchor.getBoundingClientRect();
    tools.replaceChildren(panel);
    let top = rect.bottom + 4;
    if (top + panel.offsetHeight > innerHeight) {
      top = rect.top - panel.offsetHeight - 4;
    }
    place(panel, rect.left, top);
    panel.addEventListener("keydown", (event) => {
      if (event.key !== "ArrowDown" && event.key !== "ArrowUp") {
        return;
      }
      event.preventDefault();
      const entries = Array.from(
        panel.querySelectorAll<HTMLButtonElement>("button:enabled"),
      );
      const index = entries.findIndex((entry) => entry === document.activeElement);
      const step = { ArrowUp: -1, ArrowDown: 1 }[event.key];
      entries[(index + step + entries.length) % entries.length]?.focus({
        preventScroll: true,
      });
    });
    panel
      .querySelector<HTMLButtonElement>("button:enabled")
      ?.focus({ preventScroll: true });
  };
  const listHandle = (item: HTMLLIElement) => {
    const list = item.parentElement;
    if (!list) {
      return;
    }
    const grip = button("⠿", "Move list item", controlLabel);
    const rect = item.getBoundingClientRect();
    const height = parseFloat(getComputedStyle(item).lineHeight) || rect.height;
    holder.replaceChildren(grip);
    tools.replaceChildren();
    place(grip, list.getBoundingClientRect().left - 24, rect.top + (height - 20) / 2);
    const selection = () => at(item) ?? current();
    handle(
      grip,
      {
        axis: "item",
        item,
        container: list,
        selection,
        command: EditCommand.MoveListItem,
      },
      () => {
        const itemIndex = renderedIndex(editor, item);
        const listIndex = renderedIndex(editor, list);
        if (itemIndex === undefined || listIndex === undefined) {
          return;
        }
        const panel = document.createElement("div");
        const option = (title: string, enabled: boolean, action: () => void) => {
          if (!enabled) {
            return;
          }
          const entry = button(title, title, controlLabel);
          entry.addEventListener("click", () => {
            hide();
            editor.focus({ preventScroll: true });
            action();
          });
          panel.append(entry);
        };
        const move = (gap: number) => {
          edit(EditCommand.MoveListItem, selection(), undefined, undefined, {
            item: itemIndex,
            list: listIndex,
            gap,
          });
        };
        const index = Array.from(list.children).indexOf(item);
        option("Move up", index > 0, () => move(index - 1));
        option("Move down", index + 1 < list.children.length, () => move(index + 2));
        const inner = underItem(editor, item.previousElementSibling);
        if (inner) {
          option("Indent", true, () =>
            edit(EditCommand.MoveListItem, selection(), undefined, undefined, {
              item: itemIndex,
              ...inner,
            }),
          );
        }
        const outer = afterParent(editor, list);
        if (outer) {
          option("Outdent", true, () =>
            edit(EditCommand.MoveListItem, selection(), undefined, undefined, {
              item: itemIndex,
              ...outer,
            }),
          );
        }
        option("Select list", list.parentElement === editor, () =>
          edit(EditCommand.SetSelection, [
            listIndex,
            0,
            listIndex,
            0,
            blockSelectionTag,
          ]),
        );
        if (!panel.childElementCount) {
          edit(EditCommand.ToggleBlock, selection());
          return;
        }
        item.setAttribute("data-item-active", "");
        showMenu(grip, panel);
      },
    );
  };
  const tableTools = (cell: HTMLTableCellElement, table: HTMLTableElement) => {
    const row = cell.parentElement;
    if (!(row instanceof HTMLTableRowElement)) {
      return;
    }
    const box = table.getBoundingClientRect();
    const slot = cell.getBoundingClientRect();
    const source = () => at(cell.firstElementChild ?? cell);
    const restoreTable = (index: number, command: EditCommand, scroll: number) => {
      const updated = renderedBlock(editor, index);
      if (!(updated instanceof HTMLTableElement)) {
        return;
      }
      let next;
      if (command === EditCommand.AppendRow) {
        updated.scrollLeft = scroll;
        next = updated.rows[updated.rows.length - 1]?.cells[cell.cellIndex];
      } else {
        updated.scrollLeft = updated.scrollWidth;
        const cells = updated.rows[row.rowIndex]?.cells;
        next = cells?.[cells.length - 1];
      }
      if (next) {
        const rect = next.getBoundingClientRect();
        showAt(next, rect.top + rect.height / 2);
      }
    };
    const action = (control: HTMLButtonElement, command: EditCommand, gap = 0) => {
      control.addEventListener("click", () => {
        const selection = source();
        if (selection) {
          const append =
            command === EditCommand.AppendRow || command === EditCommand.AppendColumn;
          const index = append && renderedIndex(editor, table);
          const scroll = table.scrollLeft;
          editor.focus({ preventScroll: true });
          if (
            edit(command, selection, undefined, undefined, { gap }) &&
            typeof index === "number"
          ) {
            restoreTable(index, command, scroll);
          }
        }
      });
    };
    const menu = (anchor: HTMLElement, axis: "row" | "column") => {
      const panel = document.createElement("div");
      const option = (title: string, command: EditCommand, gap?: number) => {
        const item = button(title, title, controlLabel);
        panel.append(item);
        action(item, command, gap);
        return item;
      };
      if (axis === "row") {
        option("Insert row above", EditCommand.InsertRow, row.rowIndex);
        option("Insert row below", EditCommand.InsertRow, row.rowIndex + 1);
        option("Delete row", EditCommand.DeleteRow).disabled = table.rows.length === 1;
      } else {
        option("Insert column left", EditCommand.InsertColumn, cell.cellIndex);
        option("Insert column right", EditCommand.InsertColumn, cell.cellIndex + 1);
        option("Delete column", EditCommand.DeleteColumn).disabled =
          row.cells.length === 1;
      }
      showMenu(anchor, panel);
    };
    const rows = button("⠿", "Row options or drag to move", controlLabel);
    const columns = button("⠿", "Column options or drag to move", controlLabel);
    rows.classList.add("table-edge", "row-handle");
    columns.classList.add("table-edge", "column-handle");
    const addRow = button("+", "Append row", controlLabel);
    const addColumn = button("+", "Append column", controlLabel);
    addRow.className = "table-add";
    addColumn.className = "table-add";
    // Center the plus on the visible span, keeping the bar outside the cells.
    const start = Math.max(0, box.left);
    const upper = Math.max(0, box.top);
    addRow.style.width = Math.min(innerWidth, box.right) - start + "px";
    addColumn.style.height = Math.min(innerHeight, box.bottom) - upper + "px";
    tools.replaceChildren(rows, columns, addRow, addColumn);
    const leftEdge = box.left - 12;
    const topEdge = box.top - 12;
    position(rows, leftEdge, slot.top + (slot.height - rows.offsetHeight) / 2);
    const alignColumn = () => {
      const bounds = cell.getBoundingClientRect();
      const left = Math.max(bounds.left, box.left);
      const right = Math.min(bounds.right, box.right);
      columns.hidden = right - left < 20;
      position(columns, (left + right - columns.offsetWidth) / 2, topEdge);
    };
    alignColumn();
    position(addRow, start, box.bottom + 3);
    position(addColumn, box.right + 3, upper);

    // Keep the entire path from the cells to the block grip and add buttons active.
    const left = holder.firstElementChild?.getBoundingClientRect().left ?? leftEdge;
    const area = new DOMRect(
      left,
      topEdge,
      addColumn.getBoundingClientRect().right - left,
      addRow.getBoundingClientRect().bottom - topEdge,
    );
    tableHover = { area, table, alignColumn };
    handle(
      rows,
      {
        axis: "row",
        container: table,
        items: Array.from(table.rows),
        selection: source,
        command: EditCommand.MoveRow,
      },
      () => menu(rows, "row"),
    );
    handle(
      columns,
      {
        axis: "column",
        container: table,
        items: Array.from(row.cells),
        selection: source,
        command: EditCommand.MoveColumn,
      },
      () => menu(columns, "column"),
    );
    action(addRow, EditCommand.AppendRow);
    action(addColumn, EditCommand.AppendColumn);
  };
  const language = (pre: HTMLElement) => {
    const field = document.createElement("input");
    field.placeholder = controlLabel("Plain text");
    field.setAttribute("aria-label", controlLabel("Code language"));
    field.value = pre.dataset.language ?? "";
    const list = document.createElement("datalist");
    list.id =
      "code-languages-" +
      String(document.querySelectorAll(".editor-controls datalist").length);
    field.setAttribute("list", list.id);
    for (const name of [
      "bash",
      "c",
      "cpp",
      "css",
      "go",
      "html",
      "java",
      "javascript",
      "json",
      "markdown",
      "python",
      "ruby",
      "rust",
      "sql",
      "typescript",
      "yaml",
    ]) {
      const option = document.createElement("option");
      option.value = name;
      list.append(option);
    }
    tools.append(field, list);
    const rect = pre.getBoundingClientRect();
    place(field, rect.right - field.offsetWidth, rect.top - field.offsetHeight);
    field.addEventListener("focus", () => {
      pinned = true;
      field.select();
    });
    field.addEventListener("change", () => {
      if (!field.isConnected) {
        return;
      }
      const selection = at(pre);
      if (selection) {
        edit(EditCommand.SetCodeLanguage, selection, field.value);
      }
      hide();
      editor.focus({ preventScroll: true });
    });
    field.addEventListener("blur", () => {
      if (field.isConnected) {
        hide();
      }
    });
    field.addEventListener("keydown", (event) => {
      if (event.key === "Enter" && !event.isComposing) {
        field.blur();
        editor.focus({ preventScroll: true });
      }
    });
  };
  const blockHandle = (element: HTMLElement, index: number) => {
    const box = element.getBoundingClientRect();
    const source = (): DocumentSelection => {
      if (element.hasAttribute("data-block-selected")) {
        return current();
      }
      return [index, 0, index, 0, blockSelectionTag];
    };
    let label = "Move block";
    let height = parseFloat(getComputedStyle(element).lineHeight) || box.height;
    if (element instanceof HTMLTableElement) {
      label = "Move table";
      height = element.rows[0]?.getBoundingClientRect().height ?? height;
    }
    const grip = button("⠿", label, controlLabel);
    holder.replaceChildren(grip);
    place(grip, box.left - 46, box.top + (Math.min(height, box.height) - 20) / 2);
    handle(
      grip,
      {
        axis: "block",
        container: editor,
        items: documentBlocks(editor),
        selection: source,
        command: EditCommand.MoveBlocksTo,
      },
      () => {
        edit(EditCommand.SetSelection, source());
      },
    );
  };
  const show = (event: PointerEvent) => {
    if (dragging || pinned || event.buttons || !(event.target instanceof Element)) {
      return;
    }
    if (overTable(event) && !event.target.closest("td,th")) {
      return;
    }
    showAt(event.target, event.clientY);
  };
  const showAt = (element: Element, clientY: number) => {
    const root = rootAtHeight(editor, clientY);
    if (!root || !(root.element instanceof HTMLElement)) {
      return;
    }
    const target = hoverTarget(root.element, element, clientY);
    if (active === target && aligned(shownAt)) {
      return;
    }
    if (!target || (editor.hasAttribute("data-page") && root.firstIndex === 0)) {
      hide();
      return;
    }
    if (tableHover) {
      tableHover = undefined;
      tools.replaceChildren();
    }
    active = target;
    shownAt = { left: window.scrollX, top: window.scrollY };
    layer.hidden = false;
    if (target instanceof HTMLLIElement) {
      listHandle(target);
      return;
    }
    blockHandle(root.element, root.firstIndex);
    showTools(target, root.element);
  };
  const showTools = (target: Element, element: Element) => {
    const cell = target.closest("td,th");
    const table = cell?.closest("table");
    const pre = target.closest("pre[data-code-block]");
    if (cell instanceof HTMLTableCellElement && table) {
      tableTools(cell, table);
    } else if (pre instanceof HTMLElement) {
      tools.replaceChildren();
      language(pre);
    } else if (
      !element.matches("table, pre[data-code-block]") &&
      !element.querySelector("table,pre[data-code-block]")
    ) {
      tools.replaceChildren();
    }
  };
  editor.addEventListener("pointermove", show, { signal });
  editor.addEventListener("pointerup", show, { signal });
  const leave = (event: PointerEvent) => {
    const next = event.relatedTarget;
    if (
      dragging ||
      pinned ||
      event.pointerType === "touch" ||
      (next && overTable(event)) ||
      (next instanceof Node && (editor.contains(next) || layer.contains(next)))
    ) {
      return;
    }
    hide();
  };
  editor.addEventListener("pointerleave", leave, { signal });
  layer.addEventListener("pointerleave", leave, { signal });
  document.addEventListener(
    "pointermove",
    (event) => {
      if (
        tableHover &&
        !dragging &&
        !pinned &&
        !overTable(event) &&
        event.target instanceof Node &&
        !layer.contains(event.target) &&
        !editor.contains(event.target)
      ) {
        hide();
      }
    },
    { signal },
  );
  return hide;
}
