import {
  type DocumentSelection,
  EditCommand,
  blockSelectionTag,
  type loadMarkdown,
} from "./markdown.js";
import { rootAtHeight } from "./rich-text.js";

type Edit = Awaited<ReturnType<typeof loadMarkdown>>["edit"];
type Axis = "row" | "column" | "block";

function place(element: HTMLElement, left: number, top: number) {
  Object.assign(element.style, {
    position: "fixed",
    zIndex: "10",
    left: Math.max(0, Math.min(innerWidth - element.offsetWidth, left)) + "px",
    top: Math.max(0, Math.min(innerHeight - element.offsetHeight, top)) + "px",
  });
}

function button(label: string, title: string) {
  const control = document.createElement("button");
  control.type = "button";
  control.textContent = label;
  control.title = title;
  control.setAttribute("aria-label", title);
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
  let gap = boxes.findIndex((box) => {
    if (vertical) {
      return event.clientX < box.left + box.width / 2;
    }
    return event.clientY < box.top + box.height / 2;
  });
  if (gap < 0) {
    gap = boxes.length;
  }
  const last = boxes[boxes.length - 1];
  if (vertical) {
    Object.assign(line.style, { width: "2px", height: bounds.height + "px" });
    place(line, boxes[gap]?.left ?? last.right, bounds.top);
  } else {
    Object.assign(line.style, { width: bounds.width + "px", height: "2px" });
    place(line, bounds.left, boxes[gap]?.top ?? last.bottom);
  }
  return gap;
}

export function bindControls(
  editor: HTMLElement,
  signal: AbortSignal,
  current: () => DocumentSelection,
  at: (element: Element) => DocumentSelection | null,
  edit: (...args: Parameters<Edit>) => boolean,
) {
  const layer = document.createElement("div");
  layer.style.position = "fixed";
  layer.className = "editor-controls";
  const line = document.createElement("div");
  Object.assign(line.style, { background: "Highlight", pointerEvents: "none" });
  const holder = document.createElement("div");
  const tools = document.createElement("div");
  layer.append(holder, tools);
  document.body.append(layer);
  let dragging = false;
  let pinned = false;
  let active: Element | undefined;
  const hide = () => {
    dragging = false;
    pinned = false;
    active = undefined;
    layer.hidden = true;
    holder.replaceChildren();
    tools.replaceChildren();
    line.remove();
  };
  hide();
  signal.addEventListener("abort", () => layer.remove(), { once: true });
  window.addEventListener("scroll", hide, { signal, capture: true });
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

  const handle = (
    control: HTMLButtonElement,
    {
      axis,
      container,
      items,
      selection,
      command,
    }: {
      axis: Axis;
      container: Element;
      items: Element[];
      selection: () => DocumentSelection | null;
      command: EditCommand;
    },
    click: () => void,
  ) => {
    control.classList.add("drag-handle");
    Object.assign(control.style, { touchAction: "none" });
    control.addEventListener("pointerdown", (start) => {
      const gesture = new AbortController();
      if (start.button !== 0 || !start.isPrimary) {
        return;
      }
      start.preventDefault();
      const source = selection();
      if (!source) {
        return;
      }
      dragging = true;
      control.setPointerCapture(start.pointerId);
      let gap: number | undefined;
      control.addEventListener(
        "pointermove",
        (event) => {
          if (!dragging || event.pointerId !== start.pointerId) {
            return;
          }
          if (
            gap === undefined &&
            Math.hypot(event.clientX - start.clientX, event.clientY - start.clientY) < 4
          ) {
            return;
          }
          layer.append(line);
          gap = insertion(items, axis, event, line, container.getBoundingClientRect());
        },
        { signal: gesture.signal },
      );
      control.addEventListener(
        "lostpointercapture",
        () => {
          gesture.abort();
          if (dragging) {
            hide();
          }
        },
        { signal: gesture.signal },
      );
      control.addEventListener(
        "pointerup",
        (event) => {
          if (!dragging || event.pointerId !== start.pointerId) {
            return;
          }
          dragging = false;
          if (gap === undefined) {
            click();
            return;
          }
          hide();
          editor.focus({ preventScroll: true });
          edit(command, source, undefined, undefined, { gap });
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
  const tableTools = (cell: HTMLTableCellElement, table: HTMLTableElement) => {
    const row = cell.parentElement;
    if (!(row instanceof HTMLTableRowElement)) {
      return;
    }
    const box = table.getBoundingClientRect();
    const slot = cell.getBoundingClientRect();
    const source = () => at(cell.firstElementChild ?? cell);
    const action = (control: HTMLButtonElement, command: EditCommand, gap = 0) => {
      control.addEventListener("click", () => {
        const selection = source();
        if (selection) {
          editor.focus({ preventScroll: true });
          edit(command, selection, undefined, undefined, { gap });
        }
      });
    };
    const menu = (anchor: HTMLElement, axis: Axis) => {
      pinned = true;
      const panel = document.createElement("div");
      panel.className = "table-menu";
      const option = (title: string, command: EditCommand, gap?: number) => {
        const item = button(title, title);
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
      const rect = anchor.getBoundingClientRect();
      tools.replaceChildren(panel);
      place(panel, rect.left, rect.bottom);
      panel.querySelector("button")?.focus();
    };
    const rows = button("⠿", "Row options or drag to move");
    const columns = button("⠿", "Column options or drag to move");
    const addRow = button("+", "Append row");
    const addColumn = button("+", "Append column");
    tools.replaceChildren(rows, columns, addRow, addColumn);
    place(rows, box.left - 22, slot.top + (slot.height - 20) / 2);
    place(columns, slot.left + (slot.width - 20) / 2, box.top - 20);
    place(addRow, box.left + (box.width - 20) / 2, box.bottom);
    place(addColumn, box.right, box.top + (box.height - 20) / 2);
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
    action(addRow, EditCommand.InsertRow, table.rows.length);
    action(addColumn, EditCommand.InsertColumn, row.cells.length);
  };
  const language = (pre: HTMLElement) => {
    const field = document.createElement("input");
    field.placeholder = "Plain text";
    field.setAttribute("aria-label", "Code language");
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
  const show = (event: PointerEvent) => {
    if (dragging || pinned || event.buttons || !(event.target instanceof Element)) {
      return;
    }
    const root = rootAtHeight(editor, event.clientY);
    if (!root || !(root.element instanceof HTMLElement)) {
      return;
    }
    const element = root.element;
    const target = event.target.closest("td, th, pre[data-code-block]") ?? element;
    if (active === target) {
      return;
    }
    active = target;
    const box = element.getBoundingClientRect();
    const index = root.firstIndex;
    const source = (): DocumentSelection => {
      if (element.hasAttribute("data-block-selected")) {
        return current();
      }
      return [index, 0, index, 0, blockSelectionTag];
    };
    layer.hidden = false;
    const grip = button("⠿", "Move block");
    holder.replaceChildren(grip);
    place(grip, box.left - 46, box.top);
    handle(
      grip,
      {
        axis: "block",
        container: editor,
        items: Array.from(editor.children),
        selection: source,
        command: EditCommand.MoveBlocksTo,
      },
      () => {
        edit(EditCommand.SetSelection, source());
      },
    );
    showTools(target, element);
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
  return hide;
}
