import { bindBlockDrag } from "./block-drag.js";
import type { ReadSelection } from "./rich-text.js";
import {
  type DocumentSelection,
  EditCommand,
  type InputEdit,
  type Markdown,
  blockSelectionTag,
} from "./wasm.js";

function sameEndpoint(
  block: number,
  offset: number,
  otherBlock: number,
  otherOffset: number,
) {
  return block === otherBlock && offset === otherOffset;
}

export function targetRange(
  range: StaticRange | undefined,
  before: DocumentSelection,
  read: ReadSelection,
) {
  const target = range && read(range);
  if (!target) {
    return null;
  }
  // getTargetRanges orders the endpoints and cannot encode affinity.
  const [anchor, start, focus, end] = target;
  if (
    (sameEndpoint(anchor, start, before[0], before[1]) &&
      sameEndpoint(focus, end, before[2], before[3])) ||
    (sameEndpoint(anchor, start, before[2], before[3]) &&
      sameEndpoint(focus, end, before[0], before[1]))
  ) {
    return before;
  }
  return target;
}

export function selectsWholeDocument(editor: HTMLElement) {
  const selection = document.getSelection();
  if (!selection || selection.isCollapsed || !selection.rangeCount) {
    return false;
  }
  const range = selection.getRangeAt(0);
  return (
    range.startContainer === editor &&
    range.startOffset === 0 &&
    range.endContainer === editor &&
    range.endOffset === editor.childNodes.length
  );
}

export function clearBlockHighlight(editor: HTMLElement) {
  for (const root of editor.querySelectorAll("[data-block-selected]")) {
    root.removeAttribute("data-block-selected");
  }
}

export function bindSelectionEvents(
  editor: HTMLElement,
  signal: AbortSignal,
  {
    markdown,
    read,
    selectionNow,
    edit,
    showError,
  }: {
    markdown: Markdown;
    read: ReadSelection;
    selectionNow: () => DocumentSelection;
    edit: (...args: InputEdit) => boolean;
    showError: (error: unknown) => void;
  },
) {
  bindBlockDrag(editor, signal, (anchor, focus) => {
    edit(EditCommand.SetSelection, [anchor, 0, focus, 0, blockSelectionTag]);
  });
  editor.addEventListener(
    "pointerdown",
    (event) => {
      if (!event.defaultPrevented) {
        clearBlockHighlight(editor);
      }
    },
    { signal },
  );
  editor.addEventListener("drop", (event) => event.preventDefault(), { signal });
  const writeSelection = (event: ClipboardEvent) => {
    const native = document.getSelection();
    if (!event.clipboardData || !native || native.isCollapsed) {
      return;
    }
    const range = read(native, true);
    if (!range) {
      return;
    }
    try {
      const text = markdown.selected(range, { clipboard: true });
      event.clipboardData.setData("text/plain", text);
      event.preventDefault();
      if (event.type === "cut") {
        if (range[4] === blockSelectionTag) {
          edit(EditCommand.Delete, range);
          return;
        }
        if (selectsWholeDocument(editor)) {
          edit(EditCommand.ClearDocument, selectionNow());
          return;
        }
        const selection = read(native);
        if (selection) {
          edit(EditCommand.ReplaceRange, selection, "");
        }
      }
    } catch (error) {
      showError(error);
    }
  };
  editor.addEventListener("copy", writeSelection, { signal });
  editor.addEventListener("cut", writeSelection, { signal });
}
