import { lastEditableLine, renderedBlock } from "./rich-text.js";
import {
  type DocumentSelection,
  EditCommand,
  type InputEdit,
  type Markdown,
  blockSelectionTag,
} from "./wasm.js";

function collapsed(source: DocumentSelection) {
  return (
    source[4] !== blockSelectionTag &&
    source[0] === source[2] &&
    source[1] === source[3]
  );
}

function lastLine(editor: HTMLElement, block: number) {
  const native = document.getSelection();
  const leaf = renderedBlock(editor, block);
  if (!native?.isCollapsed || !native.rangeCount || !leaf?.contains(native.focusNode)) {
    return false;
  }
  if (!lastEditableLine(editor, leaf)) {
    return false;
  }
  const range = native.getRangeAt(0);
  const caret = range.getBoundingClientRect();
  const tail = range.cloneRange();
  tail.setEnd(leaf, leaf.childNodes.length);
  const rects = Array.from(tail.getClientRects());
  const first = rects.at(0);
  const last = rects.at(-1);
  if (!last || !first) {
    return true;
  }
  let bottom = first.bottom;
  if (caret.height) {
    bottom = caret.bottom;
  }
  return last.top < bottom;
}

export function paragraphExit(
  editor: HTMLElement,
  markdown: Markdown,
  signal: AbortSignal,
) {
  const preview = document.createElement("p");
  preview.dataset.paragraphExit = "";
  let active: { source: DocumentSelection; range: Range; level: number } | undefined;

  const clear = () => {
    active = undefined;
    preview.remove();
  };
  const cancel = () => {
    const range = active?.range;
    clear();
    if (range?.startContainer.isConnected) {
      const selection = document.getSelection();
      selection?.removeAllRanges();
      selection?.addRange(range);
    }
  };
  signal.addEventListener("abort", clear);
  editor.addEventListener(
    "pointerdown",
    (event) => {
      if (active && event.target instanceof Node && !preview.contains(event.target)) {
        clear();
      }
    },
    { signal },
  );

  const show = (source: DocumentSelection, level: number) => {
    const after = markdown.paragraphExit(source[2], level);
    const element = renderedBlock(editor, after);
    const selection = document.getSelection();
    if (!element || !selection?.rangeCount) {
      return false;
    }
    const range = active?.range ?? selection.getRangeAt(0).cloneRange();
    active = { source, range, level };
    preview.replaceChildren(document.createElement("br"));
    element.after(preview);
    selection.collapse(preview, 0);
    preview.scrollIntoView({ block: "nearest" });
    return true;
  };

  const navigate = (
    event: KeyboardEvent,
    source: DocumentSelection,
    edit: (...args: InputEdit) => boolean,
  ) => {
    if (event.shiftKey || event.altKey || !collapsed(source)) {
      return false;
    }
    if (event.metaKey || event.ctrlKey) {
      return (
        event.key === "Enter" &&
        (edit(EditCommand.ActivateLeadingInline, source) ||
          edit(EditCommand.InsertParagraphAfter, source))
      );
    }
    return event.key === "ArrowDown" && lastLine(editor, source[2]) && show(source, 0);
  };
  const key = (
    event: KeyboardEvent,
    source: DocumentSelection,
    edit: (...args: InputEdit) => boolean,
  ) => {
    if (!active) {
      return navigate(event, source, edit);
    }
    if (event.shiftKey && event.key.startsWith("Arrow")) {
      // Restore the real caret before native selection extension.
      cancel();
      return false;
    }
    const { level } = active;
    switch (event.key) {
      case "ArrowDown":
        show(source, level + 1);
        break;
      case "ArrowUp":
        if (level === 0 || !show(source, level - 1)) {
          cancel();
        }
        break;

      case "Enter":
        edit(EditCommand.Enter, source);
        break;
      default:
        if (["Escape", "ArrowLeft", "Backspace", "Delete"].includes(event.key)) {
          cancel();
          return true;
        }
        return ["ArrowRight", "Tab"].includes(event.key);
    }
    return true;
  };
  const dismissDeletion = (event: InputEvent) => {
    if (!active || !event.inputType.startsWith("delete")) {
      return false;
    }
    cancel();
    return true;
  };
  const redirect = (args: InputEdit): InputEdit => {
    if (!active) {
      return args;
    }
    const { source, level } = active;
    switch (args[0]) {
      case EditCommand.Enter:
      case EditCommand.Paste:
      case EditCommand.ReplaceRange:
      case EditCommand.HardBreak:
        return [
          EditCommand.CommitParagraph,
          source,
          args[2],
          undefined,
          { gap: level },
        ];
      default:
        cancel();
        return args;
    }
  };
  return { clear, key, redirect, dismissDeletion, source: () => active?.source };
}
