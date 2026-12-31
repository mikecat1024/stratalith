import type { ReadSelection } from "./rich-text.js";
import {
  type DocumentSelection,
  EditCommand,
  type InputEdit,
  blockSelectionTag,
} from "./wasm.js";
import { selectsWholeDocument, targetRange } from "./selection.js";

// The browser resolves word boundaries and visual lines using the current layout.
function deletionTarget(type: string, before: DocumentSelection, read: ReadSelection) {
  const native = document.getSelection();
  if (!native?.isCollapsed || !native.focusNode) {
    return before;
  }
  const node = native.focusNode;
  const offset = native.focusOffset;
  let direction = "forward";
  if (type.endsWith("Backward")) {
    direction = "backward";
  }
  let granularity = "lineboundary";
  if (type.startsWith("deleteContent")) {
    granularity = "character";
  } else if (type.includes("Word")) {
    granularity = "word";
  } else if (type.includes("Hard")) {
    granularity = "paragraphboundary";
  }
  try {
    if (type === "deleteEntireSoftLine") {
      native.modify("move", "backward", "lineboundary");
    }
    native.modify("extend", direction, granularity);
    return read(native);
  } finally {
    native.collapse(node, offset);
  }
}

export function pasteText(transfer: DataTransfer | null) {
  for (const type of ["text/markdown", "text/plain"]) {
    const text = transfer?.getData(type);
    if (text) {
      return text;
    }
  }
  return undefined;
}

// oxlint-disable-next-line complexity -- Dispatch by Input Events inputType.
export function inputEdit(
  event: InputEvent,
  before: DocumentSelection,
  read: ReadSelection,
): InputEdit | null {
  const [range] = event.getTargetRanges();
  const target = targetRange(range, before, read);
  const text = event.dataTransfer?.getData("text/plain") ?? event.data;
  switch (event.inputType) {
    case "insertFromPaste":
    case "insertFromPasteAsQuotation":
      return [
        EditCommand.Paste,
        before,
        pasteText(event.dataTransfer) ?? event.data ?? undefined,
        undefined,
        target ?? before,
      ];
    case "insertText":
    case "insertReplacementText":
    case "insertLink":
    case "insertFromYank":
    case "insertTranspose": {
      let typingAt;
      if (event.inputType === "insertText") {
        typingAt = Math.floor(performance.now());
      }
      return [
        EditCommand.ReplaceRange,
        before,
        text ?? undefined,
        typingAt,
        target ?? before,
      ];
    }
    case "deleteWordBackward":
    case "deleteWordForward":
    case "deleteSoftLineBackward":
    case "deleteSoftLineForward":
    case "deleteHardLineBackward":
    case "deleteHardLineForward":
    case "deleteEntireSoftLine": {
      const deletion = target ?? deletionTarget(event.inputType, before, read);
      return deletion && [EditCommand.ReplaceRange, before, "", undefined, deletion];
    }
    case "deleteByCut":
    case "deleteContent":
      return [EditCommand.ReplaceRange, before, "", undefined, target ?? before];
    case "deleteContentBackward":
    case "deleteContentForward": {
      const deletion = target ?? deletionTarget(event.inputType, before, read);
      if (
        before[0] === before[2] &&
        before[1] === before[3] &&
        deletion &&
        deletion[0] === deletion[2] &&
        deletion[0] === before[0] &&
        Math.abs(deletion[1] - deletion[3]) > 1
      ) {
        return [EditCommand.ReplaceRange, before, "", undefined, deletion];
      }
      if (event.inputType === "deleteContentBackward") {
        return [EditCommand.Backspace, before];
      }
      return [EditCommand.Delete, before];
    }
    case "insertParagraph":
      return [EditCommand.Enter, before];
    case "insertLineBreak":
      return [EditCommand.HardBreak, before];
    case "formatIndent":
      return [EditCommand.Indent, before];
    case "formatOutdent":
      return [EditCommand.Outdent, before];
    case "formatBold":
      return [EditCommand.ToggleBold, before];
    case "formatItalic":
      return [EditCommand.ToggleItalic, before];
    case "historyUndo":
      return [EditCommand.Undo, before];
    case "historyRedo":
      return [EditCommand.Redo, before];
    default:
      return null;
  }
}

function selectAllShortcut(event: KeyboardEvent) {
  return (
    (event.metaKey || event.ctrlKey) &&
    !event.shiftKey &&
    event.key.toLowerCase() === "a"
  );
}

function deleteAllShortcut(event: KeyboardEvent, editor: HTMLElement) {
  return (
    (event.key === "Backspace" || event.key === "Delete") &&
    selectsWholeDocument(editor)
  );
}

function isHistoryCommand(command: EditCommand) {
  return command === EditCommand.Undo || command === EditCommand.Redo;
}

function wordAction(event: KeyboardEvent) {
  if (event.metaKey || event.altKey === event.ctrlKey) {
    return null;
  }
  const apple = /Mac|iPhone|iPad/.test(navigator.platform);
  if (event.altKey !== apple) {
    return null;
  }
  if (event.key === "ArrowLeft") {
    if (event.shiftKey) {
      return EditCommand.ExtendWordLeft;
    }
    return EditCommand.WordLeft;
  }
  if (event.key === "ArrowRight") {
    if (event.shiftKey) {
      return EditCommand.ExtendWordRight;
    }
    return EditCommand.WordRight;
  }
  return null;
}

// Leave visual text movement to the browser unless an extension handles it.
function horizontalAction(event: KeyboardEvent) {
  if (event.metaKey || event.ctrlKey || event.shiftKey) {
    return null;
  }
  if (event.key === "ArrowLeft") {
    return EditCommand.TryExtensionLeft;
  }
  if (event.key === "ArrowRight") {
    return EditCommand.TryExtensionRight;
  }
  return null;
}

function blockShortcut(event: KeyboardEvent, selected: boolean) {
  if (event.metaKey || event.ctrlKey) {
    return null;
  }
  if (event.key === "Escape") {
    return EditCommand.ToggleBlock;
  }
  if (!selected) {
    return null;
  }
  return selectedBlockShortcut(event);
}

function selectedBlockShortcut(event: KeyboardEvent) {
  const arrow = (move: EditCommand, extend: EditCommand) => {
    if (event.shiftKey) {
      return extend;
    }
    return move;
  };
  switch (event.key) {
    case "ArrowLeft":
      return arrow(EditCommand.Left, EditCommand.ExtendLeft);
    case "ArrowRight":
      return arrow(EditCommand.Right, EditCommand.ExtendRight);
    case "ArrowUp":
      return arrow(EditCommand.PreviousBlock, EditCommand.ExtendBlockUp);
    case "ArrowDown":
      return arrow(EditCommand.NextBlock, EditCommand.ExtendBlockDown);
    case "Backspace":
      return EditCommand.Backspace;
    case "Delete":
      return EditCommand.Delete;
    case "Enter":
      return EditCommand.ToggleBlock;
    default:
      return null;
  }
}

function shortcut(event: KeyboardEvent) {
  if (event.ctrlKey || event.metaKey) {
    const key = event.key.toLowerCase();
    if (key === "z" && !event.shiftKey) {
      return EditCommand.Undo;
    }
    if (key === "z" || (key === "y" && !event.metaKey)) {
      return EditCommand.Redo;
    }
    return formatShortcut(key, event.shiftKey);
  } else if (event.key === "Tab") {
    if (event.shiftKey) {
      return EditCommand.BackTab;
    }
    return EditCommand.Tab;
  }
  return horizontalAction(event);
}

function formatShortcut(key: string, shift: boolean) {
  if (shift) {
    return null;
  }
  switch (key) {
    case "b":
      return EditCommand.ToggleBold;
    case "i":
      return EditCommand.ToggleItalic;
    case "e":
      return EditCommand.ToggleCode;
    default:
      return null;
  }
}

const blockMoveDirections = { ArrowUp: "up", ArrowDown: "down" } as const;

function moveShortcut(event: KeyboardEvent) {
  return event.altKey && event.shiftKey && !event.metaKey && !event.ctrlKey;
}

export function handleKeyboardInput(
  event: KeyboardEvent,
  editor: HTMLElement,
  selectionNow: () => DocumentSelection,
  edit: (...args: InputEdit) => boolean,
) {
  const word = wordAction(event);
  if (word !== null) {
    const selection = selectionNow();
    if (selection[4] === blockSelectionTag && edit(word, selection)) {
      event.preventDefault();
    }
    return;
  }
  if (moveShortcut(event)) {
    if (event.key === "ArrowUp" || event.key === "ArrowDown") {
      event.preventDefault();
      edit(EditCommand.MoveBlocksTo, selectionNow(), undefined, undefined, {
        direction: blockMoveDirections[event.key],
      });
    }
  }
  if (!event.altKey) {
    handleKey(event, editor, selectionNow, edit);
  }
}

function handleKey(
  event: KeyboardEvent,
  editor: HTMLElement,
  selectionNow: () => DocumentSelection,
  edit: (...args: InputEdit) => boolean,
) {
  if (selectAllShortcut(event)) {
    event.preventDefault();
    edit(EditCommand.SelectAll, selectionNow());
    return;
  }
  const current = selectionNow();
  const blockCommand = blockShortcut(event, current[4] === blockSelectionTag);
  if (blockCommand !== null) {
    event.preventDefault();
    edit(blockCommand, current);
    return;
  }
  if (deleteAllShortcut(event, editor)) {
    event.preventDefault();
    edit(EditCommand.ClearDocument, current);
    return;
  }
  const command = shortcut(event);
  if (command !== null) {
    const applied = edit(command, current);
    if (applied || isHistoryCommand(command)) {
      event.preventDefault();
    }
  }
}
