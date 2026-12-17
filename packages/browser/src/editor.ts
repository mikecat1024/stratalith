import { bindControls } from "./controls.js";
import { bindBlockDrag } from "./block-drag.js";
import {
  type RenderExtensionBlock,
  type RenderExtensionInline,
  renderEditableDocument,
} from "./rich-text.js";
import {
  type DocumentSelection,
  EditCommand,
  blockSelectionTag,
  type loadMarkdown,
} from "./markdown.js";

type Markdown = Awaited<ReturnType<typeof loadMarkdown>>;
type ReadSelection = ReturnType<typeof renderEditableDocument>;
type InputEdit = Parameters<Markdown["edit"]>;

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

function pasteText(transfer: DataTransfer | null) {
  for (const type of ["text/markdown", "text/plain"]) {
    const text = transfer?.getData(type);
    if (text) {
      return text;
    }
  }
  return undefined;
}

function sameEndpoint(
  block: number,
  offset: number,
  otherBlock: number,
  otherOffset: number,
) {
  return block === otherBlock && offset === otherOffset;
}

function targetRange(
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

function selectsWholeDocument(editor: HTMLElement) {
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

// oxlint-disable-next-line complexity -- Dispatch by Input Events inputType.
function inputEdit(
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

function clearBlockHighlight(editor: HTMLElement) {
  for (const root of editor.querySelectorAll("[data-block-selected]")) {
    root.removeAttribute("data-block-selected");
  }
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
  } else if (event.key === "Tab") {
    if (event.shiftKey) {
      return EditCommand.BackTab;
    }
    return EditCommand.Tab;
  }
  return horizontalAction(event);
}

const blockMoveDirections = { ArrowUp: "up", ArrowDown: "down" } as const;

function moveShortcut(event: KeyboardEvent) {
  return event.altKey && event.shiftKey && !event.metaKey && !event.ctrlKey;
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

function bindSelectionEvents(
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

let nextThemeId = 0;

function applyTheme(
  editor: HTMLElement,
  css: string | false | undefined,
  signal: AbortSignal,
) {
  if (!css) {
    return;
  }
  const name = `stratalith-theme-${++nextThemeId}`;
  const style = document.createElement("style");
  let selector = `.${name}`;
  if (editor.id) {
    selector = `#${CSS.escape(editor.id)}${selector}`;
  }
  style.textContent = `${selector} { ${css} }`;
  document.head.append(style);
  editor.classList.add(name);
  signal.addEventListener("abort", () => {
    style.remove();
    editor.classList.remove(name);
  });
}

export interface Presentation {
  renderExtension?: RenderExtensionBlock;
  renderInline?: RenderExtensionInline;
  /** Use false for plain rendering, or supply trusted nested CSS rules. */
  theme?: string | false;
}

export function attachEditor(
  editor: HTMLElement,
  markdown: Markdown,
  showError: (error: unknown) => void,
  { renderExtension, renderInline, theme = markdown.theme }: Presentation = {},
) {
  type State = ReturnType<Markdown["current"]>;
  let read: ReadSelection;
  let renderedSelection: DocumentSelection;
  let pending: { edit: InputEdit | null; before: DocumentSelection } | undefined;
  let composition:
    | { before: DocumentSelection; target?: DocumentSelection }
    | undefined;

  const restore = ({ nodes, selection }: State, reuse = false) => {
    hideControls();
    renderedSelection = selection;
    read = renderEditableDocument(editor, nodes, selection, reuse, {
      renderExtension,
      renderInline,
    });
  };
  const selectionNow = () => read(document.getSelection()) ?? renderedSelection;
  const readInput = (
    event: InputEvent,
    before: DocumentSelection,
  ): InputEdit | null => {
    if (before[4] === blockSelectionTag) {
      const operation = inputEdit(event, before, read);
      if (operation) {
        operation[4] = before;
      }
      return operation;
    }
    if (
      (event.inputType === "deleteContentBackward" ||
        event.inputType === "deleteContentForward" ||
        event.inputType === "deleteContent") &&
      selectsWholeDocument(editor)
    ) {
      return [EditCommand.ClearDocument, before];
    }
    return inputEdit(event, before, read);
  };
  const restoreAt = (selection: DocumentSelection) =>
    restore({ ...markdown.current(), selection });
  const listeners = new AbortController();
  const listen = <EventName extends keyof HTMLElementEventMap>(
    type: EventName,
    listener: (event: HTMLElementEventMap[EventName]) => void,
  ) => editor.addEventListener(type, listener, { signal: listeners.signal });
  const previousEditable = editor.getAttribute("contenteditable");
  let publish: ((operations: readonly Uint8Array[]) => void) | undefined;
  const commit = (reuse: boolean, args: InputEdit) => {
    let result;
    try {
      result = markdown.edit(...args);
      if (!result) {
        return false;
      }
      restore(result, reuse);
    } catch (error) {
      showError(error);
      return false;
    }
    try {
      if (publish && result.operations) {
        publish(result.operations());
      }
    } catch (error) {
      showError(error);
    }
    return true;
  };

  const edit = (...args: InputEdit) => commit(true, args);

  const hideControls = bindControls(
    editor,
    listeners.signal,
    selectionNow,
    (element) =>
      read(
        new StaticRange({
          startContainer: element,
          startOffset: 0,
          endContainer: element,
          endOffset: 0,
        }),
      ),
    (...args) => !composition && edit(...args),
  );

  const applyInput = (
    operation: InputEdit | null,
    event: InputEvent,
    reuse: boolean,
  ) => {
    if (!operation) {
      return false;
    }
    if (
      (operation[0] === EditCommand.ReplaceRange ||
        operation[0] === EditCommand.Paste) &&
      operation[2] === undefined
    ) {
      // Some platforms expose the replacement text only on the input event.
      let transfer = event.dataTransfer?.getData("text/plain");
      if (operation[0] === EditCommand.Paste) {
        transfer = pasteText(event.dataTransfer);
      }
      const text = transfer ?? event.data;
      if (text === null) {
        return false;
      }
      return commit(reuse, [
        operation[0],
        operation[1],
        text,
        operation[3],
        operation[4],
      ]);
    }
    return commit(reuse, operation);
  };

  listen("beforeinput", (event) => {
    if (composition || event.isComposing) {
      const [range] = event.getTargetRanges();
      if (composition && !composition.target && range) {
        composition.target = targetRange(range, composition.before, read) ?? undefined;
      }
      return;
    }
    pending = undefined;
    const before = selectionNow();
    const operation = readInput(event, before);
    if (event.cancelable) {
      event.preventDefault();
      applyInput(operation, event, true);
    } else {
      pending = { edit: operation, before };
    }
  });
  listen("input", (event) => {
    if (!(event instanceof InputEvent)) {
      return;
    }
    if (composition || event.isComposing) {
      return;
    }
    const before = pending?.before ?? renderedSelection;
    let operation;
    if (pending) {
      operation = pending.edit;
    } else {
      operation = readInput(event, before);
    }
    pending = undefined;
    if (!applyInput(operation, event, false)) {
      restoreAt(before);
    }
  });
  listen("compositionstart", () => {
    composition = { before: selectionNow() };
    pending = undefined;
  });
  listen("compositionend", (event) => {
    const current = composition;
    composition = undefined;
    if (
      current &&
      (!event.data ||
        !commit(false, [
          EditCommand.ReplaceRange,
          current.before,
          event.data,
          undefined,
          current.target ?? current.before,
        ]))
    ) {
      restoreAt(current.before);
    }
  });
  listen("keydown", (event) => {
    if (composition || event.isComposing) {
      return;
    }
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
    } else if (!event.altKey) {
      handleKey(event, editor, selectionNow, edit);
    }
  });
  bindSelectionEvents(editor, listeners.signal, {
    markdown,
    read: (native, copy) => read(native, copy),
    selectionNow,
    edit,
    showError,
  });
  listen("paste", (event) => {
    event.preventDefault();
    const text = pasteText(event.clipboardData);
    if (text) {
      edit(EditCommand.Paste, selectionNow(), text);
    }
  });
  listen("click", (event) => {
    if (event.target instanceof Element && event.target.closest("a")) {
      event.preventDefault();
    }
  });
  const destroy = () => {
    if (listeners.signal.aborted) {
      return;
    }
    listeners.abort();
    clearBlockHighlight(editor);
    if (previousEditable === null) {
      editor.removeAttribute("contenteditable");
    } else {
      editor.setAttribute("contenteditable", previousEditable);
    }
  };
  try {
    applyTheme(editor, theme, listeners.signal);
    editor.setAttribute("contenteditable", "true");
    editor.focus();
    restore(markdown.current());
  } catch (error) {
    destroy();
    throw error;
  }
  const focus = () => {
    editor.focus();
    restore({ ...markdown.current(), selection: renderedSelection }, true);
  };
  const sync = markdown.sharing;
  if (!sync) {
    return { destroy, focus, sharing: undefined };
  }
  const finishComposition = async () => {
    if (composition && !listeners.signal.aborted) {
      await new Promise<void>((resolve, reject) => {
        const abort = () => reject(new Error("Editor destroyed during composition"));
        listeners.signal.addEventListener("abort", abort, { once: true });
        editor.addEventListener(
          "compositionend",
          () => {
            listeners.signal.removeEventListener("abort", abort);
            resolve();
          },
          { once: true, signal: listeners.signal },
        );
      });
    }
    if (listeners.signal.aborted) {
      throw new Error("Editor has been destroyed");
    }
  };
  const sharing = {
    operation: sync.operation,
    /** Publish one batch per committed local command, after rendering it. */
    startSharing(this: void, writer: Uint8Array, onLocalOperations?: typeof publish) {
      sync.startSharing(writer);
      publish = onLocalOperations;
    },
    joinRelay(
      this: void,
      target: Uint8Array,
      writer: Uint8Array,
      send: (frame: Uint8Array<ArrayBuffer>) => void,
    ) {
      const peer = sync.joinRelay(target, writer);
      publish = (operations) => {
        for (const operation of operations) {
          send(peer.publish(operation));
        }
      };
      return {
        subscribe: peer.subscribe,
        async receive(frame: Uint8Array) {
          await finishComposition();
          const { state, subscribed } = peer.receive(frame, selectionNow());
          if (state) {
            restore(state, true);
          }
          if (subscribed) {
            for (
              let upload = peer.nextUpload();
              upload.length;
              upload = peer.nextUpload()
            ) {
              send(upload);
            }
          }
          return subscribed;
        },
      };
    },
    async applyRemote(this: void, operation: Uint8Array) {
      await finishComposition();
      const state = sync.applyRemote(operation, selectionNow());
      if (state) {
        restore(state, true);
      }
    },
  };
  return { destroy, focus, sharing };
}
