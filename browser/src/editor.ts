import { paragraphExit } from "./paragraph-exit.js";
import { slashMenu } from "./slash.js";
import { bindControls } from "./controls.js";
import { handleKeyboardInput, inputEdit, pasteText } from "./input.js";
import {
  bindSelectionEvents,
  clearBlockHighlight,
  selectsWholeDocument,
  targetRange,
} from "./selection.js";
import {
  type ReadSelection,
  type RenderExtensionBlock,
  type RenderExtensionInline,
  renderEditableDocument,
  renderedBlock,
  watchComposition,
} from "./rich-text.js";
import {
  type BlockReplacement,
  type DocumentSelection,
  EditCommand,
  type InputEdit,
  type Markdown,
  blockSelectionTag,
} from "./wasm.js";

// Editing replaces the table element. Keep the horizontal position until the
// caret moves beyond a visible edge, including when tabbing between cells.
function revealTableCell(leaf: HTMLElement | undefined, scrollLeft = 0) {
  const cell = leaf?.closest("td,th");
  const table = cell?.closest("table");
  if (!cell || !table || table.scrollWidth <= table.clientWidth) {
    return;
  }
  table.scrollLeft = scrollLeft;
  const frame = table.getBoundingClientRect();
  const bounds = cell.getBoundingClientRect();
  table.scrollLeft +=
    Math.min(0, bounds.left - frame.left) + Math.max(0, bounds.right - frame.right);
}

// A programmatically restored selection does not scroll like native input.
// An empty paragraph has no text range, but its placeholder break has a box.
function caretBounds(range: Range) {
  const caret = range.getBoundingClientRect();
  if (caret.height) {
    return caret;
  }
  const container = range.startContainer;
  const next = container.childNodes[range.startOffset];
  if (next instanceof HTMLBRElement) {
    return next.getBoundingClientRect();
  }
  if (container instanceof HTMLElement && !container.textContent) {
    return container.getBoundingClientRect();
  }
  return undefined;
}

function revealCaret(editor: HTMLElement) {
  const selection = document.getSelection();
  if (
    document.activeElement !== editor ||
    !selection?.isCollapsed ||
    !selection.rangeCount ||
    !editor.contains(selection.focusNode)
  ) {
    return;
  }
  scrollToRange(editor, selection.getRangeAt(0));
}

function scrollToRange(editor: HTMLElement, range: Range) {
  const delta = (node: Element, top: number, bottom: number) => {
    const caret = caretBounds(range);
    if (!caret?.height) {
      return 0;
    }
    const style = getComputedStyle(node);
    const start = top + (Number.parseFloat(style.scrollPaddingTop) || 0);
    const end = bottom - (Number.parseFloat(style.scrollPaddingBottom) || 0);
    // Leave space for the next line when writing through the bottom edge.
    const room = Math.min(caret.height, Math.max(0, (end - start - caret.height) / 2));
    if (caret.top < start) {
      return Math.floor(caret.top - start - room);
    }
    if (caret.bottom > end) {
      return Math.ceil(caret.bottom - end + room);
    }
    return 0;
  };

  for (
    let node: HTMLElement | null = editor;
    node && node !== document.scrollingElement;
    node = node.parentElement
  ) {
    if (
      node.scrollHeight > node.clientHeight &&
      /auto|scroll/.test(getComputedStyle(node).overflowY)
    ) {
      const top = node.getBoundingClientRect().top + node.clientTop;
      node.scrollTop += delta(node, top, top + node.clientHeight);
    }
  }
  const { offsetTop: top, height } = window.visualViewport ?? {
    offsetTop: 0,
    height: window.innerHeight,
  };
  const scroll = delta(document.documentElement, top, top + height);
  if (scroll) {
    window.scrollBy(0, scroll);
  }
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

function teardownEditor(editor: HTMLElement, listeners: AbortController) {
  const previousEditable = editor.getAttribute("contenteditable");

  return () => {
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
}

function readInput(
  editor: HTMLElement,
  read: ReadSelection,
  event: InputEvent,
  before: DocumentSelection,
): InputEdit | null {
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
}

export interface Presentation {
  /** Localize control labels and slash command captions without changing their IDs. */
  controlLabel?: (label: string) => string;
  /** Set or defer the source of an image after URL validation. */
  renderImage?: (image: HTMLImageElement, url: string) => HTMLElement;
  renderExtension?: RenderExtensionBlock;
  /** Set data-activate-inline on the returned element to dispatch clicks to its rule. */
  renderInline?: RenderExtensionInline;
  /** Use false for plain rendering, or supply trusted nested CSS rules. */
  theme?: string | false;
}

function queueEdits(
  markdown: Markdown,
  signal: AbortSignal,
  applyEdit: (reuse: boolean, args: InputEdit) => boolean,
  showError: (error: unknown) => void,
) {
  // Most edits commit synchronously. At a cold undo boundary, queue following
  // keystrokes against the selection restored by the preceding command.
  let loadingHistory: Promise<void> | undefined;
  const commit = (reuse: boolean, args: InputEdit) => {
    const previous = loadingHistory;
    const ready = previous ?? markdown.prepareHistory(args[0]);
    if (!ready) {
      return applyEdit(reuse, args);
    }
    const run = async () => {
      await ready;
      if (signal.aborted) {
        return;
      }
      const queued: InputEdit = [...args];
      if (previous) {
        await markdown.prepareHistory(args[0]);
        const cursor = markdown.current().selection;
        if (args[4] === args[1]) {
          queued[4] = cursor;
        }
        queued[1] = cursor;
      }
      if (!signal.aborted) {
        applyEdit(reuse, queued);
      }
    };
    const pendingEdit: Promise<void> = run()
      .catch(showError)
      .finally(() => {
        if (loadingHistory === pendingEdit) {
          loadingHistory = undefined;
        }
      });
    loadingHistory = pendingEdit;
    return true;
  };
  return {
    commit,
    async settle(this: void) {
      for (let task = loadingHistory; task; task = loadingHistory) {
        await task;
      }
    },
  };
}

// Some browsers clear the native selection before firing blur. Remember
// keyboard and pointer moves while the editor still owns the selection.
function trackSelection(
  editor: HTMLElement,
  signal: AbortSignal,
  remember: () => void,
) {
  document.addEventListener(
    "selectionchange",
    () => {
      if (document.activeElement === editor) {
        remember();
      }
    },
    { signal },
  );
  editor.addEventListener("blur", remember, { signal });
}

export function bindEditor(
  editor: HTMLElement,
  markdown: Markdown,
  showError: (error: unknown) => void,
  {
    renderExtension,
    renderInline,
    renderImage,
    controlLabel = (label) => label,
    theme = markdown.theme,
  }: Presentation = {},
) {
  type State = ReturnType<Markdown["current"]>;
  let read: ReadSelection;
  let renderedSelection: DocumentSelection;
  let pending: { edit: InputEdit | null; before: DocumentSelection } | undefined;
  let composition:
    | { before: DocumentSelection; target?: DocumentSelection; finish: () => boolean }
    | undefined;

  const restore = ({ nodes, selection }: State, reuse = false) => {
    exits.clear();
    slash.close();
    hideControls();
    renderedSelection = selection;
    const focus = selection[2];
    const scroll = renderedBlock(editor, focus)?.closest("table")?.scrollLeft;
    read = renderEditableDocument(editor, nodes, selection, reuse, {
      renderExtension,
      renderInline,
      renderImage,
    });
    revealTableCell(renderedBlock(editor, focus), scroll);
  };
  const selectionNow = () =>
    exits.source() ?? read(document.getSelection()) ?? renderedSelection;
  const restoreAt = (selection: DocumentSelection, reuse = false) =>
    restore({ ...markdown.current(), selection }, reuse);
  const listeners = new AbortController();
  const exits = paragraphExit(editor, markdown, listeners.signal);
  const listen = <EventName extends keyof HTMLElementEventMap>(
    type: EventName,
    listener: (event: HTMLElementEventMap[EventName]) => void,
  ) => editor.addEventListener(type, listener, { signal: listeners.signal });

  let flush: (() => void) | undefined;
  let publish: ((operations: readonly Uint8Array[]) => void) | undefined;
  const applyEdit = (reuse: boolean, args: InputEdit) => {
    let result;
    try {
      result = markdown.edit(...exits.redirect(args));
      if (!result) {
        return false;
      }
      restore(result, reuse);
      revealCaret(editor);
    } catch (error) {
      showError(error);
      return false;
    }
    try {
      flush?.();
      if (publish && result.operations) {
        publish(result.operations());
      }
    } catch (error) {
      showError(error);
    }
    return true;
  };

  const { commit, settle } = queueEdits(
    markdown,
    listeners.signal,
    applyEdit,
    showError,
  );
  const edit = (...args: InputEdit) => commit(true, args);

  const slash = slashMenu(
    { editor, signal: listeners.signal, controlLabel },
    markdown,
    edit,
    restoreAt,
  );
  const hideControls = bindControls(
    { editor, signal: listeners.signal, controlLabel },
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
    if (exits.dismissDeletion(event)) {
      // Non-cancelable input has already changed the DOM. Let the caller restore it.
      return reuse;
    }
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
    if (!exits.source() && slash.intercept(event, before)) {
      event.preventDefault();
      return;
    }
    const operation = readInput(editor, read, event, before);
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
      operation = readInput(editor, read, event, before);
    }
    pending = undefined;
    if (!applyInput(operation, event, false)) {
      restoreAt(before);
    }
  });
  listen("compositionstart", () => {
    composition ??= {
      before: selectionNow(),
      finish: watchComposition(editor, listeners.signal),
    };
    pending = undefined;
  });
  listen("compositionend", (event) => {
    const current = composition;
    composition = undefined;
    if (!current) {
      return;
    }
    const reuse = current.finish();
    if (!exits.source() && /^[／/]/u.test(event.data)) {
      restoreAt(current.before, reuse);
      if (slash.open(current.before, event.data)) {
        return;
      }
    }
    if (
      !event.data ||
      !commit(reuse, [
        EditCommand.ReplaceRange,
        current.before,
        event.data,
        undefined,
        current.target ?? current.before,
      ])
    ) {
      restoreAt(current.before, reuse);
    }
  });
  listen("keydown", (event) => {
    if (composition || event.isComposing) {
      return;
    }
    if (exits.key(event, selectionNow(), edit)) {
      event.preventDefault();
      return;
    }
    handleKeyboardInput(event, editor, selectionNow, edit);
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
    if (!(event.target instanceof Element)) {
      return;
    }
    const atom = event.target.closest("[data-extension-inline][data-activate-inline]");
    if (atom && editor.contains(atom)) {
      // Only the committed document should determine the rendered control state.
      event.preventDefault();
      if (composition) {
        return;
      }
      const range = document.createRange();
      range.setStartBefore(atom);
      range.collapse(true);
      const target = read(new StaticRange(range));
      if (target && edit(EditCommand.ActivateInline, target)) {
        editor.focus({ preventScroll: true });
      }
    } else if (event.target.closest("a")) {
      event.preventDefault();
    }
  });
  const destroy = teardownEditor(editor, listeners);
  try {
    applyTheme(editor, theme, listeners.signal);
    editor.setAttribute("contenteditable", "true");
    editor.focus();
    restore(markdown.current());
    trackSelection(editor, listeners.signal, () => {
      if (!composition) {
        renderedSelection = selectionNow();
      }
    });
  } catch (error) {
    destroy();
    throw error;
  }
  const sync = markdown.sharing;
  const finishComposition = async () => {
    await settle();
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
    onLocalOperations(this: void, callback?: typeof publish) {
      publish = callback;
    },
    joinRelay(
      this: void,
      target: Uint8Array,
      send: (frame: Uint8Array<ArrayBuffer>) => void,
      writable: () => boolean = () => true,
    ) {
      const peer = sync.joinRelay(target);
      const drain = () => {
        while (writable()) {
          if (flush !== drain) {
            return;
          }
          const upload = peer.nextUpload();
          if (!upload.length) {
            return;
          }
          send(upload);
        }
      };
      flush = drain;
      const leave = () => {
        if (flush === drain) {
          flush = undefined;
          peer.leave();
          listeners.signal.removeEventListener("abort", leave);
        }
      };
      listeners.signal.addEventListener("abort", leave, { once: true });
      return {
        leave,
        resumeUploads: drain,
        subscribe: peer.subscribe,
        async receive(frame: Uint8Array) {
          await finishComposition();
          if (flush !== drain) {
            return false;
          }
          const { state, subscribed } = peer.receive(frame, selectionNow());
          if (state) {
            restore(state, true);
          }
          if (subscribed) {
            drain();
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
        flush?.();
      }
    },
  };
  return {
    destroy,
    selection: selectionNow,
    /** Capture the label before the URL field takes focus. A newer document
     * invalidates this action, even if the selection still fits its length. */
    prepareLink(this: void, label: Selection | StaticRange) {
      if (composition || listeners.signal.aborted) {
        return undefined;
      }
      const selection = read(label);
      if (
        !selection ||
        selection[0] !== selection[2] ||
        selection[1] === selection[3]
      ) {
        return undefined;
      }
      const revision = markdown.captureDraft.count();
      return async (url: string | null) => {
        await settle();
        if (
          composition ||
          listeners.signal.aborted ||
          markdown.captureDraft.count() !== revision
        ) {
          return false;
        }
        if (url === null) {
          return edit(EditCommand.RemoveLink, selection);
        }
        return edit(EditCommand.SetLink, selection, url);
      };
    },
    /** Apply a toolbar action to the live selection, never a stale caret after blur. */
    toggleFormat(this: void, style: "bold" | "italic" | "code") {
      if (
        composition ||
        listeners.signal.aborted ||
        document.activeElement !== editor
      ) {
        return false;
      }
      const commands = {
        bold: EditCommand.ToggleBold,
        italic: EditCommand.ToggleItalic,
        code: EditCommand.ToggleCode,
      };
      const selection = read(document.getSelection());
      return !!selection && edit(commands[style], selection);
    },
    async replaceBlocks(this: void, replacement: BlockReplacement) {
      await finishComposition();
      if (
        listeners.signal.aborted ||
        markdown.captureDraft.count() !== replacement.operationCount
      ) {
        return false;
      }
      return edit(
        EditCommand.ReplaceBlocks,
        selectionNow(),
        undefined,
        undefined,
        replacement,
      );
    },
    focus(this: void) {
      editor.focus({ preventScroll: true });
      restore({ ...markdown.current(), selection: renderedSelection }, true);
    },
    sharing,
  };
}
