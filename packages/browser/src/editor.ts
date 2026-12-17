import { bindControls } from "./controls.js";
import { handleKeyboardInput, inputEdit, pasteText } from "./input.js";
import {
  bindSelectionEvents,
  clearBlockHighlight,
  selectsWholeDocument,
  targetRange,
} from "./selection.js";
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
} from "./wasm.js";

type Markdown = Awaited<ReturnType<typeof loadMarkdown>>;
type ReadSelection = ReturnType<typeof renderEditableDocument>;
type InputEdit = Parameters<Markdown["edit"]>;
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

export function bindEditor(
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
