import {
  buttonById,
  dialogById,
  elementById,
  keepEditorFocus,
  visibleArea,
} from "./elements.js";
import { local, ui } from "./language.js";
import type { Update } from "./completion-worker.js";

function tablePrompt(cell: HTMLTableCellElement) {
  const table = cell.closest("table");
  const row = cell.closest("tr");
  if (!table || !row) {
    return "";
  }

  const column = cell.cellIndex;
  const first = Math.max(0, column - 4);
  const values = (line: HTMLTableRowElement) =>
    Array.from(line.cells)
      .slice(first, column + 1)
      .map((item) => item.textContent.trim().slice(-48).replaceAll("|", "\\|"));
  const current = "| " + values(row).join(" | ");
  if (row.rowIndex === 0) {
    return current;
  }

  const headers = values(table.rows[0]);
  const lines = [
    "| " + headers.join(" | ") + " |",
    "| " + headers.map(() => "---").join(" | ") + " |",
  ];
  if (row.rowIndex > 1) {
    lines.push("| " + values(table.rows[row.rowIndex - 1]).join(" | ") + " |");
  }
  return [...lines, current].join("\n");
}

function markdownPrompt(block: HTMLElement) {
  const text = block.textContent.slice(-240);
  let line = text;
  if (/^H[1-6]$/u.test(block.tagName)) {
    line = "#".repeat(Number(block.tagName[1])) + " " + text;
  }

  const item = block.closest("li");
  const list = item?.parentElement;
  if (item && list) {
    const marker = (entry: Element) => {
      if (list instanceof HTMLOListElement) {
        return String(list.start + Array.from(list.children).indexOf(entry)) + ". ";
      }
      const task = entry.querySelector<HTMLInputElement>(
        ":scope > p > input[data-extension-inline='gfm.task']",
      );
      if (!task) {
        return "- ";
      }
      if (task.checked) {
        return "- [x] ";
      }
      return "- [ ] ";
    };
    line = marker(item) + line;
    const previous = item.previousElementSibling;
    if (previous) {
      line =
        marker(previous) +
        (previous.firstElementChild?.textContent ?? "").slice(-100) +
        "\n" +
        line;
    }
  }
  if (block.closest("blockquote")) {
    line = "> " + line.replaceAll("\n", "\n> ");
  }
  return line;
}

function editorSelection() {
  const selection = document.getSelection();
  const node = selection?.focusNode;
  const editor = document.activeElement;
  if (
    !selection?.isCollapsed ||
    !node ||
    !(editor instanceof HTMLElement) ||
    editor.id !== "editor" ||
    !editor.contains(node)
  ) {
    return undefined;
  }
  let element = node.parentElement;
  if (node instanceof HTMLElement) {
    element = node;
  }
  if (!element) {
    return undefined;
  }
  return { node, editor, element, range: selection.getRangeAt(0) };
}

function atEnd(range: Range, block: HTMLElement) {
  const node = range.startContainer;
  if (node === block && block.matches(":has(> br:only-child)") && !block.textContent) {
    return !!block.closest("td,th");
  }
  if (!(node instanceof Text) || range.startOffset !== node.length) {
    return false;
  }
  const tail = range.cloneRange();
  tail.setEnd(block, block.childNodes.length);
  return !tail.toString() && !tail.cloneContents().querySelector("img,br");
}

function caret() {
  const position = editorSelection();
  if (!position) {
    return undefined;
  }
  const { element, range } = position;
  const block = element.closest<HTMLElement>("p,h1,h2,h3,h4,h5,h6");
  if (
    !block ||
    element.closest("code, a, [data-extension-inline]") ||
    block.textContent.trimStart().startsWith("/") ||
    !atEnd(range, block)
  ) {
    return undefined;
  }

  const cell = block.closest<HTMLTableCellElement>("td,th");
  if (cell) {
    return { ...position, block, cell, prompt: tablePrompt(cell) };
  }
  const prompt = markdownPrompt(block);
  if (prompt.trim().length < 3) {
    return undefined;
  }
  return { ...position, block, cell, prompt };
}

function placePreview(hint: HTMLElement, rect: DOMRect) {
  const bounds = visibleArea();
  const { style, classList } = hint;
  classList.add("preview");
  style.maxWidth = Math.min(420, bounds.right - bounds.left - 32) + "px";
  style.left = bounds.left + 16 + "px";
  const { width, height } = hint.getBoundingClientRect();
  style.left =
    Math.max(bounds.left + 16, Math.min(rect.left, bounds.right - width - 16)) + "px";
  let top = rect.bottom + 6;
  if (top + height > bounds.bottom - 8) {
    top = rect.top - height - 6;
  }
  style.top = top + "px";
  return top >= bounds.top;
}

function visibleCaret(rect: DOMRect) {
  const bounds = visibleArea();
  return (
    rect.height > 0 &&
    rect.top >= bounds.top &&
    rect.bottom <= bounds.bottom &&
    rect.left >= bounds.left &&
    rect.left <= bounds.right
  );
}

function positionHint(
  hint: HTMLElement,
  before: NonNullable<ReturnType<typeof caret>>,
  text: string,
) {
  const { cell, block, node, element, range, editor } = before;
  let rect = range.getBoundingClientRect();
  if (node === block) {
    rect = block.getBoundingClientRect();
  }
  const right = Math.min(
    innerWidth - 16,
    (cell ?? editor).getBoundingClientRect().right,
  );
  if (!visibleCaret(rect)) {
    return false;
  }
  const overlay = hint;
  const { style, classList } = overlay;
  classList.remove("preview", "compact");
  overlay.textContent = text;
  overlay.hidden = false;
  if (matchMedia("(pointer: coarse)").matches) {
    overlay.hidden = !placePreview(overlay, rect);
    return !overlay.hidden;
  }
  style.left = rect.left + "px";
  style.top = rect.top + "px";
  style.maxWidth = "none";
  const computed = getComputedStyle(element);
  style.font = computed.font;
  style.letterSpacing = computed.letterSpacing;
  style.lineHeight = rect.height + "px";
  if (overlay.getBoundingClientRect().right > right) {
    classList.add("compact");
    if (overlay.getBoundingClientRect().right > right && !placePreview(overlay, rect)) {
      overlay.hidden = true;
      return false;
    }
  }
  return true;
}

function containsArtifact(text: string) {
  return (
    /(.{1,12})\1\1/u.test(text) ||
    !/[\p{L}\p{N}]/u.test(text) ||
    /<[^>]*_of_turn>|\uFFFD|\*\*|__|~~|``|^\s*(?:#{1,6} |[-*] |\d+\. )/u.test(text) ||
    /(?:日本語|文章|例文)(?:を|の続きを)書いてください/u.test(text) ||
    /https?:\/\/|\p{Nd}{1,4}(?:年|月|日|時|分|[:：/.-]\p{Nd}{1,2})/iu.test(text)
  );
}

// A continuation only commits plain text; it cannot close an incomplete Markdown span.
export function suggestionText(result: string, prefix: string, inTable: boolean) {
  let text = result.split(/[\r\n]/u, 1)[0].trimEnd();
  if (inTable) {
    text = text.split("|", 1)[0].trimEnd();
  }
  if (
    containsArtifact(text) ||
    (!inTable &&
      /^[\p{Script=Hiragana}\p{Script=Katakana}]{1,2}[。！？]$/u.test(text)) ||
    (prefix.trim().length >= 3 && text.trimStart().startsWith(prefix.trimStart())) ||
    (prefix.trimEnd().endsWith("、") && text.startsWith("、"))
  ) {
    return "";
  }
  return text;
}

function manualShortcut(event: KeyboardEvent) {
  return event.altKey && event.code === "Slash";
}

function typingKey(event: KeyboardEvent) {
  return (
    event.key === "Shift" ||
    (event.key.length === 1 && !event.metaKey && !event.ctrlKey && !event.altKey)
  );
}

function eligibleKey(event: KeyboardEvent, composing: boolean) {
  return (
    !composing &&
    !event.isComposing &&
    !event.shiftKey &&
    !event.metaKey &&
    !event.ctrlKey
  );
}

function requestFeedback(button: HTMLButtonElement) {
  const feedback = elementById("ai-feedback");
  const trigger = button;
  let hide: number | undefined;
  const clear = () => {
    clearTimeout(hide);
    feedback.textContent = "";
    trigger.removeAttribute("aria-busy");
  };
  return {
    clear,
    waiting() {
      clear();
      trigger.setAttribute("aria-busy", "true");
      feedback.textContent = ui("Getting a suggestion…");
    },
    notice(message: string) {
      clear();
      feedback.textContent = ui(message);
      hide = window.setTimeout(clear, 3200);
    },
  };
}

function bindSuggestions(
  signal: AbortSignal,
  controls: ReturnType<typeof suggestionControls>,
  resume: () => void,
  request: (prompt: string, show: (text: string) => void) => void,
) {
  const { manual, hint, trigger } = controls;
  const feedback = requestFeedback(trigger);
  let timer: number | undefined;
  let version = 0;
  let composing = false;
  let busy = false;
  let queued: (() => void) | undefined;
  let accept:
    | {
        text: string;
        prefix: string;
        valid: () => boolean;
        insert: () => void;
      }
    | undefined;
  const dismiss = () => {
    clearTimeout(timer);
    version++;
    queued = undefined;
    feedback.clear();
    accept = undefined;
    hint.hidden = true;
    hint.textContent = "";
  };
  const show = (before: NonNullable<ReturnType<typeof caret>>, text: string) => {
    if (!text || !positionHint(hint, before, text)) {
      return;
    }
    accept = {
      text,
      prefix: before.block.textContent,
      valid: () => {
        const now = caret();
        return now?.node === before.node && now.prompt === before.prompt;
      },
      insert: () => {
        // Accepting a suggestion is one undo step, separate from the user's typing.
        before.editor.dispatchEvent(
          new InputEvent("beforeinput", {
            inputType: "insertReplacementText",
            data: text,
            bubbles: true,
            cancelable: true,
          }),
        );
      },
    };
  };
  const suggest = (explicit = false): boolean => {
    const before = caret();
    if (!before || composing) {
      return false;
    }
    if (explicit) {
      feedback.waiting();
    }
    if (busy) {
      queued = () => suggest(explicit);
      return true;
    }
    busy = true;
    const current = version;
    request(before.prompt, (result) => {
      busy = false;
      if (queued) {
        const next = queued;
        queued = undefined;
        feedback.clear();
        next();
        return;
      }
      if (current !== version) {
        return;
      }
      feedback.clear();
      const now = caret();
      if (now?.node !== before.node || now.prompt !== before.prompt) {
        return;
      }
      const text = suggestionText(result, before.block.textContent, !!before.cell);
      if (text) {
        show(now, text);
      }
      if (explicit && hint.hidden) {
        feedback.notice("No suggestion here.");
      }
    });
    return true;
  };
  const schedule = () => {
    dismiss();
    if (!manual.checked && !composing) {
      timer = window.setTimeout(suggest, 250);
    }
  };
  const options = { capture: true, signal };
  // The editor applies insertText synchronously before the event bubbles here.
  document.addEventListener(
    "beforeinput",
    (event) => {
      if (event.inputType !== "insertText" || event.isComposing) {
        dismiss();
        return;
      }
      const typed = event.data;
      if (accept && typed && accept.text.startsWith(typed)) {
        const next = caret();
        if (next?.block.textContent === accept.prefix + typed) {
          const rest = accept.text.slice(typed.length);
          dismiss();
          show(next, rest);
          return;
        }
      }
      schedule();
    },
    { signal },
  );
  document.addEventListener(
    "compositionstart",
    () => {
      composing = true;
      dismiss();
    },
    options,
  );
  document.addEventListener(
    "compositionend",
    () => {
      composing = false;
      schedule();
    },
    options,
  );
  document.addEventListener(
    "keydown",
    (event) => {
      if (typingKey(event)) {
        return;
      }
      const insert = accept;
      if (eligibleKey(event, composing)) {
        if (!event.altKey && ["Tab", "Escape"].includes(event.key) && insert?.valid()) {
          event.preventDefault();
          event.stopPropagation();
          if (event.key === "Tab") {
            insert.insert();
          }
          dismiss();
          return;
        }
        if (manualShortcut(event)) {
          dismiss();
          if (suggest(true)) {
            event.preventDefault();
            event.stopPropagation();
          }
          return;
        }
      }
      dismiss();
    },
    options,
  );
  // Revealing the next line can trigger a scroll just after typing. Only a
  // visible overlay is tied to the old position. A pending one measures again.
  window.addEventListener(
    "scroll",
    () => {
      if (accept) {
        dismiss();
      }
    },
    options,
  );
  keepEditorFocus(hint, signal);
  keepEditorFocus(trigger, signal);
  window.addEventListener(
    "pointerdown",
    (event) => {
      if (event.target === trigger || event.target === hint) {
        return;
      }
      dismiss();
    },
    options,
  );
  trigger.addEventListener(
    "click",
    () => {
      if (composing) {
        return;
      }
      dismiss();
      if (document.activeElement?.id !== "editor") {
        resume();
      }
      if (!suggest(true)) {
        feedback.notice(
          "Place the cursor at the end of a line of text or in a table cell.",
        );
      }
    },
    { signal },
  );
  hint.addEventListener(
    "click",
    () => {
      if (accept?.valid() && !composing) {
        accept.insert();
      }
      dismiss();
    },
    { signal },
  );
  for (const name of ["blur", "resize", "visibilitychange"]) {
    window.addEventListener(name, dismiss, options);
  }
  window.visualViewport?.addEventListener("resize", dismiss, { signal });
  window.visualViewport?.addEventListener("scroll", dismiss, { signal });
  signal.addEventListener("abort", dismiss);
  document.addEventListener(
    "selectionchange",
    () => {
      if (accept && !accept.valid()) {
        dismiss();
      }
    },
    { signal },
  );
}

function supported() {
  return Boolean(navigator.gpu && window.Worker);
}

const preferenceKey = "stratalith.localSuggestions";

function savedMode() {
  try {
    const mode = localStorage.getItem(preferenceKey);
    if (mode === "automatic" || mode === "manual") {
      return mode;
    }
  } catch {
    // A user can still opt in for the current tab.
  }
  return undefined;
}

function limitedDevice() {
  if (navigator.hardwareConcurrency <= 4) {
    return true;
  }
  return (
    "deviceMemory" in navigator &&
    typeof navigator.deviceMemory === "number" &&
    navigator.deviceMemory <= 4
  );
}

function dataSaver() {
  const connection: unknown = Reflect.get(navigator, "connection");
  return (
    typeof connection === "object" &&
    connection !== null &&
    "saveData" in connection &&
    connection.saveData === true
  );
}

function initialOptions(controls: ReturnType<typeof suggestionControls>) {
  const { manual, remember, detail } = controls;
  const saved = savedMode();
  const limited = limitedDevice();
  const saver = dataSaver();
  manual.checked = limited || saver;
  remember.checked = !limited && !saver;
  if (saved) {
    manual.checked = saved === "manual";
    remember.checked = true;
  }
  if (!navigator.onLine) {
    detail.textContent = local(
      "You’re offline. The model may need a connection to load. Editing still works.",
      "オフラインのため、モデルを読み込めない場合があります。編集は続けられます。",
    );
    return false;
  }
  if (saver) {
    detail.textContent = local(
      "Data saver is on. The model won’t load automatically on this connection.",
      "データ節約モードのため、この回線では自動で読み込みません。",
    );
    return false;
  }
  if (limited) {
    detail.textContent = local(
      "Try manual suggestions to reduce GPU use. The model still uses memory until you turn it off.",
      "この端末ではGPUの負荷を抑える手動補完がおすすめです。オフにするまでメモリは使います。",
    );
  }
  return Boolean(saved);
}

function rememberMode(enabled: boolean, manual: boolean) {
  try {
    if (!enabled) {
      localStorage.removeItem(preferenceKey);
    } else if (manual) {
      localStorage.setItem(preferenceKey, "manual");
    } else {
      localStorage.setItem(preferenceKey, "automatic");
    }
  } catch {
    // Suggestions still work for this tab when storage is disabled.
  }
}

function suggestionControls() {
  const manual = elementById("ai-manual");
  const remember = elementById("ai-remember");
  const progress = elementById("ai-progress");
  if (
    !(manual instanceof HTMLInputElement) ||
    !(remember instanceof HTMLInputElement) ||
    !(progress instanceof HTMLProgressElement)
  ) {
    throw new Error("Missing suggestion controls");
  }
  return {
    dialog: dialogById("ai-dialog"),
    open: buttonById("ai-open"),
    start: buttonById("ai-start"),
    state: elementById("ai-state"),
    detail: elementById("ai-detail"),
    hint: buttonById("ai-hint"),
    trigger: buttonById("ai-request"),
    manual,
    remember,
    progress,
  };
}

export function setupCompletion(resume: () => void) {
  const controls = suggestionControls();
  const { dialog, open, start, state, detail, trigger, manual, remember, progress } =
    controls;
  let worker: Worker | undefined;
  let listeners: AbortController | undefined;
  let timeout: number | undefined;
  const status = (title: string, message: string) => {
    dialog.toggleAttribute("data-ready", open.dataset.mode === "ready");
    state.textContent = title;
    detail.textContent = message;
    open.title = ui("Local suggestions") + " · " + title;
    open.setAttribute("aria-label", open.title);
    trigger.hidden = open.dataset.mode !== "ready" || !manual.checked;
  };
  const stop = (title: string, message: string) => {
    clearTimeout(timeout);
    if (worker || open.dataset.mode === "loading") {
      rememberMode(false, manual.checked);
    }
    listeners?.abort();
    worker?.terminate();
    worker = undefined;
    open.dataset.mode = "off";
    progress.hidden = true;
    start.textContent = ui("Enable suggestions");
    status(title, message);
  };
  const unavailable = () => {
    stop(
      ui("Unavailable on this device"),
      ui(
        "Requires WebGPU and HTTPS or localhost. You can keep editing without suggestions.",
      ),
    );
    start.disabled = true;
    start.hidden = true;
    elementById("ai-options").hidden = true;
    elementById("ai-privacy").hidden = true;
  };
  let recovering = false;
  const fail = () => {
    if (open.dataset.mode === "ready" && !recovering) {
      recovering = true;
      stop(ui("Restarting…"), ui("Reloading the local model."));
      enable();
      return;
    }
    stop(
      ui("Suggestions stopped"),
      ui("Check your connection or free up memory and try again. Editing still works."),
    );
  };
  open.addEventListener("click", () => dialog.showModal());
  dialog.addEventListener("close", resume);
  const showMode = () => {
    if (open.dataset.mode !== "ready") {
      return;
    }
    rememberMode(remember.checked, manual.checked);
    if (manual.checked) {
      status(
        ui("Manual"),
        ui(
          "Choose Suggest at the end of a block or in a table cell. Tap the suggestion or press Tab to insert it.",
        ),
      );
    } else {
      status(
        ui("Ready"),
        ui(
          "Tap a suggestion or press Tab to insert it. Keep typing or press Esc to dismiss it.",
        ),
      );
    }
  };
  manual.addEventListener("change", showMode);
  remember.addEventListener("change", () => {
    if (!remember.checked) {
      rememberMode(false, manual.checked);
    } else {
      showMode();
    }
  });
  if (!supported()) {
    unavailable();
    return;
  }

  const enable = () => {
    open.dataset.mode = "loading";
    try {
      worker = new Worker(new URL("./completion-worker.js", import.meta.url), {
        type: "module",
      });
    } catch {
      fail();
      return;
    }
    const active = worker;
    timeout = window.setTimeout(fail, 120000);
    active.addEventListener("error", () => {
      if (active === worker) {
        fail();
      }
    });
    start.textContent = ui("Cancel");
    status(ui("Checking device…"), ui("You can close this window and keep editing."));
    let pending: ((text: string) => void) | undefined;
    active.addEventListener("message", (event: MessageEvent<Update>) => {
      if (active !== worker) {
        return;
      }
      const update = event.data;
      switch (update.type) {
        case "unavailable":
          unavailable();
          return;
        case "failed":
          fail();
          return;
        case "progress":
          clearTimeout(timeout);
          timeout = window.setTimeout(fail, 120000);
          progress.hidden = false;
          progress.value = update.percent;
          status(
            local("Loading · ", "読み込み中・") + update.percent + "%",
            ui("You can close this window and keep editing."),
          );
          return;
        case "ready":
          clearTimeout(timeout);
          open.dataset.mode = "ready";
          start.textContent = ui("Turn off");
          progress.hidden = true;
          showMode();
          listeners = new AbortController();
          bindSuggestions(listeners.signal, controls, resume, (prompt, show) => {
            pending = show;
            timeout = window.setTimeout(fail, 30000);
            active.postMessage(prompt, []);
          });
          return;
        case "result":
          clearTimeout(timeout);
          recovering = false;
          const deliver = pending;
          pending = undefined;
          deliver?.(update.text);
      }
    });
  };

  start.addEventListener("click", () => {
    recovering = false;
    if (worker) {
      stop(ui("Off"), ui("Model unloaded. Your browser may keep the download cached."));
      return;
    }
    enable();
  });

  if (initialOptions(controls)) {
    enable();
  }
}
