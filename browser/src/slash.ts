import type { ControlHost } from "./controls.js";
import {
  type DocumentSelection,
  EditCommand,
  type InputEdit,
  type Markdown,
} from "./wasm.js";

let menuId = 0;

export function slashMenu(
  { editor, signal, controlLabel }: ControlHost,
  markdown: Markdown,
  edit: (...args: InputEdit) => boolean,
  restore: (target: DocumentSelection) => void,
) {
  const panel = document.createElement("div");
  panel.className = "slash-menu";
  panel.setAttribute("role", "search");
  panel.setAttribute("aria-label", controlLabel("Search commands"));
  panel.style.cssText =
    "position:fixed;z-index:10000;width:min(290px,95vw);background:Canvas;color:CanvasText;border:1px solid #8886;border-radius:10px;padding:6px;box-sizing:border-box;box-shadow:0 6px 24px #0002;font:14px system-ui;color-scheme:light dark";
  const query = document.createElement("input");
  query.placeholder = controlLabel("Search commands");
  query.setAttribute("aria-label", controlLabel("Slash command"));
  query.style.cssText =
    "width:100%;box-sizing:border-box;padding:8px;background:transparent;color:inherit;font:inherit;border:none;border-bottom:1px solid #8884";
  const list = document.createElement("div");
  list.id = "stratalith-commands-" + ++menuId;
  list.setAttribute("role", "listbox");
  list.setAttribute("aria-label", controlLabel("Slash command"));
  query.setAttribute("role", "combobox");
  query.setAttribute("aria-expanded", "true");
  query.setAttribute("aria-controls", list.id);
  query.setAttribute("aria-autocomplete", "list");
  list.style.cssText = "max-height:min(250px,35vh);overflow:auto";
  panel.append(query, list);
  let session = new AbortController();
  const close = () => {
    session.abort();
    panel.remove();
  };
  signal.addEventListener("abort", close);
  panel.addEventListener("mousedown", (event) => {
    if (event.target !== query) {
      event.preventDefault();
    }
  });
  const open = (target: DocumentSelection, text: string) => {
    const initial = text.slice(1);
    let items = markdown.searchSlash(target, initial);
    if (!items.length) {
      return false;
    }
    session = new AbortController();
    const options = { signal: session.signal };
    const range = document.getSelection();
    let rect = editor.getBoundingClientRect();
    if (range?.rangeCount) {
      const caret = range.getRangeAt(0).getBoundingClientRect();
      if (caret.height) {
        rect = caret;
      } else if (range.focusNode instanceof Element) {
        rect = range.focusNode.getBoundingClientRect();
      }
    }
    let index = 0;
    const finish = (name?: string) => {
      close();
      editor.focus({ preventScroll: true });
      if (!name || !edit(EditCommand.Slash, target, name)) {
        restore(target);
      }
    };
    const highlight = () => {
      query.removeAttribute("aria-activedescendant");
      for (const [position, button] of Array.from(list.children).entries()) {
        if (button instanceof HTMLButtonElement) {
          button.style.background = "transparent";
          if (position === index) {
            button.style.background = "var(--stratalith-menu-selection, #508cf633)";
            query.setAttribute("aria-activedescendant", button.id);
          }
          button.setAttribute("aria-selected", String(position === index));
        }
      }
      list.children[index]?.scrollIntoView({ block: "nearest" });
    };
    const render = () => {
      list.replaceChildren();
      for (const { name, label } of items) {
        const button = document.createElement("button");
        button.type = "button";
        button.id = list.id + "-" + list.childElementCount;
        button.tabIndex = -1;
        button.setAttribute("role", "option");
        button.style.cssText =
          "display:flex;justify-content:space-between;width:100%;cursor:pointer;padding:8px;border:0;color:inherit;border-radius:5px;font:inherit";
        const alias = document.createElement("span");
        alias.textContent = "/" + name;
        alias.style.opacity = "0.8";
        button.append(controlLabel(label), alias);
        button.addEventListener("pointermove", () => {
          const next = items.findIndex((item) => item.name === name);
          if (index !== next) {
            index = next;
            highlight();
          }
        });
        button.addEventListener("click", () => finish(name));
        list.append(button);
      }
      if (!items.length) {
        const empty = document.createElement("div");
        empty.setAttribute("role", "option");
        empty.setAttribute("aria-disabled", "true");
        empty.textContent = controlLabel("No matches");
        list.append(empty);
      }
      panel.style.left =
        Math.max(0, Math.min(rect.left, innerWidth - panel.offsetWidth - 6)) + "px";
      let top = rect.bottom + 4;
      if (top + panel.offsetHeight > innerHeight) {
        top = rect.top - panel.offsetHeight - 4;
      }
      panel.style.top = Math.max(0, top) + "px";
      highlight();
    };
    query.value = initial;
    query.addEventListener(
      "input",
      () => {
        items = markdown.searchSlash(target, query.value);
        index = 0;
        render();
      },
      options,
    );
    const move = (step: number) => {
      if (items.length) {
        index = (index + items.length + step) % items.length;
        highlight();
      }
    };
    query.addEventListener(
      "keydown",
      (event) => {
        if (event.isComposing || event.keyCode === 229) {
          return;
        }
        const key = event.key;
        if (key === "Escape" || (key === "Backspace" && !query.value)) {
          finish();
        } else if (key === "Enter" && items.length) {
          finish(items[index].name);
        } else if (key === "ArrowUp") {
          move(-1);
        } else if (key === "ArrowDown") {
          move(1);
        } else {
          return;
        }
        event.preventDefault();
        event.stopPropagation();
      },
      options,
    );
    document.body.append(panel);
    query.addEventListener("blur", close, options);
    render();
    query.focus({ preventScroll: true });
    return true;
  };
  const intercept = (event: InputEvent, target: DocumentSelection) =>
    event.cancelable &&
    event.inputType === "insertText" &&
    event.data !== null &&
    /^[／/]/u.test(event.data) &&
    open(target, event.data);

  return { open, close, intercept };
}
