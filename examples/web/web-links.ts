import { buttonById, dialogById, elementById } from "./elements.js";
import { local, ui } from "./language.js";
import type { attachEditor } from "../../browser/src/index.js";

export interface LinkPage {
  element: HTMLElement;
  prepareLink: ReturnType<typeof attachEditor>["prepareLink"];
  resume(): void;
}
type Current = () => LinkPage | undefined;
type Label = { range: Range; anchor?: HTMLAnchorElement };
type Apply = (url: string | null) => Promise<boolean>;
type Selected = { range: Range; text: Element[] };

function linkContents(anchor: HTMLAnchorElement): Label {
  const range = document.createRange();
  range.selectNodeContents(anchor);
  return { range, anchor };
}

function linkLabel(target: Selected): Label | undefined {
  const links = new Set(target.text.map((parent) => parent.closest("a")));
  if (links.size !== 1) {
    return undefined;
  }
  const [anchor] = links;
  if (anchor) {
    return linkContents(anchor);
  }
  return { range: target.range };
}

function address(anchor: HTMLAnchorElement) {
  return anchor.getAttribute("href") ?? anchor.dataset.linkUrl ?? "";
}

function webUrl(text: string) {
  if (!/^https?:\/\/[^/?#]/iu.test(text) || /[\s<>"\\\p{Cc}\p{Cf}]/u.test(text)) {
    return undefined;
  }
  try {
    const url = new URL(text);
    if (url.host && !url.username && !url.password) {
      return url;
    }
  } catch {
    // Imported Markdown can contain relative or malformed destinations.
  }
  return undefined;
}

function addressInput() {
  const input = elementById("link-url");
  if (!(input instanceof HTMLInputElement)) {
    throw new Error("Expected a link address input");
  }
  return input;
}

function linkDialog(current: Current) {
  const panel = dialogById("link-dialog");
  const url = addressInput();
  const error = elementById("link-error");
  const submit = buttonById("link-apply");
  const remove = buttonById("link-remove");
  let editing: { page: LinkPage; apply: Apply; initial: string } | undefined;
  const reset = () => {
    error.hidden = true;
    url.removeAttribute("aria-invalid");
    submit.disabled = !url.value.trim() || url.value.trim() === editing?.initial;
    remove.disabled = false;
  };
  const save = async (value: string | null) => {
    const request = editing;
    if (!request || !panel.open) {
      return;
    }
    if (value !== null && !webUrl(value)) {
      error.hidden = false;
      error.textContent = local(
        "Use a full https:// or http:// address without a username or password.",
        "ユーザー名やパスワードを含まない、https:// または http:// から始まるURLを入力してください。",
      );
      url.setAttribute("aria-invalid", "true");
      url.focus();
      return;
    }
    submit.disabled = true;
    remove.disabled = true;
    const applied = request.page === current() && (await request.apply(value));
    if (request !== editing) {
      return;
    }
    if (applied) {
      panel.close();
      return;
    }
    error.hidden = false;
    error.textContent = local(
      "Couldn’t change this link. Close the window and select the text again.",
      "リンクを変更できませんでした。画面を閉じて文字を選び直してください。",
    );
  };
  elementById("link-form").addEventListener("submit", (event) => {
    event.preventDefault();
    if (!submit.disabled) {
      void save(url.value.trim());
    }
  });
  url.addEventListener("input", reset);
  remove.addEventListener("click", () => {
    void save(null);
  });
  panel.addEventListener("close", () => {
    if (panel.open) {
      return;
    }
    if (editing?.page === current() && !document.querySelector("dialog[open]")) {
      editing?.page.resume();
    }
    editing = undefined;
    url.value = "";
    elementById("link-label").textContent = "";
  });
  return (page: LinkPage, label: Label) => {
    const { range, anchor } = label;
    const apply = page.prepareLink(new StaticRange(range));
    if (!apply) {
      return false;
    }
    let initial = "";
    elementById("link-heading").textContent = ui("Add link");
    if (anchor) {
      initial = address(anchor);
      elementById("link-heading").textContent = ui("Edit link");
    }
    editing = { page, apply, initial };
    remove.hidden = !anchor;
    elementById("link-label").textContent = range.toString().replaceAll("\u200b", "");
    url.value = initial;
    reset();
    // WebKit otherwise refocuses the start of the editor before dispatching
    // "close", replacing the saved selection that resume() will restore.
    page.element.blur();
    panel.showModal();
    url.select();
    return true;
  };
}

function showHost(anchor: HTMLAnchorElement) {
  const open = elementById("link-open");
  const destination = webUrl(address(anchor));
  open.hidden = !destination;
  elementById("link-local").hidden = !!destination;
  if (!destination) {
    open.removeAttribute("href");
    open.removeAttribute("title");
    return;
  }
  open.querySelector("span")?.replaceChildren(destination.host);
  open.setAttribute("href", destination.href);
  open.title = destination.href;
  open.setAttribute(
    "aria-label",
    local(
      "Open " + destination.host + " in a new tab",
      destination.host + " を新しいタブで開く",
    ),
  );
}

interface LinkOptions {
  current: Current;
  select: (editor: HTMLElement) => Selected | undefined;
  place: (element: HTMLElement, range: Range) => boolean;
}

function linkPreview(
  { current, place }: LinkOptions,
  edit: ReturnType<typeof linkDialog>,
) {
  const preview = elementById("link-preview");
  const change = buttonById("link-edit");
  let frame = 0;
  let active: HTMLAnchorElement | undefined;
  const watch = new MutationObserver(() => {
    if (!active?.isConnected || !current()?.element.contains(active)) {
      hide();
    }
  });
  const hide = () => {
    cancelAnimationFrame(frame);
    if (!active) {
      return;
    }
    if (preview.matches(":popover-open")) {
      preview.hidePopover();
    }
    watch.disconnect();
    active = undefined;
  };
  preview.addEventListener("toggle", () => {
    if (!preview.matches(":popover-open")) {
      hide();
    }
  });
  const show = (anchor: HTMLAnchorElement) => {
    const page = current();
    if (
      !page ||
      !page.element.contains(anchor) ||
      !document.getSelection()?.isCollapsed
    ) {
      return;
    }
    if (!preview.showPopover) {
      edit(page, linkContents(anchor));
      return;
    }
    showHost(anchor);
    active = anchor;
    watch.observe(page.element.parentNode ?? page.element, {
      childList: true,
      subtree: true,
    });
    change.hidden = !anchor.textContent;
    preview.showPopover();
    if (!place(preview, linkContents(anchor).range)) {
      hide();
    }
  };
  document.addEventListener("click", (event) => {
    if (!(event.target instanceof Element)) {
      return;
    }
    const anchor = event.target.closest("a");
    if (!anchor || !current()?.element.contains(anchor)) {
      return;
    }
    event.preventDefault();
    // A click inside selected text collapses the selection after the click handler.
    cancelAnimationFrame(frame);
    frame = requestAnimationFrame(() => show(anchor));
  });
  change.addEventListener("click", () => {
    const page = current();
    const anchor = active;
    hide();
    if (page && anchor && page.element.contains(anchor)) {
      edit(page, linkContents(anchor));
    }
  });
  document.addEventListener("keydown", (event) => {
    if (event.key !== "Tab" && !preview.contains(document.activeElement)) {
      hide();
    }
  });
  window.addEventListener("scroll", hide, true);
  window.addEventListener("resize", hide);
  document.addEventListener("beforeinput", hide);
  return hide;
}

function linkShortcut(event: KeyboardEvent) {
  return (
    event.code === "KeyK" &&
    (event.ctrlKey || event.metaKey) &&
    !event.shiftKey &&
    !event.altKey &&
    !event.isComposing &&
    !event.defaultPrevented
  );
}

function innerLink(editor: HTMLElement) {
  const node = document.getSelection()?.focusNode;
  if (node && editor.contains(node)) {
    const anchor = node.parentElement?.closest("a");
    if (anchor) {
      return linkContents(anchor);
    }
  }
  return undefined;
}

export function setupWebLinks(options: LinkOptions) {
  const button = buttonById("format-link");
  const edit = linkDialog(options.current);
  const hide = linkPreview(options, edit);
  const activate = () => {
    const page = options.current();
    if (!page) {
      return false;
    }
    if (button === document.activeElement) {
      page.resume();
    }
    const selected = options.select(page.element);
    let label: Label | undefined;
    if (selected) {
      label = linkLabel(selected);
    } else if (document.getSelection()?.isCollapsed) {
      label = innerLink(page.element);
    }
    if (!label) {
      return false;
    }
    hide();
    return edit(page, label);
  };
  button.addEventListener("click", activate);
  document.addEventListener("keydown", (event) => {
    if (
      linkShortcut(event) &&
      document.activeElement === options.current()?.element &&
      activate()
    ) {
      event.preventDefault();
    }
  });
  return (target: Selected) => {
    const label = linkLabel(target);
    button.disabled = !label;
    button.setAttribute("aria-pressed", String(!!label?.anchor));
  };
}
