import { buttonById, elementById } from "./elements.js";
import { type LinkPage, setupWebLinks } from "./web-links.js";

const actions = [
  { style: "bold", selector: "strong,b" },
  { style: "italic", selector: "em,i" },
  { style: "code", selector: "code" },
] as const;
type Style = (typeof actions)[number]["style"];

interface FormattingPage extends LinkPage {
  toggleFormat(style: Style): boolean;
}

function elementFor(node: Node) {
  if (node instanceof Element) {
    return node;
  }
  return node.parentElement;
}

function selectedRange(editor: HTMLElement) {
  const selection = document.getSelection();
  if (selection?.rangeCount !== 1 || selection.isCollapsed) {
    return undefined;
  }
  const range = selection.getRangeAt(0);
  const block = elementFor(range.commonAncestorContainer)?.closest(
    "p,h1,h2,h3,h4,h5,h6",
  );
  if (!block || !editor.contains(block)) {
    return undefined;
  }
  for (const atom of block.querySelectorAll(
    "br,img,[contenteditable=false],[data-extension-inline]",
  )) {
    if (range.intersectsNode(atom)) {
      return undefined;
    }
  }
  const text = selectedText(block, range);
  if (text.length) {
    return { range, text };
  }
  return undefined;
}

// A range boundary can point to the end of the preceding unstyled node.
function selectedText(block: Element, range: Range) {
  const nodes = document.createTreeWalker(block, NodeFilter.SHOW_TEXT);
  const text: Element[] = [];
  for (let node = nodes.nextNode(); node; node = nodes.nextNode()) {
    const parent = node.parentElement;
    if (
      parent &&
      !parent.hasAttribute("data-inline-boundary") &&
      containsText(range, node)
    ) {
      text.push(parent);
    }
  }
  return text;
}

function containsText(range: Range, node: Node) {
  return (
    node instanceof Text &&
    node.length > 0 &&
    range.intersectsNode(node) &&
    (range.startContainer !== node || range.startOffset < node.length) &&
    (range.endContainer !== node || range.endOffset > 0)
  );
}

function pressedState(text: Element[], selector: string) {
  const matches = text.filter((element) => element.closest(selector));
  if (!matches.length) {
    return "false";
  }
  if (matches.length === text.length) {
    return "true";
  }
  return "mixed";
}

function viewport() {
  const view = window.visualViewport ?? {
    offsetLeft: 0,
    offsetTop: 0,
    width: innerWidth,
    height: innerHeight,
  };
  const left = view.offsetLeft;
  const right = left + view.width;
  const top = Math.max(
    view.offsetTop,
    document.querySelector("header")?.getBoundingClientRect().bottom ?? 0,
  );
  const bottom = view.offsetTop + view.height;
  return { left, right, top, bottom };
}
function place(bar: HTMLElement, range: Range) {
  const { left, right, top, bottom } = viewport();
  const box = range.getBoundingClientRect();
  if (
    box.bottom <= top ||
    box.top >= bottom ||
    box.left >= right ||
    box.right <= left
  ) {
    return false;
  }
  bar.removeAttribute("hidden");
  const gap = 8;
  const center = box.left + (box.width - bar.offsetWidth) / 2;
  const above = box.top - gap - bar.offsetHeight;
  const below = box.bottom + gap;
  const edge = bottom - bar.offsetHeight - gap;
  let position = above;
  if (above < top || (matchMedia("(pointer: coarse)").matches && below < edge)) {
    position = below;
  }
  Object.assign(bar.style, {
    left: Math.max(left + gap, Math.min(center, right - bar.offsetWidth - gap)) + "px",
    top: Math.max(top, Math.min(edge, position)) + "px",
  });
  return true;
}

function bindNavigation(bar: HTMLElement, current: () => FormattingPage | undefined) {
  const first = buttonById("format-bold");
  document.addEventListener("keydown", (event) => {
    if (!bar.hidden && event.altKey && event.key === "F10" && !event.isComposing) {
      event.preventDefault();
      first.focus({ preventScroll: true });
    }
  });
  bar.addEventListener("keydown", (event) => {
    if (event.key === "Escape") {
      event.preventDefault();
      current()?.resume();
      return;
    }
    if (event.key === "ArrowLeft" || event.key === "ArrowRight") {
      event.preventDefault();
      const buttons = [...bar.querySelectorAll<HTMLButtonElement>("button:enabled")];
      let step = 1;
      if (event.key === "ArrowLeft") {
        step = -1;
      }
      const index = buttons.findIndex((button) => button === document.activeElement);
      buttons[(index + buttons.length + step) % buttons.length].focus({
        preventScroll: true,
      });
    }
  });
}

export function setupFormatting(current: () => FormattingPage | undefined) {
  const bar = elementById("format-bar");
  const refreshLink = setupWebLinks({ current, select: selectedRange, place });
  const tools = actions.map((action) => ({
    ...action,
    button: buttonById("format-" + action.style),
  }));
  let composing = false;
  let selecting = false;
  let frame = 0;
  const hide = () => {
    cancelAnimationFrame(frame);
    bar.hidden = true;
  };
  const refresh = () => {
    if (bar.contains(document.activeElement)) {
      return;
    }
    const page = current();
    if (!page || document.activeElement !== page.element || composing || selecting) {
      hide();
      return;
    }
    const target = selectedRange(page.element);
    if (!target || !place(bar, target.range)) {
      hide();
      return;
    }
    refreshLink(target);
    for (const { button, selector } of tools) {
      button.setAttribute("aria-pressed", pressedState(target.text, selector));
    }
  };
  const redraw = () => {
    cancelAnimationFrame(frame);
    frame = requestAnimationFrame(refresh);
  };
  for (const { button, style } of tools) {
    button.addEventListener("click", () => {
      const page = current();
      if (bar.contains(document.activeElement)) {
        page?.resume();
      }
      page?.toggleFormat(style);
      redraw();
    });
  }
  bindNavigation(bar, current);
  document.addEventListener("compositionstart", () => {
    composing = true;
    hide();
  });
  document.addEventListener("compositionend", () => {
    composing = false;
    redraw();
  });
  document.addEventListener(
    "pointerdown",
    (event) => {
      if (event.target instanceof Node && bar.contains(event.target)) {
        event.preventDefault();
        return;
      }
      selecting = true;
      hide();
    },
    true,
  );
  const release = () => {
    selecting = false;
    redraw();
  };
  document.addEventListener("pointerup", release, true);
  document.addEventListener("pointercancel", release, true);
  document.addEventListener("selectionchange", redraw);
  document.addEventListener("focusin", redraw);
  document.addEventListener("focusout", redraw);
  window.addEventListener("blur", () => {
    selecting = false;
    hide();
  });
  window.addEventListener("focus", redraw);
  window.addEventListener("resize", redraw);
  window.addEventListener("scroll", redraw, true);
  window.visualViewport?.addEventListener("resize", redraw);
  window.visualViewport?.addEventListener("scroll", redraw);
}
