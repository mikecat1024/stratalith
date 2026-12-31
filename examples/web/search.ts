import { ui } from "./language.js";
import { elementById } from "./elements.js";
import type { Hit, Query, Results } from "./search-worker.js";

const list = elementById("notes");
const empty = elementById("empty");
const status = elementById("search-status");
const visible = ".note-row:not([hidden]) button:first-child";

function excerpt({ before, word, after }: Hit) {
  const summary = document.createElement("small");
  summary.className = "excerpt";
  const match = document.createElement("mark");
  match.textContent = word;
  summary.append(before, match, after);
  return summary;
}

function term(value: string) {
  return value.normalize("NFKC").trim().replace(/\s+/gu, " ").toLowerCase();
}

function titleMatches(value: string) {
  const remaining = new Map<string, HTMLElement>();
  const rows = list.querySelectorAll<HTMLElement>(".note-row");
  for (const row of rows) {
    row.querySelector(".excerpt")?.remove();
    delete row.dataset.block;
    const label = row.querySelector<HTMLElement>(".note-name");
    row.hidden = !term(label?.textContent ?? "").includes(value);
    if (row.hidden && row.dataset.draft) {
      remaining.set(row.dataset.draft, row);
    }
  }
  return remaining;
}

function updateMessage(pending: boolean, incomplete = false) {
  const count = list.querySelectorAll(visible).length;
  const total = list.childElementCount;
  const badge = elementById("note-count");
  badge.textContent = String(total);
  if (count !== total && !pending) {
    badge.textContent = count + " / " + total;
  }
  empty.hidden = pending || incomplete || !!list.querySelector(visible);
  status.hidden = !pending && !incomplete;
  if (incomplete) {
    status.textContent = ui("Some notes couldn’t be searched.");
  } else if (pending) {
    status.textContent = ui("Searching text…");
  }
  list.setAttribute("aria-busy", String(pending));
}

function navigation(input: HTMLInputElement) {
  list.addEventListener("keydown", (event) => {
    if (event.isComposing || !(event.target instanceof HTMLButtonElement)) {
      return;
    }
    if (event.key === "Escape" && input.value) {
      event.stopPropagation();
      input.focus();
      input.select();
      return;
    }
    const move = { ArrowUp: -1, ArrowDown: 1 }[event.key];
    if (!move) {
      return;
    }
    const buttons = Array.from(list.querySelectorAll<HTMLButtonElement>(visible));
    const current = buttons.indexOf(event.target);
    if (current < 0) {
      return;
    }
    event.preventDefault();
    (buttons[current + move] ?? input).focus();
  });
}

export function bindSearch(input: HTMLInputElement) {
  let worker: Worker | undefined;
  let generation = 0;
  let timer = 0;
  let release = 0;
  let pending = false;
  let waiting = false;
  let remaining = new Map<string, HTMLElement>();

  const stop = () => {
    worker?.terminate();
    worker = undefined;
  };
  const receive = ({ generation: request, hits, incomplete }: Results) => {
    if (request !== generation) {
      return;
    }
    pending = false;
    for (const hit of hits) {
      const row = remaining.get(hit.id);
      if (!row) {
        continue;
      }
      row.hidden = false;
      row.dataset.block = String(hit.block);
      row.querySelector(".note-text")?.append(excerpt(hit));
    }
    updateMessage(false, incomplete);
    if (waiting && input === document.activeElement) {
      list.querySelector<HTMLButtonElement>(visible)?.click();
    }
    waiting = false;
    window.clearTimeout(release);
    release = window.setTimeout(stop, 30000);
  };
  const request = (query: Query) => {
    try {
      if (!worker) {
        worker = new Worker(new URL("./search-worker.js", import.meta.url), {
          type: "module",
        });
        worker.addEventListener("message", (event: MessageEvent<Results>) =>
          receive(event.data),
        );
        worker.addEventListener("error", () => {
          stop();
          receive({ generation, hits: [], incomplete: true });
        });
      }
      worker.postMessage(query, []);
    } catch {
      receive({ generation, hits: [], incomplete: true });
    }
  };
  const filter = () => {
    generation++;
    window.clearTimeout(timer);
    window.clearTimeout(release);
    waiting = false;
    const value = term(input.value);
    remaining = titleMatches(value);
    pending = remaining.size > 0 && !!value;
    updateMessage(pending);
    if (pending) {
      timer = window.setTimeout(
        () => request({ generation, term: value, ids: [...remaining.keys()] }),
        95,
      );
    } else {
      stop();
    }
  };
  navigation(input);
  input.addEventListener("input", filter);
  input.addEventListener("keydown", (event) => {
    if (event.isComposing) {
      return;
    }
    const button = list.querySelector<HTMLButtonElement>(visible);
    if (event.key === "ArrowDown" && button) {
      event.preventDefault();
      button.focus();
    } else if (event.key === "Enter" && input.value.trim()) {
      event.preventDefault();
      waiting = !button && pending;
      button?.click();
    }
  });
  window.addEventListener("pagehide", stop);
  return filter;
}

export function revealResult(editor: HTMLElement, block: number) {
  const target = editor.children[block];
  if (!target) {
    return;
  }
  const first = target.querySelector("p,h1,h2,h3,pre") ?? target;
  document.getSelection()?.collapse(first, 0);
  target.scrollIntoView({ block: "center" });
  target.setAttribute("data-found", "");
  window.setTimeout(() => target.removeAttribute("data-found"), 2000);
}
