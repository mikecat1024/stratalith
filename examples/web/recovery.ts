import { buttonById, elementById } from "./elements.js";
import { local } from "./language.js";
import { type KeepCopy, setupRemoved } from "./removed-drafts.js";
import type { HistoryPage } from "./history.js";

interface Actions {
  current(): string | undefined;
  open(id: string): void;
  keep: KeepCopy;
  retry(this: void): void;
  download(this: void): void;
  resume(): void;
}

const messages = {
  full: () =>
    local(
      "Storage is full. Free up space or download this note before closing the tab.",
      "空き容量が足りません。タブを閉じる前に、容量を空けて再保存するか、ノートを書き出してください。",
    ),
  failed: () =>
    local(
      "Couldn’t save the latest edits. Retry or download this note before closing the tab.",
      "変更を保存できません。タブを閉じる前に、再保存するか、ノートを書き出してください。",
    ),
  unavailable: () =>
    local(
      "Can’t access saved notes. Changes here will be lost when you close the tab.",
      "保存先を開けません。このままタブを閉じると、ここで書いた内容は失われます。",
    ),
};

type Problem = keyof typeof messages;
function warn(event: BeforeUnloadEvent) {
  event.preventDefault();
}

export function setupRecovery(actions: Actions) {
  const panel = elementById("save-warning");
  const message = elementById("save-problem");
  const download = buttonById("recover-export");
  const retry = buttonById("retry-save");
  const open = buttonById("unsaved-open");
  const dirty = new Set<string>();
  const pending = new Set<string>();
  const problems = new Map<string, Problem>();
  const release = () => {
    if (!dirty.size && !removed.has()) {
      window.removeEventListener("beforeunload", warn);
    }
  };
  const removed = setupRemoved(actions.keep, () => {
    release();
    render();
    actions.resume();
  });
  const describe = (text: string) => {
    if (message.textContent !== text) {
      message.textContent = text;
    }
  };
  const next = () =>
    [...dirty].find((id) => id !== actions.current() && problems.has(id));
  const render = () => {
    const id = actions.current();
    const problem = id && problems.get(id);
    if (problem) {
      describe(messages[problem]());
      download.hidden = false;
      retry.hidden = problem === "unavailable";
      retry.disabled = pending.has(id);
      open.hidden = true;
    } else if (removed.has() || next()) {
      if (removed.has()) {
        describe(
          local(
            "A note was removed. This tab still has your unsaved changes.",
            "ノートが削除されました。未保存の原稿をこのタブに残しています。",
          ),
        );
      } else {
        describe(
          local(
            "Another note has unsaved changes.",
            "ほかのノートに未保存の変更があります。",
          ),
        );
      }
      download.hidden = true;
      retry.hidden = true;
      open.hidden = false;
    } else {
      panel.hidden = true;
      return;
    }
    panel.hidden = false;
  };

  open.addEventListener("click", () => {
    if (removed.has()) {
      removed.open();
      return;
    }
    const id = next();
    if (id) {
      actions.open(id);
    }
  });
  retry.addEventListener("click", actions.retry);
  download.addEventListener("click", actions.download);
  const saving = (id: string) => {
    if (!dirty.size) {
      window.addEventListener("beforeunload", warn);
    }
    dirty.add(id);
    pending.add(id);
    if (problems.has(id) && id === actions.current()) {
      retry.disabled = true;
    }
  };
  return {
    render,
    saving,
    hasRemoved: removed.has,
    preserve(
      id: string,
      page: HistoryPage & { element: HTMLElement },
      name: () => string,
    ) {
      if (dirty.has(id) && !page.shared) {
        removed.add(page, name(), page.element.innerText);
        render();
      }
    },
    problem(id: string, problem: Problem, modified: boolean) {
      if (modified) {
        saving(id);
      }
      problems.set(id, problem);
      pending.delete(id);
      render();
    },
    clear(id: string) {
      pending.delete(id);
      if (dirty.delete(id)) {
        release();
      }
      if (problems.delete(id)) {
        render();
      }
    },
  };
}
