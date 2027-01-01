import { elementById } from "./elements.js";
import { japanese } from "./japanese.js";

const languageKey = "stratalith-language";

function preference() {
  try {
    const chosen = localStorage.getItem(languageKey);
    if (chosen === "ja" || chosen === "en") {
      return chosen;
    }
  } catch {
    // Language detection also works with site storage disabled.
  }
  return "auto";
}

const initial = preference();
export const isJapanese =
  initial === "ja" || (initial === "auto" && navigator.language.startsWith("ja"));

export function ui(english: string) {
  if (isJapanese) {
    return japanese.get(english) ?? english;
  }
  return english;
}
export function local(english: string, japaneseText: string) {
  if (isJapanese) {
    return japaneseText;
  }
  return english;
}

export function issue(error: unknown) {
  if (error instanceof Error) {
    return ui(error.message);
  }
  return ui(String(error));
}

// This runs once, before the first document and all user labels are mounted.
function translateInterface() {
  const walker = document.createTreeWalker(document.body, NodeFilter.SHOW_TEXT);
  let item = walker.nextNode();
  while (item) {
    const value = item.textContent ?? "";
    const key = value.trim();
    const translation = japanese.get(key);
    if (translation) {
      item.textContent = value.replace(key, translation);
    }
    item = walker.nextNode();
  }
  for (const target of document.querySelectorAll(
    "[title],[aria-label],[data-placeholder],[placeholder]",
  )) {
    for (const key of ["title", "aria-label", "data-placeholder", "placeholder"]) {
      const value = target.getAttribute(key);
      if (value) {
        target.setAttribute(key, ui(value));
      }
    }
  }
  elementById("guide-start").innerHTML =
    "<b>新規ノート</b>で白紙のページを開きます。先頭にタイトルを入力し、<kbd>Enter</kbd> で本文を書き始めます。空の行で <kbd>/</kbd> を押すとリストや表も選べます。";
  elementById("guide-preserve").innerHTML =
    "<b>変更履歴</b>から<b>版を保存</b>を選びます。あとで段落をひとつだけ戻したり、初稿を別のノートとして開いたりできます。";
  elementById("delete-heading").replaceChildren(
    "「",
    elementById("delete-title"),
    "」を削除しますか？",
  );
  elementById("purge-heading").replaceChildren(
    "「",
    elementById("purge-name"),
    "」を完全に削除しますか？",
  );
}

export function setLanguage(canReload: () => boolean) {
  const choice = elementById("ui-language");
  if (!(choice instanceof HTMLSelectElement)) {
    throw new Error("Missing language menu");
  }
  docLanguage();
  choice.value = initial;
  const notice = elementById("display-error");
  choice.addEventListener("change", () => {
    if (!canReload()) {
      choice.value = initial;
      notice.hidden = false;
      notice.textContent = local(
        "Wait for your changes to be saved before changing languages.",
        "変更が保存されてから言語を切り替えてください。",
      );
      return;
    }
    try {
      localStorage.setItem(languageKey, choice.value);
      location.reload();
    } catch {
      choice.value = initial;
      notice.hidden = false;
      notice.textContent = ui("This browser could not save your preferences.");
    }
  });
}

function docLanguage() {
  if (isJapanese) {
    document.documentElement.lang = "ja";
    translateInterface();
  }
}

const commands = new Map([
  ["見出し1", "Heading 1"],
  ["見出し2", "Heading 2"],
  ["見出し3", "Heading 3"],
  ["見出し4", "Heading 4"],
  ["見出し5", "Heading 5"],
  ["見出し6", "Heading 6"],
  ["箇条書き", "Bullet list"],
  ["番号付きリスト", "Numbered list"],
  ["引用", "Quote"],
  ["コードブロック", "Code block"],
  ["水平線", "Divider"],
  ["チェックリスト", "Checklist"],
  ["表", "Table"],
  ["数式", "Math"],
  ["Mermaid 図", "Mermaid diagram"],
]);

export function controlLabel(label: string) {
  if (isJapanese) {
    return ui(label);
  }
  return commands.get(label) ?? label;
}
