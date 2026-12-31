import { type MarkdownNode, loadMarkdown } from "../../browser/src/wasm.js";
import { draftReader } from "./draft.js";

export interface Query {
  generation: number;
  ids: string[];
  term: string;
}
export interface Hit {
  id: string;
  block: number;
  before: string;
  word: string;
  after: string;
}
export interface Results {
  generation: number;
  hits: Hit[];
  incomplete: boolean;
}

function text(node: MarkdownNode): string {
  if ("value" in node) {
    return node.value;
  }
  if (node.kind === "extensionInline") {
    return node.data;
  }
  if (node.kind === "softBreak" || node.kind === "hardBreak") {
    return " ";
  }
  let separator = " ";
  if (
    ["paragraph", "heading", "emphasis", "strong", "link", "image"].includes(node.kind)
  ) {
    separator = "";
  }
  return node.children.map(text).join(separator);
}

type Body = { revision: number; lines: string[]; size: number };
const cache = new Map<string, Body>();
let total = 0;

function remember(id: string, body: Body) {
  total -= cache.get(id)?.size ?? 0;
  cache.delete(id);
  cache.set(id, body);
  total += body.size;
  // Keep no second persistent copy. Oversized documents can still be searched.
  for (const [key, entry] of cache) {
    if (total <= 4_000_000 && cache.size <= 1000) {
      break;
    }
    total -= entry.size;
    cache.delete(key);
  }
}

function find(id: string, lines: string[], term: string): Hit | undefined {
  for (const [block, line] of lines.entries()) {
    const index = line.toLowerCase().indexOf(term);
    if (index < 0) {
      continue;
    }
    const end = index + term.length;
    let before = line.slice(Math.max(0, index - 16), index);
    let after = line.slice(end, end + 45);
    if (index > 16) {
      before = "…" + before.replace(/^[\udc00-\udfff]/u, "");
    }
    if (end + 45 < line.length) {
      after = after.replace(/[\ud800-\udbff]$/u, "") + "…";
    }
    return { id, block, before, word: line.slice(index, end), after };
  }
  return undefined;
}

const ready = loadMarkdown(new URL("../../stratalith.wasm", import.meta.url));
let newest = 0;

async function lookup(
  reader: Awaited<ReturnType<typeof draftReader>>,
  id: string,
  term: string,
) {
  let body = cache.get(id);
  const result = await reader.readNote(id, await ready, body?.revision);
  if (result) {
    const lines = result.nodes.map((node) =>
      text(node).normalize("NFKC").replace(/\s+/gu, " ").trim(),
    );
    body = {
      revision: result.revision,
      lines,
      size: lines.reduce((size, line) => size + line.length, 0),
    };
    remember(id, body);
  }
  return find(id, body?.lines ?? [], term);
}

function addMatch(hits: Hit[], hit?: Hit) {
  if (hit) {
    hits.push(hit);
  }
}
async function search({ generation, ids, term }: Query) {
  const reader = await draftReader();
  const hits: Hit[] = [];
  let incomplete = false;
  try {
    for (const id of ids) {
      if (generation !== newest) {
        return;
      }
      try {
        addMatch(hits, await lookup(reader, id, term));
      } catch {
        incomplete = true;
      }
    }
    postMessage({ generation, hits, incomplete } satisfies Results);
  } finally {
    reader.close();
  }
}

// Serialize reads through one scratch editor. Skip obsolete keystrokes.
let queued = Promise.resolve();
addEventListener("message", (event: MessageEvent<Query>) => {
  const request = event.data;
  newest = request.generation;
  queued = queued
    .then(async () => {
      if (request.generation === newest) {
        await search(request);
      }
    })
    .catch(() => {
      postMessage({
        generation: request.generation,
        hits: [],
        incomplete: true,
      } satisfies Results);
    });
});
