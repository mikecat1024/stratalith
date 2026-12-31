import type { BlockReplacement, MarkdownNode } from "../../browser/src/index.js";

export type Change = Pick<BlockReplacement, "saved" | "current">;
type Match = { saved: number; current: number; previous?: Match };

function insertionPoint(ends: Match[], position: number) {
  let left = 0;
  let right = ends.length;
  while (left < right) {
    const middle = Math.floor((left + right) / 2);
    if (ends[middle].current < position) {
      left = middle + 1;
    } else {
      right = middle;
    }
  }
  return left;
}

// Build a longest ordered set of matching blocks without a document-sized
// matrix. Limit repeated matches so a page of blank lines remains cheap.
function matchingBlocks(saved: string[], current: string[]) {
  const positions = new Map<string, number[]>();
  for (const [index, key] of current.entries()) {
    const matches = positions.get(key);
    if (matches) {
      matches.push(index);
    } else {
      positions.set(key, [index]);
    }
  }
  const ends: Match[] = [];
  for (const [index, key] of saved.entries()) {
    const matches = positions.get(key);
    if (!matches || matches.length > 32) {
      continue;
    }
    for (let at = matches.length - 1; at >= 0; at--) {
      const position = matches[at];
      const left = insertionPoint(ends, position);
      ends[left] = { saved: index, current: position, previous: ends[left - 1] };
    }
  }
  const pairs = ends.slice();
  let next = pairs.length;
  for (let match = ends.at(-1); match; match = match.previous) {
    pairs[--next] = match;
  }
  return pairs;
}

function differingRange(saved: string[], current: string[]): Change {
  let start = 0;
  let oldEnd = saved.length;
  let newEnd = current.length;
  while (start < oldEnd && saved[start] === current[start]) {
    start++;
  }
  while (
    oldEnd > start &&
    newEnd > start &&
    saved[oldEnd - 1] === current[newEnd - 1]
  ) {
    oldEnd--;
    newEnd--;
  }
  return { saved: { start, end: oldEnd }, current: { start, end: newEnd } };
}

function changes(saved: string[], current: string[]) {
  const range = differingRange(saved, current);
  const start = range.saved.start;
  const before = saved.slice(start, range.saved.end);
  const after = current.slice(start, range.current.end);
  const matches = matchingBlocks(before, after);
  matches.push({ saved: before.length, current: after.length });
  const result: Change[] = [];
  let oldStart = start;
  let newStart = start;
  for (const match of matches) {
    const oldEnd = start + match.saved;
    const newEnd = start + match.current;
    if (oldStart < oldEnd || newStart < newEnd) {
      result.push({
        saved: { start: oldStart, end: oldEnd },
        current: { start: newStart, end: newEnd },
      });
    }
    oldStart = oldEnd + 1;
    newStart = newEnd + 1;
  }
  return result;
}

function blockKey(node: MarkdownNode) {
  return JSON.stringify(node);
}

export function blockChanges(saved: MarkdownNode[], current: MarkdownNode[]) {
  const oldKeys = saved.map(blockKey);
  const newKeys = current.map(blockKey);
  const result: Change[] = [];
  for (const change of changes(oldKeys, newKeys)) {
    const oldSize = change.saved.end - change.saved.start;
    const newSize = change.current.end - change.current.start;
    if (oldSize !== newSize && oldSize && newSize) {
      result.push(change);
      continue;
    }
    // Adjacent rewrites, insertions and removals can be restored separately.
    for (let index = 0; index < Math.max(oldSize, newSize); index++) {
      if (
        oldSize === newSize &&
        oldKeys[change.saved.start + index] === newKeys[change.current.start + index]
      ) {
        continue;
      }
      const split = ({ start, end }: Change["saved"]) => ({
        start: Math.min(end, start + index),
        end: Math.min(end, start + index + 1),
      });
      result.push({ saved: split(change.saved), current: split(change.current) });
    }
  }
  return result;
}

const graphemes = new Intl.Segmenter(undefined, { granularity: "grapheme" });

function characters(text: string) {
  return Array.from(graphemes.segment(text), (part) => part.segment);
}

export function highlightText(saved: string, current: string) {
  const before = characters(saved);
  const after = characters(current);
  const parts: Change[] = [];
  if (before.length + after.length > 8000) {
    parts.push(differingRange(before, after));
  } else {
    for (const part of changes(before, after)) {
      const last = parts.at(-1);
      // A single matching letter inside a rewritten word breaks up the highlight.
      if (last && part.saved.start - last.saved.end === 1) {
        last.saved.end = part.saved.end;
        last.current.end = part.current.end;
      } else {
        parts.push(part);
      }
    }
  }
  const highlight = (key: keyof Change, units: string[]) => {
    const fragment = document.createDocumentFragment();
    let cursor = 0;
    for (const change of parts) {
      const { start, end } = change[key];
      fragment.append(units.slice(cursor, start).join(""));
      if (start < end) {
        const mark = document.createElement("mark");
        mark.textContent = units.slice(start, end).join("");
        fragment.append(mark);
      }
      cursor = end;
    }
    fragment.append(units.slice(cursor).join(""));
    return fragment;
  };
  return { saved: highlight("saved", before), current: highlight("current", after) };
}
