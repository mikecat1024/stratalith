import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';

const bytes = await readFile('target/wasm32-unknown-unknown/wasm-release/stratalith_wasm.wasm');
const patches = [];
const { instance } = await WebAssembly.instantiate(bytes, { host: {
  update(start, end, ptr, len, anchor, focus) {
    patches.push([start, end, read(ptr, len).toString(), anchor, focus]);
  },
}});
const wasm = instance.exports;
const read = (ptr, len) => Buffer.from(wasm.memory.buffer, ptr >>> 0, len);
function input(prepare, data) {
  const bytes = Buffer.from(data);
  const ptr = prepare(bytes.length);
  assert.notEqual(ptr, 0);
  bytes.copy(read(ptr, bytes.length));
}

const rejectedLengths = [0x80000000, 0xffffffff];
if (process.argv.includes('--limited-memory')) {
  // 256 pages cap this module at 16 MiB. A 32 MiB slice fits isize but
  // cannot be reserved, so this also exercises the allocator error path.
  assert.ok(process.execArgv.includes('--wasm-max-mem-pages=256'));
  rejectedLengths.push(32 * 1024 * 1024);
}

// The old text must never be inserted after a failed resize.
for (const length of rejectedLengths) {
  input(wasm.prepare_input, 'stale');
  assert.equal(wasm.prepare_input(length), 0);
  assert.equal(wasm.execute(0, 0, 0, 1), 0);
  assert.equal(patches.length, 0);
}
input(wasm.prepare_input, 'あ😀b');
assert.equal(wasm.execute(0, 0, 0, 1), 1);
assert.equal(wasm.execute(2, 2, 2, 2), 0); // Inside the surrogate pair
assert.equal(wasm.execute(3, 3, 3, 3), 1);
assert.equal(wasm.execute(1, 4, 4, 4), 1);
assert.equal(wasm.execute(2, 1, 3, 5), 1);
assert.deepEqual(patches, [
  [0, 0, 'あ😀b', 4, 4],
  [3, 3, '\n', 4, 4],
  [3, 4, '', 3, 3],
  [1, 3, '', 1, 1],
]);

const output = () => read(wasm.markdown_output_pointer(), wasm.markdown_output_length());
function parse(source) {
  input(wasm.prepare_markdown_input, source);
  assert.equal(wasm.convert_markdown(0), 1);
  return Buffer.from(output());
}
assert.deepEqual(parse('a_b_c'), parse('a\\_b\\_c'));
assert.notDeepEqual(parse('a*b*c'), parse('a\\*b\\*c'));
assert.deepEqual(parse('a**b*c'), parse('a\\*\\*b\\*c'));

if (process.argv.includes('--commonmark')) {
  const chunks = [];
  for await (const chunk of process.stdin) chunks.push(chunk);
  const corpus = Buffer.concat(chunks);
  let cursor = 0;
  function field() {
    const len = corpus.readUInt32LE(cursor);
    cursor += 4;
    assert.ok(cursor + len <= corpus.length);
    const value = corpus.subarray(cursor, cursor + len);
    cursor += len;
    return value;
  }
  let count = 0;
  while (cursor < corpus.length) {
    const source = field();
    const expected = field();
    const canonical = field();
    const label = 'CommonMark example ' + ++count;
    const tree = parse(source);
    assert.deepEqual(tree, expected, label);
    input(wasm.prepare_markdown_input, tree);
    assert.equal(wasm.convert_markdown(1), 1, label);
    assert.deepEqual(output(), canonical, label);
    assert.deepEqual(parse(canonical), tree, label);
  }
  assert.equal(count, 652);
}

// Same leading UTF-8 bytes, same trailing continuation bytes, and combining marks.
let text = 'あb';
for (const next of ['あ😀b', 'あ😁b', 'あ🈁b', 'あ\u0301b', '𐀀\n𝄞', '𐀁\n𝄞', '']) {
  input(wasm.prepare_input, next);
  assert.equal(wasm.execute(next.length ? 0 : 2, 0, text.length, 10), 1);
  const [start, end, replacement] = patches.at(-1);
  assert.equal(text.slice(0, start) + replacement + text.slice(end), next);
  assert.equal(wasm.select(next.length + 1, next.length + 1), 0);
  for (let i = 0; i <= next.length; i++) {
    const inside = i < next.length && (next.charCodeAt(i) & 0xfc00) === 0xdc00;
    assert.equal(wasm.select(i, i), inside ? 0 : 1);
  }
  text = next;
}

const encoded = parse('😀 **見出し**');
for (let n = 0; n < encoded.length; n++) {
  input(wasm.prepare_markdown_input, encoded.subarray(0, n));
  assert.equal(wasm.convert_markdown(1), 0, 'truncated tree at byte ' + n);
}
input(wasm.prepare_markdown_input, Buffer.concat([encoded, Buffer.of(0)]));
assert.equal(wasm.convert_markdown(1), 0, 'unexpected trailing byte');
input(wasm.prepare_markdown_input, encoded);
assert.equal(wasm.convert_markdown(1), 1, 'valid input after invalid trees');

function draft(selection, tree) {
  const header = Buffer.alloc(20);
  selection.forEach((value, i) => header.writeUInt32LE(value, i * 4));
  return Buffer.concat([header, tree]);
}
function restore(bytes) {
  input(wasm.prepare_markdown_input, bytes);
  return wasm.restore_rich_text();
}
function state() {
  assert.equal(wasm.rich_text_state(), 1);
  return Buffer.from(output());
}

// Match the native first patch across the 1024-scalar boundary. The caret
// counts the combining mark separately and the supplementary scalar once.
{
  const empty = draft([0, 0, 0, 0, 0], Buffer.of(1, 0, 0, 0, 0, 0, 0, 0, 0));
  const body = Buffer.from('あ'.repeat(1023) + '猫🌱e\u0301');
  const length = Buffer.alloc(4);
  length.writeUInt32LE(body.length);
  const filled = draft([0, 1027, 0, 1027, 3], Buffer.concat([
    Buffer.of(1, 0, 0, 0, 0, 1, 0, 0, 0, 9), length, body, Buffer.alloc(4),
  ]));
  assert.deepEqual(state(), empty);
  input(wasm.prepare_markdown_input, body);
  for (const [command, expected] of [[0, filled], [4, empty], [5, filled]]) {
    assert.equal(wasm.edit_rich_text(command, 0, 0, 0, 0, 0), 1);
    // Sync builds append the log offset and operation count to the snapshot.
    assert.deepEqual(wasm.document_operation ? output().subarray(0, -8) : output(), expected);
    assert.deepEqual(state(), expected);
  }
}

// Two empty paragraphs, an empty H2 and a text paragraph. Construct the
// snapshot directly so the test covers states outside Markdown round trips.
function literalDraft(text) {
  const length = Buffer.alloc(4);
  length.writeUInt32LE(text.length);
  return draft([3, 1, 0, 0, 2], Buffer.concat([
    Buffer.of(4, 0, 0, 0,
      0, 0, 0, 0, 0,
      0, 0, 0, 0, 0,
      7, 1, 0, 0, 0, 0,
      0, 1, 0, 0, 0,
      9),
    length, text, Buffer.alloc(4),
  ]));
}
for (const index of [0, 7, 8, 15, 16, 31, 32, 63, 64]) {
  const prefix = Buffer.alloc(index, 0x61);
  const suffix = Buffer.alloc(32, 0x7a);
  const valid = literalDraft(Buffer.concat([prefix, Buffer.from('🌱猫\0'), suffix]));
  assert.equal(restore(valid), 1);
  assert.deepEqual(state(), valid);
  for (const malformed of [[0x80], [0xc0, 0x80], [0xed, 0xa0, 0x80], [0xf4, 0x90, 0x80, 0x80]]) {
    const bad = literalDraft(Buffer.concat([prefix, Buffer.from(malformed), suffix]));
    assert.equal(restore(bad), 0);
    assert.deepEqual(state(), valid);
  }
}

// Match the native cross-block draft regression. Replacement merges four
// blocks. Undo must recover the empty blocks and the backward selection.
{
  const start = literalDraft(Buffer.from('猫🌱'));
  const replacement = draft([0, 1, 0, 1, 3], Buffer.concat([
    Buffer.of(1, 0, 0, 0, 0, 1, 0, 0, 0, 9, 8, 0, 0, 0),
    Buffer.from('👋🌱'), Buffer.alloc(4),
  ]));
  assert.equal(restore(start), 1);
  input(wasm.prepare_markdown_input, '👋');
  assert.equal(wasm.edit_rich_text(0, 3, 1, 0, 0, 2), 1);
  assert.deepEqual(state(), replacement);
  for (let i = 0; i < 2; i++) {
    assert.equal(wasm.edit_rich_text(4), 1);
    assert.deepEqual(state(), start);
    assert.equal(wasm.edit_rich_text(5), 1);
    assert.deepEqual(state(), replacement);
  }
}

// Pair each inline with every neighbor. The first paragraph is inside a
// quote. The other endpoint sits in a separate, childless paragraph.
{
  const word = n => {
    const b = Buffer.alloc(4);
    b.writeUInt32LE(n);
    return b;
  };
  const string = value => value === null ? word(0xffffffff)
    : Buffer.concat([word(Buffer.byteLength(value)), Buffer.from(value)]);
  const record = (tag, fields = [], children = []) => Buffer.concat([
    Buffer.of(tag), ...fields.map(string), word(children.length), ...children,
  ]);
  const inlines = [
    [record(9, ['']), 0], [record(9, ['a']), 1], [record(9, ['🌱e\u0301']), 3],
    [record(10, ['']), 0], [record(10, ['猫']), 1],
    [record(11), 1], [record(12), 1], [record(13, ['<q>']), 1],
    [record(14), 0], [record(15, [], [record(9, ['🌱'])]), 1],
    [record(16, ['url', ''], [record(9, ['z'])]), 1],
    [record(17, ['img', null], [record(9, ['alt'])]), 1],
  ];
  for (const [left, a] of inlines) {
    for (const [right, b] of inlines) {
      const paragraph = record(0, [], [left, right]);
      const tree = Buffer.concat([word(2), record(1, [], [paragraph]), record(0)]);
      for (let offset = 0; offset <= a + b; offset++) {
        for (let flags = 0; flags < 4; flags++) {
          for (const span of [[1, offset, 2, 0, flags], [2, 0, 1, offset, flags]]) {
            const saved = draft(span, tree);
            assert.equal(restore(saved), 1);
            assert.deepEqual(state(), saved);
          }
        }
      }
      // A hidden image description must not extend the available offsets.
      const before = state();
      for (const invalid of [[1, a + b + 1, 2, 0, 1], [2, 0, 1, 0xffffffff, 2]]) {
        assert.equal(restore(draft(invalid, tree)), 0);
        assert.deepEqual(state(), before);
      }
    }
  }

  // The cursor walk also crosses deeply nested inline containers.
  const strong = Buffer.alloc(2048 * 5, Buffer.of(14, 1, 0, 0, 0));
  const inline = Buffer.concat([strong, record(9, ['🌱w'])]);
  const nested = draft([0, 2, 0, 1, 2], Buffer.concat([word(1), record(0, [], [inline])]));
  assert.equal(restore(nested), 1);
  assert.deepEqual(state(), nested);
}

const backwards = [0, 2, 0, 1, 1];
const original = draft(backwards, parse('猫🌱x'));
assert.equal(restore(original), 1);
input(wasm.prepare_markdown_input, '😀');
assert.equal(wasm.edit_rich_text(0, 0, 2, 0, 1, 4), 0);
assert.deepEqual(state(), original);
input(wasm.prepare_markdown_input, '😀');
assert.equal(wasm.edit_rich_text(0, ...backwards, 0, 0, 0, 0, 0, 0), 1);
const edited = state();
assert.deepEqual(edited.subarray(20), parse('猫😀x'));

// A rejected input must not let restore reuse the previous valid draft.
for (const length of rejectedLengths) {
  input(wasm.prepare_markdown_input, original);
  assert.equal(wasm.prepare_markdown_input(length), 0);
  assert.equal(wasm.restore_rich_text(), 0);
  assert.equal(wasm.convert_markdown(0), 0);
  assert.match(output().toString(), /Failed to reserve Markdown input buffer/);
  assert.equal(wasm.edit_rich_text(4), 0);
  input(wasm.prepare_markdown_input, '');
  assert.deepEqual(state(), edited);
}
const other = parse('**別の文書**');
for (const damaged of [
  original.subarray(0, 19),
  original.subarray(0, -1),
  Buffer.concat([original, Buffer.of(0)]),
  draft([0, 0, 0, 0, 4], other),
  draft([0, 0, 0, 99, 0], other),
]) {
  assert.equal(restore(damaged), 0);
  assert.deepEqual(state(), edited);
}
assert.equal(wasm.edit_rich_text(4), 1); // Undo restores the directional selection too.
assert.deepEqual(state(), original);
assert.equal(restore(original.subarray(0, -1)), 0);
assert.equal(wasm.edit_rich_text(5), 1);
assert.deepEqual(state(), edited);

// Each quote is the sole child at its level. Only the innermost paragraph uses Markdown.
const depth = 2048;
const quotes = Buffer.alloc(depth * 5, Buffer.of(1, 0, 0, 0, 1));
const deep = draft([depth, 2, depth, 1, 2], Buffer.concat([quotes, parse('a🌱b')]));
assert.equal(restore(deep), 1);
assert.deepEqual(state(), deep);
// Markdown rejects this depth after range extraction. The editor keeps the draft.
for (const clipboard of [0, 1]) {
  assert.equal(wasm.selected_markdown(depth, 2, depth, 1, 2, clipboard), 0);
  assert.match(output().toString(), /Markdown nesting exceeds/);
  assert.deepEqual(state(), deep);
}

if (process.argv.includes('--limited-memory')) {
  // Exercise the same host adapter as the browser with a real failed
  // reservation. It must check the null pointer before writing to memory.
  const { loadMarkdown, EditCommand } = await import('../packages/browser/src/markdown.ts');
  const editor = await loadMarkdown('data:application/wasm;base64,' + bytes.toString('base64'));
  const initial = editor.current();
  editor.edit(EditCommand.InsertText, initial.selection, '猫🌱');
  const saved = editor.current();
  assert.throws(() => editor.restoreDraft(new Uint8Array(32 * 1024 * 1024)), {
    name: 'RangeError', message: 'Could not allocate the WASM input buffer',
  });
  assert.deepEqual(editor.current(), saved);
  editor.edit(EditCommand.Undo, saved.selection);
  assert.deepEqual(editor.current(), initial);
}
