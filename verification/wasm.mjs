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
const read = (ptr, len) => Buffer.from(wasm.memory.buffer, ptr, len);
function input(prepare, data) {
  const bytes = Buffer.from(data);
  bytes.copy(read(prepare(bytes.length), bytes.length));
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
