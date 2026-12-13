import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';

const bytes = await readFile('target/wasm32-unknown-unknown/wasm-release/stratalith_wasm.wasm');
const module = await WebAssembly.compile(bytes);
const chunks = [];
for await (const chunk of process.stdin) chunks.push(chunk);
const trace = Buffer.concat(chunks);
let pos = 0;
function word() {
  const n = trace.readUInt32LE(pos);
  pos += 4;
  return n;
}
function field() {
  const size = word();
  const start = pos;
  pos += size;
  assert.ok(pos <= trace.length);
  return trace.subarray(start, pos);
}

async function editor(writer) {
  const { exports: api } = await WebAssembly.instantiate(module, {
    host: { update() { assert.fail('unexpected plain text patch'); } },
  });
  const input = value => {
    const ptr = api.prepare_markdown_input(value.length) >>> 0;
    assert.notEqual(ptr, 0);
    value.copy(Buffer.from(api.memory.buffer, ptr, value.length));
  };
  const output = () => Buffer.from(new Uint8Array(
    api.memory.buffer, api.markdown_output_pointer() >>> 0, api.markdown_output_length(),
  ));
  const snapshot = () => {
    assert.equal(api.rich_text_state(), 1);
    return output();
  };
  input(Buffer.alloc(16, writer));
  assert.equal(api.start_sharing(), 1);
  let logSize = 0;
  return (op, value, label) => {
    const before = snapshot();
    const cursor = Array.from({ length: 5 }, (_, i) => before.readUInt32LE(i * 4));
    input(value);
    const remote = op === 255;
    const ok = remote ? api.apply_document_operation(...cursor)
      : api.edit_rich_text(op, ...cursor, 0, ...cursor);
    const reply = output();
    const outcome = !ok ? reply.toString() : reply.length ? 'applied' : 'duplicate';
    assert.equal(outcome, field().toString(), label);
    const expected = field();
    assert.deepEqual(snapshot(), expected, label);
    if (outcome === 'applied') {
      assert.deepEqual(remote ? reply : reply.subarray(0, -8), expected, label);
      if (!remote) {
        assert.equal(reply.readUInt32LE(reply.length - 8), logSize, label);
        assert.equal(reply.readUInt32LE(reply.length - 4), 1, label);
      }
      logSize++;
    } else {
      assert.deepEqual(expected, before, label);
    }
    assert.equal(logSize, word(), label);
    for (let i = 0; i <= logSize; i++) {
      assert.equal(api.document_operation(i), 1);
      assert.deepEqual(output(), i === logSize ? Buffer.alloc(0) : field(), label);
    }
  };
}

const peers = [null, await editor(1), await editor(2)];
let step = 0;
while (pos < trace.length) {
  const writer = trace[pos++];
  const op = trace[pos++];
  peers[writer](op, field(), `step ${++step}, writer ${writer}, opcode ${op}`);
}
assert.ok(step > 0);
