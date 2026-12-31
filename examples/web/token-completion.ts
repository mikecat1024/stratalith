interface Tokenizer {
  encode(text: string): number[];
  decode(tokens: number[]): string;
  get_vocab(): Map<string, number>;
}

type Logits = { data: Float32Array };
type Sequences = readonly (readonly bigint[])[];
export type Processor = (ids: Sequences, logits: Logits) => Logits;
export type Criterion = (ids: Sequences) => boolean[];
interface Processors {
  push(processor: Processor): void;
}
interface Criteria {
  push(stop: Criterion): void;
}

export interface GenerationRuntime {
  LogitsProcessorList: new () => Processors;
  StoppingCriteriaList: new () => Criteria;
}

export interface Generator {
  tokenizer: Tokenizer;
  (
    prompt: string,
    options: {
      max_new_tokens: number;
      do_sample: boolean;
      return_full_text: boolean;
      stopping_criteria: Criteria;
      logits_processor: Processors;
    },
  ): Promise<{ generated_text: string }[]>;
}

type Token = { text: string; id: number };

function tokenIndex(vocabulary: Map<string, number>) {
  const byFirst = new Map<string, Token[]>();
  for (const [text, id] of vocabulary) {
    if (!/^[\p{Script=Han}\p{Script=Hiragana}\p{Script=Katakana}]+$/u.test(text)) {
      continue;
    }
    const key = text[0];
    const group = byFirst.get(key) ?? [];
    group.push({ text, id });
    byFirst.set(key, group);
  }
  return byFirst;
}

// Some whole words are single tokens. For example, after ありがとう the
// model cannot pick ありがとうございます if we feed it the entire prefix.
// Rewind just the last token and constrain the first prediction to keep
// exactly what was typed. A mismatch must never reach the editor.
function tokenMatcher(tokenizer: Tokenizer) {
  const groups = tokenIndex(tokenizer.get_vocab());
  return (input: string) => {
    const last = tokenizer.encode(input).at(-1);
    if (last === undefined) {
      return undefined;
    }
    const suffix = tokenizer.decode([last]);
    if (!input.endsWith(suffix)) {
      return undefined;
    }
    const pool = groups.get(suffix[0]) ?? [];
    const allowed = pool.filter((token) => token.text.startsWith(suffix));
    if (allowed.length < 2 || !allowed.some((token) => token.id === last)) {
      return undefined;
    }
    return { prefix: input.slice(0, -suffix.length), suffix, allowed };
  };
}

function constrainFirst(allowed: Token[]) {
  let first = true;
  return (_ids: Sequences, logits: Logits) => {
    if (first) {
      first = false;
      const { data } = logits;
      const original = allowed.map((token) => data[token.id]);
      data.fill(-Infinity);
      for (const [index, token] of allowed.entries()) {
        data[token.id] = original[index];
      }
    }
    return logits;
  };
}

// If the two leading tokens have almost equal scores, prefer silence to a
// guess. Check only the start of a suggestion and leave tables unaffected.
function nearTie(scores: Float32Array) {
  let best = -Infinity;
  let second = -Infinity;
  for (const score of scores) {
    if (score > best) {
      second = best;
      best = score;
    } else if (score > second) {
      second = score;
    }
  }
  return best - second < 0.2;
}

export function continuationFor(runtime: GenerationRuntime, generate: Generator) {
  const { tokenizer } = generate;
  const match = tokenMatcher(tokenizer);
  const stop = new runtime.StoppingCriteriaList();
  stop.push((ids) =>
    ids.map((row) => {
      const last = row.at(-1);
      return (
        last !== undefined && /[。！？\r\n]/u.test(tokenizer.decode([Number(last)]))
      );
    }),
  );
  return async (input: string, limit: number, cautious = false) => {
    const overlap = match(input);
    const processors = new runtime.LogitsProcessorList();
    if (overlap) {
      processors.push(constrainFirst(overlap.allowed));
    }
    let ambiguous = false;
    if (cautious) {
      let steps = 0;
      processors.push((_ids, logits) => {
        if (steps < 2 && nearTie(logits.data)) {
          ambiguous = true;
        }
        steps++;
        return logits;
      });
    }
    const [result] = await generate(overlap?.prefix ?? input, {
      max_new_tokens: limit,
      do_sample: false,
      return_full_text: false,
      logits_processor: processors,
      stopping_criteria: stop,
    });
    const suffix = overlap?.suffix ?? "";
    const text = result.generated_text;
    if (ambiguous || !text.startsWith(suffix)) {
      return "";
    }
    return text.slice(suffix.length).split(/[\r\n]|(?<=[。！？])/u, 1)[0];
  };
}
