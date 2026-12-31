import {
  type GenerationRuntime,
  type Generator,
  continuationFor,
} from "./token-completion.js";

export type Update =
  | { type: "unavailable" | "failed" }
  | { type: "ready" }
  | { type: "progress"; percent: number }
  | { type: "result"; text: string };

interface Transformers extends GenerationRuntime {
  env: { allowLocalModels: boolean };
  pipeline(
    this: void,
    task: string,
    model: string,
    options: {
      device: string;
      dtype: string;
      revision: string;
      progress_callback: (info: {
        status: string;
        file: string;
        progress: number;
      }) => void;
    },
  ): Promise<Generator>;
}

function send(update: Update) {
  postMessage(update);
}

function isRuntime(value: unknown): value is Transformers {
  return (
    typeof value === "object" &&
    value !== null &&
    "pipeline" in value &&
    typeof value.pipeline === "function" &&
    "LogitsProcessorList" in value &&
    "StoppingCriteriaList" in value &&
    "env" in value
  );
}

function japaneseSentence(prompt: string) {
  return (
    !/^(?:\| |#{1,6} |> |- |\d+\. )/u.test(prompt) &&
    /[\p{Script=Hiragana}\p{Script=Katakana}]/u.test(prompt)
  );
}

function sentenceInput(prompt: string) {
  if (japaneseSentence(prompt)) {
    // Continue an example directly. Quoting the fragment again as a request
    // tends to produce a reply or Markdown commentary instead of a short ending.
    return (
      "<start_of_turn>user\n日本語の例文を10個挙げてください。\n<end_of_turn>\n" +
      "<start_of_turn>model\n1. お世話になっております。\n2. お返事をお待ちしています。\n" +
      "3. ご都合はいかがでしょうか。\n4. " +
      prompt
    );
  }
  return (
    "<start_of_turn>user\n文章の続きを書いてください。\nいつもお世話に<end_of_turn>\n" +
    "<start_of_turn>model\nいつもお世話になっております。<end_of_turn>\n" +
    `<start_of_turn>user\n文章の続きを書いてください。\n${prompt}<end_of_turn>\n` +
    `<start_of_turn>model\n${prompt}`
  );
}

function completionInput(prompt: string) {
  let example = "";
  let instruction = "Markdownの書式を保ち、最後の行の続きを書いてください。";
  if (prompt.startsWith("| ")) {
    instruction = "Markdownの表の最後のセルを完成させてください。";
  } else if (/^(?:- |\d+\. )/u.test(prompt)) {
    example =
      `<start_of_turn>user\n${instruction}\n- 調査\n- 資料<end_of_turn>\n` +
      "<start_of_turn>model\n- 調査\n- 資料の作成<end_of_turn>\n";
  } else if (!/^(?:#{1,6} |> )/u.test(prompt)) {
    return sentenceInput(prompt);
  }

  // Prefill the answer so only the continuation is returned.
  return (
    example +
    `<start_of_turn>user\n${instruction}\n${prompt}<end_of_turn>\n` +
    `<start_of_turn>model\n${prompt}`
  );
}

// A short table can be easier to complete as labelled examples than as pipes.
function tableExample(prompt: string) {
  if (!prompt.startsWith("| ")) {
    return undefined;
  }
  const rows = prompt
    .split("\n")
    .map((line) => line.slice(2).replace(/ \|$/u, "").split(" | "));
  if (rows.length < 3) {
    return undefined;
  }
  const [headers, , ...body] = rows;
  const current = body[body.length - 1];
  const column = current.length - 1;
  const prefix = current[column];
  current[column] = "";
  const fields = body.flatMap((row) =>
    row.map((value, index) => headers[index] + ": " + value),
  );
  return {
    header: headers[column],
    prefix,
    input: `<start_of_turn>user\n${fields.join("\n")}<end_of_turn>\n<start_of_turn>model\n`,
  };
}

async function load() {
  const gpu = navigator.gpu;
  const adapter = await gpu?.requestAdapter();
  if (!adapter) {
    send({ type: "unavailable" });
    return;
  }

  const url =
    "https://cdn.jsdelivr.net/npm/@huggingface/transformers@4.4.0/dist/transformers.min.js";
  const runtime: unknown = await import(url);
  if (!isRuntime(runtime)) {
    throw new Error("Missing Transformers.js runtime");
  }
  const { env, pipeline } = runtime;
  env.allowLocalModels = false;
  let percent = -1;
  const generate = await pipeline(
    "text-generation",
    "onnx-community/gemma-3-1b-it-ONNX",
    {
      device: "webgpu",
      dtype: "q4",
      revision: "a58439f40017d3b99c7d378ff525e54e0ba08ebf",
      progress_callback(info) {
        if (
          info.status === "progress" &&
          info.file.endsWith(".onnx_data") &&
          Math.floor(info.progress) > percent
        ) {
          percent = Math.floor(info.progress);
          send({ type: "progress", percent });
        }
      },
    },
  );

  const continuation = continuationFor(runtime, generate);
  const complete = async (prompt: string, limit: number) => {
    const text = await continuation(
      completionInput(prompt),
      limit,
      japaneseSentence(prompt),
    );
    const table = tableExample(prompt);
    if (!table) {
      return text;
    }
    const value = text.split("|", 1)[0].trim();
    if (value !== table.header && /[\p{L}\p{N}]/u.test(value)) {
      return text;
    }
    const field = (await continuation(table.input, limit))
      .replace(/^\.{3}/u, "")
      .trim();
    if (field === table.header || !field.startsWith(table.prefix)) {
      return "";
    }
    return field.slice(table.prefix.length);
  };
  await complete("ご確認のほどよろしく", 2);
  self.addEventListener("message", (event: MessageEvent<string>) => {
    void complete(event.data, 16)
      .then((text) => send({ type: "result", text }))
      .catch(fail);
  });
  send({ type: "ready" });
}

function fail(error: unknown) {
  console.error(error);
  send({ type: "failed" });
}

void load().catch(fail);
