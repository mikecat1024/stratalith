import * as entrypoint from "./worker.ts" with { type: "cf-worker" };
import { bindings, defineConfig, exports } from "cf/config";

export default defineConfig({
  worker: {
    name: "deltalith",
    entrypoint,
    compatibilityDate: "2026-04-01",
    assets: { runWorkerFirst: ["/api/*"] },
    exports: {
      Account: exports.durableObject({ storage: "sqlite" }),
      Directory: exports.durableObject({ storage: "sqlite" }),
    },
    env: {
      ORIGIN: bindings.text("http://localhost:8787"),
      REQUESTS: bindings.rateLimit({
        namespace: "901",
        simple: { limit: 30, period: 60 },
      }),
    },
  },
});
