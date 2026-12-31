import { execFileSync } from "node:child_process";
import { resolve } from "node:path";
import { cloudflare } from "@cloudflare/vite-plugin";
import { defineConfig } from "vite";

function prepareEditor() {
  execFileSync(resolve(import.meta.dirname, "../web/build.sh"), ["--cloudflare"], {
    stdio: "inherit",
  });
}

export default defineConfig(({ command, mode }) => {
  const fixture = command === "serve" && mode === "test";
  return {
    publicDir: "../../target/cloudflare-public",
    resolve: { alias: { "/web": resolve(import.meta.dirname, "../web") } },
    server: {
      port: 8787,
      strictPort: true,
      fs: {
        deny: ["**/.dev.vars*", "**/.env*", "**/*.{crt,pem}", "**/.git/**"],
        allow: [".", "../web", "../../browser/src", "../../target/cloudflare-public"],
      },
    },
    plugins: [
      {
        name: "stratalith-editor",
        // Cloudflare detects the client entry while resolving Vite's config.
        enforce: "pre",
        config: prepareEditor,
      },
      cloudflare({
        config(config) {
          if (fixture) {
            return {
              ...config,
              worker: { ...config.worker, entrypoint: "./test/local.ts" },
            };
          }
          return config;
        },
        persistState: !fixture,
      }),
    ],
  };
});
