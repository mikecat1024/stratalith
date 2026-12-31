import { exports } from "cloudflare:workers";
import { hash } from "../google";
import worker from "../worker";
export { Account, Directory } from "../worker";

export default {
  async fetch(request: Request, env: Env) {
    const url = new URL(request.url);
    if (url.origin !== "http://localhost:8787") {
      return new Response(null, { status: 403 });
    }
    if (url.pathname === "/api/test") {
      const session = crypto.randomUUID();
      const directory = exports.Directory.getByName("directory");
      let link: string | undefined;
      if (url.searchParams.has("link")) {
        link = await hash(
          request.headers.get("Cookie")?.split("__Host-session=")[1]?.split(";")[0] ??
            "",
        );
      }
      const account = await directory.signIn(
        url.searchParams.get("user") ?? "alice",
        await hash(session),
        link,
      );
      if (!account) {
        return new Response(null, { status: 409 });
      }
      return new Response(null, {
        headers: {
          "Set-Cookie":
            "__Host-session=" + session + "; Path=/; Secure; HttpOnly; SameSite=Lax",
        },
      });
    }
    return worker.fetch(request, {
      ...env,
      GOOGLE_CLIENT_ID: "test",
      GOOGLE_CLIENT_SECRET: "test",
      IDENTITY_SECRET: "x".repeat(32),
    });
  },
};
