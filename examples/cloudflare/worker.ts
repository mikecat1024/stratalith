import { exports } from "cloudflare:workers";
import { authenticate, authorize, base64url, hash } from "./google";
export { Account } from "./account";
export { Directory } from "./directory";

type Settings = Env & {
  GOOGLE_CLIENT_ID: string;
  GOOGLE_CLIENT_SECRET: string;
  IDENTITY_SECRET: string;
};

function random() {
  return base64url(crypto.getRandomValues(new Uint8Array(32)));
}

function cookie(request: Request, name: string) {
  const prefix = "__Host-" + name + "=";
  return (
    request.headers
      .get("Cookie")
      ?.split(/; */)
      .find((item) => item.startsWith(prefix))
      ?.slice(prefix.length) ?? ""
  );
}

function setCookie(name: string, value: string, seconds: number) {
  return (
    "__Host-" +
    name +
    "=" +
    value +
    "; HttpOnly; Secure; SameSite=Lax; Path=/; Max-Age=" +
    seconds
  );
}

function redirect(location: string, ...cookies: string[]) {
  const headers = new Headers({
    Location: location,
    "Cache-Control": "no-store",
    "Referrer-Policy": "no-referrer",
  });
  for (const value of cookies) {
    headers.append("Set-Cookie", value);
  }
  return new Response(null, { status: 303, headers });
}

async function identify(secret: string, identity: { issuer: string; subject: string }) {
  const encoder = new TextEncoder();
  const key = await crypto.subtle.importKey(
    "raw",
    encoder.encode(secret),
    { name: "HMAC", hash: "SHA-256" },
    false,
    ["sign"],
  );
  const bytes = encoder.encode(JSON.stringify([identity.issuer, identity.subject]));
  return base64url(new Uint8Array(await crypto.subtle.sign("HMAC", key, bytes)));
}

async function route(request: Request, env: Settings) {
  const url = new URL(request.url);

  const deny = new Response(null, { status: 403 });
  if (
    url.origin !== env.ORIGIN ||
    !env.IDENTITY_SECRET ||
    env.IDENTITY_SECRET.length < 32 ||
    !env.GOOGLE_CLIENT_ID ||
    !env.GOOGLE_CLIENT_SECRET
  ) {
    return deny;
  }
  if (
    (request.method !== "GET" || request.headers.has("Upgrade")) &&
    request.headers.get("Origin") !== env.ORIGIN
  ) {
    return deny;
  }
  return dispatch(request, env, url);
}
async function dispatch(request: Request, env: Settings, url: URL) {
  const path = url.pathname;
  const deny = new Response(null, { status: 403 });
  const limit = await env.REQUESTS.limit({
    key: request.headers.get("CF-Connecting-IP") ?? "unknown",
  });
  if (!limit.success) {
    return new Response(null, { status: 429 });
  }

  const raw = cookie(request, "session");
  const token = await hash(raw);
  if (request.method === "POST" && (path === "/api/login" || path === "/api/link")) {
    const state = random();
    const verifier = random();
    let link = "";
    if (path === "/api/link") {
      if (!raw) {
        return deny;
      }
      link = token;
    }
    return redirect(
      await authorize(env, state, verifier),
      setCookie("flow", [state, verifier, link].join("."), 300),
    );
  }
  if (path === "/api/callback" && request.method === "GET") {
    return callback(request, env, url, token);
  }
  return authorized(request, env, url, token, raw);
}
async function authorized(
  request: Request,
  env: Settings,
  url: URL,
  token: string,
  raw: string,
) {
  const directory = exports.Directory.getByName("directory");
  const path = url.pathname;
  if (!raw) {
    return new Response(null, { status: 401 });
  }
  const session = await directory.lookup(token);
  if (!session) {
    return new Response(null, { status: 401 });
  }
  const { account } = session;
  const store = exports.Account.getByName(account);
  if (path === "/api/logout" && request.method === "POST") {
    await directory.signOut(token);
    await store.disconnect(token);
    return redirect("/", setCookie("session", "", 0), setCookie("flow", "", 0));
  }
  if (path === "/api/session" && request.method === "GET") {
    return Response.json({ account }, { headers: { "Cache-Control": "no-store" } });
  }
  return forward(request, env, url, session, token);
}
function forward(
  request: Request,
  env: Settings,
  url: URL,
  session: { account: string; expires: number },
  token: string,
) {
  const { account, expires } = session;
  const store = exports.Account.getByName(account);
  const path = url.pathname;
  const deny = new Response(null, { status: 403 });
  if (url.searchParams.get("account") !== account) {
    return deny;
  }
  if (
    path === "/api/profile" &&
    (request.method === "GET" || request.method === "POST")
  ) {
    const headers = new Headers();
    if (request.method === "POST") {
      headers.set("X-Profile", request.headers.get("X-Profile") ?? "");
    }
    return store.fetch(env.ORIGIN + path, { headers });
  }
  if (!/^\/api\/notes(\/[0-9a-f]{32})?$/.test(path) || request.method !== "GET") {
    return deny;
  }
  const headers = new Headers({ "X-Expires": String(expires), "X-Session": token });
  if (request.headers.get("Upgrade") === "websocket") {
    headers.set("Upgrade", "websocket");
  }
  return store.fetch(env.ORIGIN + path, { headers });
}

export default {
  async fetch(request: Request, env: Settings) {
    try {
      return await route(request, env);
    } catch {
      return new Response("Service unavailable", { status: 503 });
    }
  },
};

async function callback(request: Request, env: Settings, url: URL, token: string) {
  const directory = exports.Directory.getByName("directory");
  const deny = new Response(null, { status: 403 });
  const [state, verifier, link] = cookie(request, "flow").split(".");
  const code = url.searchParams.get("code");
  if (
    !state ||
    !verifier ||
    !code ||
    state !== url.searchParams.get("state") ||
    (link && token !== link)
  ) {
    return deny;
  }
  const identity = await authenticate(env, code, verifier);
  const fingerprint = await identify(env.IDENTITY_SECRET, identity);
  const session = random();
  const account = await directory.signIn(
    fingerprint,
    await hash(session),
    link || undefined,
  );
  if (!account) {
    return new Response(
      "Cannot link accounts. Sign in again or use an unlinked identity.",
      { status: 409 },
    );
  }
  if (link) {
    await exports.Account.getByName(account).disconnect(link);
  }
  return redirect("/", setCookie("session", session, 3600), setCookie("flow", "", 0));
}
