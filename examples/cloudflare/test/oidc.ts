// Run with Node's built-in TypeScript support. No network or real identity.
import { authenticate, authorize, base64url, hash } from "../google.ts";

const env = {
  ORIGIN: "http://localhost:8787",
  GOOGLE_CLIENT_ID: "local",
  GOOGLE_CLIENT_SECRET: "fixture",
};
const encoder = new TextEncoder();
const verifier = "test-verifier";
const generated = await crypto.subtle.generateKey(
  {
    name: "RSASSA-PKCS1-v1_5",
    modulusLength: 2048,
    publicExponent: new Uint8Array([1, 0, 1]),
    hash: "SHA-256",
  },
  true,
  ["sign", "verify"],
);
if (!("publicKey" in generated)) {
  throw new Error("Missing key pair");
}
const keys = generated;
const exported = await crypto.subtle.exportKey("jwk", keys.publicKey);
if (exported instanceof ArrayBuffer) {
  throw new Error("Expected JWK");
}
const jwk = exported;
const header = base64url(encoder.encode(JSON.stringify({ alg: "RS256", kid: "test" })));
const now = Math.floor(Date.now() / 1000);
const claims = {
  iss: "https://accounts.google.com",
  sub: "example",
  aud: "local",
  iat: now,
  exp: now + 300,
  nonce: await hash("nonce:" + verifier),
};
async function sign(payload: typeof claims) {
  const data = header + "." + base64url(encoder.encode(JSON.stringify(payload)));
  const signature = await crypto.subtle.sign(
    "RSASSA-PKCS1-v1_5",
    keys.privateKey,
    encoder.encode(data),
  );
  return data + "." + base64url(new Uint8Array(signature));
}

let token = await sign(claims);
globalThis.fetch = (url) => {
  if (url === "https://www.googleapis.com/oauth2/v3/certs") {
    return Promise.resolve(
      Response.json({
        keys: [{ kty: jwk.kty, n: jwk.n, e: jwk.e, alg: jwk.alg, kid: "test" }],
      }),
    );
  }
  if (url === "https://oauth2.googleapis.com/token") {
    return Promise.resolve(Response.json({ id_token: token }));
  }
  throw new Error("Unexpected network request");
};

const login = new URL(await authorize(env, "state", verifier));
const result = await authenticate(env, "test", verifier);

if (login.searchParams.get("scope") !== "openid" || result.subject !== claims.sub) {
  throw new Error("Unexpected scope or subject");
}

for (const invalid of [
  await sign({ ...claims, nonce: "different" }),
  await sign({ ...claims, aud: "other" }),
  await sign({ ...claims, exp: now - 1 }),
  await sign({ ...claims, iss: "https://example.org" }),
  token.slice(0, -10) + "aaaaaaaaaa",
]) {
  token = invalid;

  const accepted = await authenticate(env, "test", verifier).then(
    () => true,
    () => false,
  );

  if (accepted) {
    throw new Error("Invalid identity accepted");
  }
}
