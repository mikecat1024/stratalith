// A confidential OIDC client. Only the back-channel token response from
// Google's fixed HTTPS endpoint is accepted (OIDC Core 3.1.3.7).
type Config = {
  ORIGIN: string;
  GOOGLE_CLIENT_ID: string;
  GOOGLE_CLIENT_SECRET: string;
};
const issuer = "https://accounts.google.com";

export function base64url(bytes: Uint8Array) {
  return btoa(String.fromCharCode(...bytes))
    .replaceAll("+", "-")
    .replaceAll("/", "_")
    .replace(/=+$/, "");
}

export async function hash(text: string) {
  return base64url(
    new Uint8Array(
      await crypto.subtle.digest("SHA-256", new TextEncoder().encode(text)),
    ),
  );
}

export async function authorize(env: Config, state: string, verifier: string) {
  const url = new URL(issuer + "/o/oauth2/v2/auth");
  url.search = new URLSearchParams({
    client_id: env.GOOGLE_CLIENT_ID,
    redirect_uri: env.ORIGIN + "/api/callback",
    response_type: "code",
    scope: "openid",
    state,
    nonce: await hash("nonce:" + verifier),
    code_challenge: await hash(verifier),
    code_challenge_method: "S256",
    prompt: "select_account",
  }).toString();
  return url.href;
}

export async function authenticate(env: Config, code: string, verifier: string) {
  const response = await fetch("https://oauth2.googleapis.com/token", {
    method: "POST",
    redirect: "error",
    body: new URLSearchParams({
      client_id: env.GOOGLE_CLIENT_ID,
      client_secret: env.GOOGLE_CLIENT_SECRET,
      grant_type: "authorization_code",
      code,
      code_verifier: verifier,
      redirect_uri: env.ORIGIN + "/api/callback",
    }),
  });
  if (!response.ok) {
    throw new Error("Login rejected");
  }
  const { id_token: token } = await response.json<{ id_token: string }>();
  const [header, payload, signature] = token.split(".");
  const metadata = parsePart(header);
  if (metadata.alg !== "RS256" || typeof metadata.kid !== "string" || !signature) {
    throw new Error("Invalid token");
  }
  const keys = await fetch("https://www.googleapis.com/oauth2/v3/certs", {
    redirect: "error",
    cf: { cacheTtl: 3600, cacheEverything: true },
  });
  const jwks = await keys.json<{ keys: (JsonWebKey & { kid: string })[] }>();
  const jwk = jwks.keys.find(
    (item) => item.kid === metadata.kid && item.kty === "RSA" && item.alg === "RS256",
  );
  if (!jwk) {
    throw new Error("No signing key");
  }
  const key = await crypto.subtle.importKey(
    "jwk",
    jwk,
    { name: "RSASSA-PKCS1-v1_5", hash: "SHA-256" },
    false,
    ["verify"],
  );
  const valid = await crypto.subtle.verify(
    "RSASSA-PKCS1-v1_5",
    key,
    decode(signature),
    new TextEncoder().encode(header + "." + payload),
  );
  if (!valid) {
    throw new Error("Invalid signature");
  }
  const claims = parsePart(payload);
  return identity(claims, env.GOOGLE_CLIENT_ID, await hash("nonce:" + verifier));
}

function decode(value: string) {
  return Uint8Array.from(
    atob(value.replaceAll("-", "+").replaceAll("_", "/")),
    (char) => char.charCodeAt(0),
  );
}

function parsePart(value: string): Record<string, unknown> {
  const data: unknown = JSON.parse(new TextDecoder().decode(decode(value)));
  if (!data || typeof data !== "object" || Array.isArray(data)) {
    throw new Error("Invalid claims");
  }
  return { ...data };
}

function identity(claims: Record<string, unknown>, client: string, nonce: string) {
  if (
    claims.iss !== issuer ||
    claims.aud !== client ||
    claims.nonce !== nonce ||
    (claims.azp !== undefined && claims.azp !== client)
  ) {
    throw new Error("Invalid identity");
  }
  checkTime(claims);
  if (typeof claims.sub !== "string" || !claims.sub) {
    throw new Error("Missing subject");
  }
  return { issuer, subject: claims.sub };
}
function checkTime(claims: Record<string, unknown>) {
  const now = Date.now() / 1000;
  if (
    typeof claims.exp !== "number" ||
    claims.exp <= now ||
    typeof claims.iat !== "number" ||
    Math.abs(now - claims.iat) > 600
  ) {
    throw new Error("Expired token");
  }
}
