// /.well-known/openai-apps-challenge: the token of the setting and nothing else; 404 while the setting is empty.
// Run: node --experimental-strip-types --no-warnings --test tests/openai-apps-challenge.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const { GET } = await import("../app/.well-known/openai-apps-challenge/route.ts");
const answer = async (v) => {
  if (v === undefined) delete process.env.OPENAI_APPS_CHALLENGE; else process.env.OPENAI_APPS_CHALLENGE = v;
  const r = GET();
  return [r.status, await r.text(), r.headers.get("content-type"), r.headers.get("cache-control")];
};
const TEXT = "text/plain; charset=utf-8";

test("the token, byte for byte, without a line break", async () => {
  assert.deepEqual(await answer("EXAMPLE-token_123.abc="), [200, "EXAMPLE-token_123.abc=", TEXT, "no-store"]);
  assert.deepEqual(await answer(" EXAMPLE \n"), [200, "EXAMPLE", TEXT, "no-store"]);
});

test("no token, or something that is not one: 404", async () => {
  for (const v of [undefined, "", "  ", "two words", "a\nb", "é", "x".repeat(513)]) assert.deepEqual(await answer(v), [404, "Not found\n", TEXT, "no-store"], JSON.stringify(v));
});

test("the setting is declared once, as plain text", () => {
  const config = readFileSync(new URL("../cloudflare.config.ts", import.meta.url), "utf8");
  assert.equal(config.match(/^\s*OPENAI_APPS_CHALLENGE: bindings\.text\("[\x21-\x7e]*"\),$/gm)?.length, 1);
});
