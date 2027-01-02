// What a visitor gets when the data centre has no copy of the page for them (worker/entry.ts): a problem's page made elsewhere (SHARED_PROBLEMS),
// a click's data made by an earlier deploy with the same scripts, and a profile asked with a name that it does not read.
// Run: node --experimental-strip-types --no-warnings --test tests/shared-problems.test.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { runInNewContext } from "node:vm";
import ts from "typescript";

const code = ts.transpile(readFileSync(new URL("../worker/entry.ts", import.meta.url), "utf8"), { module: ts.ModuleKind.CommonJS, esModuleInterop: true, target: ts.ScriptTarget.ES2022 });
const ORIGIN = "https://lefttosolve.com", LINK = "</a.woff2>; rel=preload";
const BROWSER = { "User-Agent": "Mozilla/5.0", "sec-fetch-dest": "document" }, PROGRAM = { "User-Agent": "Mozilla/5.0" }, BOT = { "User-Agent": "Googlebot/2.1" };
const PREVIEW = { "User-Agent": "Twitterbot/1.0" }, FRENCH = { ...BROWSER, cookie: "lts_lang=fr" };

function kvStore() {
  const rows = new Map(), calls = { reads: 0, writes: 0 };
  return { rows, calls,
    async getWithMetadata(k) { calls.reads++; const r = rows.get(k); return { value: r ? new Response(r.v).body : null, metadata: r?.metadata ?? null }; },
    async put(k, v, o) { calls.writes++; rows.set(k, { v, ...o }); } };
}
/** One isolate of one data centre (`stored`: its cache); kv is the network's; clock.now is the time for all. */
function worker({ kv = null, on = "1", stored = new Map(), clock = { now: 1_800_000_000_000 }, body = (n) => `page ${n}`, status = 200, identity = "b1", id = "client-a", answer = {} } = {}) {
  const renders = [], queued = [], module = { exports: {} };
  const handler = { fetch: async (req) => {
    renders.push(req.url.slice(ORIGIN.length));
    const rsc = req.headers.get("rsc") === "1";
    return new Response(body(renders.length), { status, headers: { "Content-Type": rsc ? "text/x-component" : new URL(req.url).pathname.endsWith(".txt") ? "text/plain; charset=utf-8" : "text/html; charset=utf-8",
      "Cache-Control": "no-store, must-revalidate", "x-vinext-cache": "MISS", link: LINK, ...answer } });
  } };
  const cache = {
    async match(req) { const h = stored.get(req.url); return h ? new Response(h.body, { headers: h.headers }) : undefined; },
    async put(req, res) { stored.set(req.url, { body: await res.text(), headers: Object.fromEntries(res.headers) }); },
  };
  class Clock extends Date { static now() { return clock.now; } }
  runInNewContext(code, { exports: module.exports, module, Headers, Request, Response, URL, TransformStream, TextDecoder, TextEncoder, Date: Clock, setTimeout: (f, ms) => setTimeout(f, Math.min(ms, 20)), clearTimeout, console,
    process: { env: { NEXT_PUBLIC_LANGS: "1", LANGS_BUILD: "b1", __VINEXT_RSC_COMPATIBILITY_ID: id, __VINEXT_RSC_BUILD_IDENTITY: identity } }, caches: { default: cache },
    require: (s) => (s === "vinext/server/fetch-handler" ? handler : {}) });
  const get = async (path, headers = BROWSER) => {
    const res = await module.exports.default.fetch(new Request(ORIGIN + path, { headers }), { SHARED_PROBLEMS: on, DESK_KV: kv }, { waitUntil: (p) => queued.push(p) });
    const text = await res.text();
    while (queued.length) await Promise.all(queued.splice(0));
    for (const k of ["x-page-cache-at", "x-page-cache-fresh-until", "x-rsc-made-by", "x-rsc-vary"]) assert.equal(res.headers.get(k), null, `${k} stays inside`);
    return { text, state: res.headers.get("x-page-cache"), res };
  };
  return { get, click: (p) => get(`${p}?_rsc=abc`, { ...PROGRAM, rsc: "1" }), renders, stored, clock };
}
const MIN = 60_000, HOUR = 60 * MIN;

test("a crawler gets the page made in another data centre, for 6 hours after it was made, and nothing is rendered", async () => {
  for (const path of ["/p/x", "/p/x.R1.H2"]) {
    const kv = kvStore(), clock = { now: 1_800_000_000_000 };
    assert.equal((await worker({ kv, clock }).get(path, BOT)).state, null);
    assert.equal(kv.calls.writes, 1, path);
    clock.now += 5 * HOUR;
    const b = worker({ kv, clock }), first = await b.get(path, BOT);
    assert.deepEqual([first.text, first.state, b.renders.length], ["page 1", "HIT", 0], path);
    assert.match(first.res.headers.get("content-type"), /^text\/html; charset=utf-8/);
    assert.equal(first.res.headers.get("link"), LINK);
    const reads = kv.calls.reads;
    assert.equal((await b.get(path, BOT)).state, "HIT");
    assert.equal(kv.calls.reads, reads, "kept in this data centre: KV is not asked again");
    clock.now += 61 * MIN; // 6 h 01 after it was made: its age went with it
    assert.equal((await b.get(path, BOT)).state, "STALE");
    assert.equal(b.renders.length, 1);
    assert.equal((await worker({ kv, clock }).get(path, BOT)).state, null, "too old for anybody");
  }
});

test("a browser gets a copy under 10 minutes old at once, and the page is made again behind it; older, it waits as before", async () => {
  const kv = kvStore(), clock = { now: 1_800_000_000_000 };
  await worker({ kv, clock }).get("/p/x", BOT);
  clock.now += 9 * MIN;
  const b = worker({ kv, clock }), first = await b.get("/p/x");
  assert.deepEqual([first.text, first.state, b.renders.length], ["page 1", "STALE", 1]);
  assert.equal(first.res.headers.get("cache-control"), "public, max-age=0, must-revalidate");
  assert.equal(first.res.headers.get("x-frame-options"), "SAMEORIGIN");
  assert.equal((await b.get("/p/x")).state, "HIT");
  clock.now += 2 * MIN;
  const c = worker({ kv, clock });
  assert.equal((await c.get("/p/x")).state, null);
  assert.equal(c.renders.length, 1);
  assert.equal(kv.calls.writes, 2, "and that one becomes the network's");
  assert.equal((await worker({ kv, clock }).get("/p/x")).state, "HIT", "under the page's own 3 minutes: fresh");
});

test("in one data centre a crawler takes people's copy, a person the crawlers', without KV", async () => {
  const kv = kvStore(), w = worker({ kv });
  await w.get("/p/x", PROGRAM);
  assert.deepEqual(kv.calls, { reads: 0, writes: 0 }, "a program never makes KV work");
  w.clock.now += 5 * HOUR;
  assert.equal((await w.get("/p/x", BOT)).state, "HIT");
  w.clock.now += 2 * HOUR;
  assert.equal((await w.get("/p/x", BOT)).state, null, "people's copy is 7 hours old: not for a crawler");
  const v = worker({ kv: kvStore() });
  await v.get("/p/y", BOT);
  v.clock.now += 9 * MIN;
  assert.equal((await v.get("/p/y", PROGRAM)).state, "STALE");
  assert.equal(v.renders.length, 2);
  const u = worker({ kv: kvStore() });
  await u.get("/p/z", BOT);
  u.clock.now += 11 * MIN;
  assert.equal((await u.get("/p/z", PROGRAM)).state, null);
});

test("never a page for the reader of another language, a link's preview, a query or another page", async () => {
  const kv = kvStore();
  for (const p of ["/p/x", "/p/x/agent.txt", "/prizes", "/a/someone", "/physics/p/x"]) await worker({ kv }).get(p, BOT);
  assert.equal(kv.calls.writes, 1);
  const reads = kv.calls.reads;
  for (const [p, h] of [["/p/x", FRENCH], ["/p/x", PREVIEW], ["/p/x?a=1", BOT], ["/p/x?a=1", BROWSER], ["/prizes", BOT], ["/p/x", { ...BOT, authorization: "Bearer t" }]])
    assert.equal((await worker({ kv }).get(p, h)).state, null, `${p} ${JSON.stringify(h)}`);
  assert.deepEqual(kv.calls, { reads, writes: 1 });
  const w = worker({ kv: kvStore() });
  await w.get("/p/x", FRENCH);
  assert.equal((await w.get("/p/x", BOT)).state, null, "nor does a marked copy go to others");
});

test("a brief never comes from a shared copy, whoever asks: KV is not touched, and each kind of reader has its own copy, as before", async () => {
  const AGENTS = [BOT, { "User-Agent": "Mozilla/5.0 AppleWebKit/537.36 (KHTML, like Gecko); compatible; ChatGPT-User/1.0; +https://openai.com/bot" }, { "User-Agent": "my-solver-bot/1.0" }, BROWSER, PROGRAM];
  for (const maker of AGENTS) for (const reader of AGENTS) {
    const kv = kvStore(), a = worker({ kv });
    await a.get("/p/x/agent.txt", maker);
    const b = worker({ kv, clock: a.clock }), other = await b.get("/p/x/agent.txt", reader);
    assert.deepEqual([other.state, b.renders.length], [null, 1], "another data centre renders it");
    assert.deepEqual(kv.calls, { reads: 0, writes: 0 });
  }
  const w = worker({ kv: kvStore() });
  await w.get("/p/x/agent.txt", PROGRAM);
  assert.equal((await w.get("/p/x/agent.txt", BOT)).state, null, "nor the other readers' copy in the same one");
  const v = worker({ kv: kvStore() });
  await v.get("/p/x/agent.txt", BOT);
  assert.equal((await v.get("/p/x/agent.txt", PROGRAM)).state, null);
});

test("switched to \"0\" or absent: pages, clicks and profiles as they were", async () => {
  for (const on of ["0", "", null]) {
    const kv = kvStore(), stored = new Map(), clock = { now: 1_800_000_000_000 }, at = (identity) => worker({ kv, on, stored, clock, identity }), one = at("b1"), two = at("b2");
    await one.click("/p/x");
    assert.equal((await one.click("/p/x")).state, "HIT");
    assert.ok([...stored.keys()].some((k) => k.includes("|client-a|b1/p/x")), "the key it had");
    assert.deepEqual([(await two.click("/p/x")).state, two.renders.length], [null, 1], "another build's data: a miss");
    assert.equal((await one.click("/p/x")).state, "HIT", "and its own copy stays");
    const w = at("b1"), odd = ["/a/someone", "/a/someone?cb=1", "/a/someone?cb=2", "/a/someone?1767347000"];
    for (const p of odd) assert.equal((await w.get(p)).state, null, p);
    assert.deepEqual(w.renders, odd);
    assert.equal((await w.get("/a/someone?utm_source=x")).state, "HIT", "other sites' tags as before");
    await w.get("/p/y", BOT);
    assert.equal((await w.get("/p/y")).state, null);
    assert.deepEqual(kv.calls, { reads: 0, writes: 0 });
  }
});

test("what this data centre does not store is not shared: steps or proofs unread, an error, a cookie", async () => {
  for (const o of [{ body: () => '<p data-unread="steps">' }, { body: () => '<p data-unread="proofs">' }, { status: 404 }, { status: 503 }, { answer: { "Set-Cookie": "a=1" } }, { answer: { "x-vinext-cache": "STALE" } }])
    for (const p of ["/p/x"]) {
      const kv = kvStore();
      await worker({ kv, ...o }).get(p, BOT);
      assert.equal(kv.calls.writes, 0, `${p} ${JSON.stringify(o)}`);
    }
});

test("off, a long address, and KV failing or silent: rendered as before", async () => {
  for (const on of ["0", "", undefined]) {
    const kv = kvStore(), w = worker({ kv, on: on ?? null });
    await w.get("/p/x", BOT);
    assert.equal((await w.get("/p/x")).state, null, "each reader its own copy");
    assert.deepEqual(kv.calls, { reads: 0, writes: 0 });
  }
  const kv = kvStore();
  assert.equal((await worker({ kv }).get(`/p/x${".R1.H2".repeat(90)}`, BOT)).state, null);
  assert.deepEqual(kv.calls, { reads: 0, writes: 0 });
  const down = async () => { throw new Error("down"); };
  for (const bad of [{ getWithMetadata: down, put: down }, { getWithMetadata: () => new Promise(() => {}), put: async () => undefined }])
    assert.equal((await worker({ kv: bad }).get("/p/x", BOT)).text, "page 1");
});

test("a click after a deploy that changed no script: the earlier data at once, made again behind it; 10 minutes at most", async () => {
  const stored = new Map(), clock = { now: 1_800_000_000_000 };
  await worker({ stored, clock }).click("/p/x");
  clock.now += 9 * MIN;
  const b = worker({ stored, clock, identity: "b2" }), first = await b.click("/p/x");
  assert.deepEqual([first.text, first.state, b.renders.length], ["page 1", "STALE", 1]);
  assert.equal((await b.click("/p/x")).state, "HIT", "now this deploy's");
  const c = worker({ stored, clock, identity: "b3" });
  clock.now += 11 * MIN;
  assert.equal((await c.click("/p/x")).state, null);
  assert.equal((await worker({ stored, clock, identity: "b3", id: "client-b" }).click("/p/x")).state, null, "other scripts: never");
  for (const p of ["/physics", "/search", "/track", "/vote"]) {
    await worker({ stored, clock }).click(p);
    assert.equal((await worker({ stored, clock, identity: "b2" }).click(p)).state, null, `${p} is never served old`);
  }
});

test("a profile asked with a name that it does not read is the profile; every name that it reads stays", async () => {
  const w = worker();
  await w.get("/a/someone?cb=1");
  for (const p of ["/a/someone", "/a/someone?cb=2", "/a/someone?_=3&t=4", "/a/someone?1767347000"]) assert.equal((await w.get(p)).state, "HIT", p);
  assert.deepEqual(w.renders, ["/a/someone"]);
  const names = [.../ProfileQuery = Partial<Record<([^>]*?), string/.exec(readFileSync(new URL("../lib/profileHistory.ts", import.meta.url), "utf8"))[1].matchAll(/"(\w+)"/g)].map((m) => m[1]);
  assert.ok(names.length > 5);
  for (const n of names) await w.get(`/a/someone?cb=1&${n}=2`);
  await w.get("/a/someone?pr%6Fofs=2");
  await w.get("/prizes?cb=1");
  assert.deepEqual(w.renders.slice(1), [...names.map((n) => `/a/someone?${n}=2`), "/a/someone?pr%6Fofs=2", "/prizes?cb=1"]);
});
