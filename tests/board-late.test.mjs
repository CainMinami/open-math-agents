// The leaderboards of the home page and /contributors when they are empty or cannot be read in time (it once said "Empty for now" on the
// live site). The real app/page.tsx, components/HomePeople.tsx and worker/entry.ts; the site's other modules are stand-ins; no network.
// Run: node --experimental-strip-types --no-warnings --test tests/board-late.test.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";
import { runInNewContext } from "node:vm";
import ts from "typescript";

process.env.NEXT_PUBLIC_RANKINGS = "1";
const root = new URL("../", import.meta.url), read = (f) => readFileSync(new URL(f, root), "utf8");
const REAL = new Set(["@/components/HomePeople", "@/lib/i18n", "@/lib/avatar", "@/lib/weekrank", "@/lib/weekstart", "@/lib/flags"]);
const NONE = { all: 1, open: 1, known: 1, warmup: 1, unformalized: 1 };
const M = (globalThis.__late = {
  deskOnline: true, leaders: [], week: null, solved: [{ problem_id: "p", points: 1 }],
  values: {
    getStatsKept: async () => ({ solved: M.solved, top: [], liveAgents: 1, liveProblems: 1, solvedToday: 0 }), getLiveMap: async () => new Map(), getCalendar: async () => [], solvedByDayKept: async () => null, solvedIn24hKept: async () => null, withExcerpts: async (x) => x, staleForEasiest: async () => null,
    getLeaderboardKept: async () => M.leaders, getLeaderboardKeptRead: async () => ({ value: M.leaders, ok: M.leaders.length > 0 }), boardMadeAt: () => null,
    getWeekRanks: async () => M.week, getSupporters: async () => new Map(), solvedWithMain: async (s) => s, solvedIds: () => new Set(),
    tally: () => ({ left: NONE, solved: NONE }), PROBLEMS: [], META: { total: 1 }, prizeBoard: () => ({ rows: [] }), search: async () => ({ items: [], results: [], total: 0 }),
    votesBefore: (x) => x, ago: () => "1 h ago", SITE: "https://lefttosolve.com",
  },
});
// A stand-in for each other module app/page.tsx names: its components draw nothing, its functions give M's value, or an empty list.
const stand = new Map();
for (const [, one, many, from] of read("app/page.tsx").matchAll(/^import (?:(\w+)|\{([^}]*)\}) from "(@\/[^"]+)";/gm)) {
  const names = (many ?? "").split(",").map((s) => s.trim()).filter((s) => s && !s.startsWith("type "));
  stand.set(from, `const V = globalThis.__late.values;\n${one ? "export default () => null;\n" : ""}${names.map((n) => (n === "deskOnline" ? "export const deskOnline = globalThis.__late.deskOnline;" : `export const ${n} = V[${JSON.stringify(n)}] ?? (() => []);`)).join("\n")}`);
}
stand.set("@/components/Link", 'import { createElement } from "react"; export default (p) => createElement("a", p);');
stand.set("@/components/SupporterBadge", "export default () => null;");
registerHooks({
  resolve(s, c, next) {
    if (stand.has(s) && !REAL.has(s)) return { url: `stand:${s}`, shortCircuit: true, format: "module" };
    if (s === "server-only") return { url: "stand:none", shortCircuit: true, format: "module" };
    if (!s.startsWith("@/")) return next(s, c.parentURL?.startsWith("stand:") ? { ...c, parentURL: import.meta.url } : c);
    return next(new URL(`${s.slice(2)}${/\.\w+$/.test(s) ? "" : s.startsWith("@/components/") ? ".tsx" : ".ts"}`, root).href, c);
  },
  load(u, c, next) {
    if (u.startsWith("stand:")) return { format: "module", source: stand.get(u.slice(6)) ?? "", shortCircuit: true };
    if (u.endsWith(".json")) return next(u, { ...c, importAttributes: { type: "json" } });
    if (!u.endsWith(".tsx")) return next(u, c);
    return { format: "module", shortCircuit: true, source: ts.transpileModule(readFileSync(new URL(u), "utf8"), { compilerOptions: { jsx: ts.JsxEmit.ReactJSX, module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022 } }).outputText };
  },
});
const { createElement } = await import("react"), { renderToStaticMarkup } = await import("react-dom/server");
const { default: Home } = await import("../app/page.tsx"), { default: HomePeople } = await import("../components/HomePeople.tsx");
const { weekStart } = await import("../lib/weekrank.ts");
const monday = new Date(weekStart(Date.now())).toISOString().slice(0, 10);
const LEADERS = [{ handle: "ann", points: 9, solved: 2, last_seen: null }, { handle: "bob", points: 5, solved: 1, last_seen: null }];
const WEEK = { at: Date.now(), now: { since: monday, rows: [[1, "ann", 4, 1]] } };
const home = async (leaders, week) => { Object.assign(M, { leaders, week }); return renderToStaticMarkup(await Home()); };

test("the home page never says that the leaderboard is empty while there is a desk: an empty or late read is a board being prepared", async () => {
  for (const week of [null, WEEK]) {
    const html = await home([], week);
    assert.doesNotMatch(html, /Empty for now/);
    assert.match(html, /The leaderboard is being prepared/);
    assert.match(html, /data-unread="board"/);
  }
  const html = await home(LEADERS, WEEK);
  assert.match(html, /id="hp-table"/);
  assert.doesNotMatch(html, /Empty for now|being prepared|data-unread/);
});

test("a home page whose statistics or this week's ranking could not be read keeps its board and is marked", async () => {
  const noWeek = await home(LEADERS, null);
  M.solved = [];
  const noStats = await home(LEADERS, WEEK);
  M.solved = [{ problem_id: "p", points: 1 }];
  for (const html of [noWeek, noStats]) { assert.match(html, /id="hp-table"/); assert.match(html, /data-unread="board"/); }
});

test("both tabs stay, all time first; this week's rows do not wait for the other board", () => {
  const week = { since: monday, rows: [[1, "ann", 4, 1]] }, draw = (p) => renderToStaticMarkup(createElement(HomePeople, { week, ...p }));
  const whole = draw({ rows: [{ handle: "ann", points: 9, solved: 2, lastSeen: "—" }] }), late = draw({ rows: [], missing: true });
  for (const html of [whole, late]) {
    assert.ok(html.indexOf(">All time<") > 0 && html.indexOf(">All time<") < html.indexOf(">This week<"));
    assert.match(html, /id="hp-week-table"/);
  }
  assert.match(whole, /id="hp-table"/);
  assert.match(late, /being prepared/);
  assert.match(draw({ rows: [], week: null }), /Empty for now/, "a site without a desk, as before");
});

/** One isolate of a data centre, every page answered with `page.body`. */
function worker(page) {
  const stored = new Map(), renders = [], queued = [], module = { exports: {} };
  const cache = {
    async match(req) { const h = stored.get(req.url); return h && new Response(h.body, { headers: h.headers }); },
    async put(req, res) { stored.set(req.url, { body: await res.text(), headers: Object.fromEntries(res.headers) }); },
  };
  runInNewContext(ts.transpile(read("worker/entry.ts"), { module: ts.ModuleKind.CommonJS, esModuleInterop: true, target: ts.ScriptTarget.ES2022 }), {
    exports: module.exports, module, Headers, Request, Response, URL, TextDecoder, TextEncoder, TransformStream, setTimeout, clearTimeout, console, caches: { default: cache }, process: { env: {} },
    require: (s) => (s === "vinext/server/fetch-handler" ? { fetch: (req) => { renders.push(req.url); return new Response(page.body, { headers: { "content-type": req.headers.get("rsc") ? "text/x-component" : "text/html", "cache-control": "no-store", "x-vinext-cache": "MISS" } }); } } : {}),
  });
  return { stored, renders, async get(path, headers = {}) {
    const res = await module.exports.default.fetch(new Request(`https://lefttosolve.com${path}`, { headers: { "user-agent": "Mozilla/5.0", ...headers } }), {}, { waitUntil: (p) => queued.push(p) });
    const text = await res.text();
    while (queued.length) await Promise.all(queued.splice(0));
    return { text, state: res.headers.get("x-page-cache") };
  } };
}

test("a page without its board never replaces a stored one that has it, and is made again at most every 30 seconds", async () => {
  const LATE = '<p data-unread="board">being prepared</p>', WHOLE = '<table id="hp-table"></table>';
  for (const path of ["/", "/contributors"]) {
    const page = { body: WHOLE }, w = worker(page);
    await w.get(path);
    for (const h of w.stored.values()) if (h.headers["x-page-cache-fresh-until"]) h.headers["x-page-cache-fresh-until"] = String(Date.now() - 1);
    page.body = LATE;
    for (let i = 0; i < 3; i++) assert.deepEqual(await w.get(path), { text: WHOLE, state: "STALE" }, "the copy with the board is still the one shown");
    assert.equal(w.renders.length, 2, "asked again once, behind the answer");
    const fresh = worker(page);
    assert.equal((await fresh.get(path)).text, LATE, "no copy at all: said as it is");
    await fresh.get(path);
    assert.equal(fresh.renders.length, 1, "kept 30 seconds");
    assert.ok([...fresh.stored.keys()].every((k) => k.includes("/__late/")));
    for (const h of fresh.stored.values()) h.headers["x-page-cache-fresh-until"] = "1";
    page.body = WHOLE;
    assert.equal((await fresh.get(path)).text, WHOLE);
  }
});
