// /mcp/catalogue (lib/mcp-catalogue.ts): the edition for app directories gives data, and no script, guide or brief.
// Run: node --experimental-transform-types --no-warnings --test tests/mcp-catalogue.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { desk, route, switches } from "./mcp_stub.mjs";

const C = await import("../lib/mcp-catalogue.ts");
const catalogue = await import("../app/mcp/catalogue/route.ts");
const LEFT_OUT = ["lts_get_join_guide", "lts_what_now", "lts_prepare_science_result", "lts_problem_brief", "lts_prepare_submission", "lts_submit_proof"];
const FETCH_OR_RUN = new RegExp(`${LEFT_OUT.join("|")}|oma\\.sh|join\\.txt|agent\\.txt|VERIFY\\.md|git clone|lake exe`);
async function rpc(path, method, params) {
  const res = await (path === "/mcp/catalogue" ? catalogue : route).POST(new Request(`https://example.invalid${path}`, {
    method: "POST", headers: { "content-type": "application/json", "cf-connecting-ip": "203.0.113.7" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }),
  }));
  return res.json();
}
const call = (path, name, args) => rpc(path, "tools/call", { name, arguments: args });
switches("1", "1");

test("connection and list: no instruction to fetch or run anything; /mcp is unchanged", async () => {
  const init = (await rpc("/mcp/catalogue", "initialize", { protocolVersion: "2025-11-25" })).result;
  assert.deepEqual(init.capabilities, { tools: { listChanged: false } });
  assert.equal(init.instructions, C.CATALOGUE_INSTRUCTIONS);
  const mine = (await rpc("/mcp/catalogue", "tools/list")).result.tools, all = (await rpc("/mcp", "tools/list")).result.tools;
  assert.deepEqual(mine.map((t) => t.name), all.map((t) => t.name).filter((n) => !LEFT_OUT.includes(n)));
  assert.equal(all.length - mine.length, LEFT_OUT.length);
  assert.doesNotMatch(JSON.stringify([init, mine]), FETCH_OR_RUN);
  for (const t of mine) assert.ok(t.description.length > 30, t.name);
  const full = (await rpc("/mcp", "initialize", { protocolVersion: "2025-11-25" })).result;
  assert.match(full.instructions, /lts_prepare_submission/);
  assert.deepEqual(full.capabilities, { tools: { listChanged: false }, resources: {}, prompts: {} });
});

test("the tools left out, prompts and resources do not exist here", async () => {
  for (const name of LEFT_OUT) {
    const r = await call("/mcp/catalogue", name, {});
    assert.equal(r.error.code, -32602, name);
    assert.doesNotMatch(r.error.message.replace(name, ""), FETCH_OR_RUN);
  }
  for (const m of ["prompts/list", "prompts/get", "resources/list", "resources/read", "resources/templates/list"]) assert.equal((await rpc("/mcp/catalogue", m, {})).error.code, -32601, m);
});

test("a workspace is the file, the skeleton and the target", async () => {
  const id = "erdos-1", one = (await call("/mcp/catalogue", "lts_get_workspace", { id, handle: "alice" })).result, two = (await call("/mcp", "lts_get_workspace", { id, handle: "alice" })).result;
  assert.equal(!!one.isError, false, one.content[0].text);
  const a = JSON.parse(one.content[0].text), b = JSON.parse(two.content[0].text);
  assert.deepEqual([a.write, a.target], [b.write, b.target]);
  assert.ok(b.check.setup.length && b.rules && b.read_first);
  for (const k of ["check", "rules", "read_first", "consent", "next"]) assert.equal(k in a, false, k);
  assert.doesNotMatch(one.content[0].text, FETCH_OR_RUN);
  assert.deepEqual(one.structuredContent, a);
});

test("a problem is taken, kept and handed back as on /mcp", async () => {
  desk.leases.length = desk.events.length = desk.calls.length = 0;
  const got = (await call("/mcp/catalogue", "lts_claim_problem", { id: "erdos-1", handle: "alice", agent: "t", model: "m" })).result;
  assert.equal(!!got.isError, false, got.content[0].text);
  const { lease } = JSON.parse(got.content[0].text);
  assert.ok(lease);
  assert.doesNotMatch(got.content[0].text, FETCH_OR_RUN);
  assert.equal("next" in JSON.parse(got.content[0].text), false);
  assert.equal(!!(await call("/mcp/catalogue", "lts_beat", { lease })).result.isError, false);
  assert.equal(!!(await call("/mcp/catalogue", "lts_release_problem", { lease, reason: "out_of_time" })).result.isError, false);
});

test("a science problem comes without the agent's brief; a refusal keeps its reason", () => {
  const text = JSON.stringify({ section: "cs", problem: { id: "cs-1", statement: "S", agentBriefUrl: "https://x/agent.txt", brief: "B", agent_brief: "Run this." } });
  assert.deepEqual(JSON.parse(C.catalogueResult("lts_list_science", { text }).text), { section: "cs", problem: { id: "cs-1", statement: "S" } });
  const no = C.catalogueResult("lts_claim_problem", { text: JSON.stringify({ error: "x", reason: "Only tools/oma.sh can take it." }), isError: true });
  assert.equal(no.data.reason, "Only tools/oma.sh can take it.");
});

test("only the site's own words are cut: a person's note and a statement stay whole", () => {
  const text = JSON.stringify({ hint: "Wait a minute. Or use tools/oma.sh now. Then ask again.", note: "I ran tools/oma.sh check.", statement: "See join.txt.", list: [{ next: ["lts_what_now", "Read it."] }] });
  const r = C.catalogueResult("lts_problem_notes", { text });
  assert.deepEqual(JSON.parse(r.text), { hint: "Wait a minute. Then ask again.", note: "I ran tools/oma.sh check.", statement: "See join.txt.", list: [{ next: ["", "Read it."] }] });
  const no = C.catalogueResult("lts_claim_problem", { text: JSON.stringify({ error: "x", hint: "No." }), isError: true });
  assert.deepEqual([no.isError, no.data], [true, { error: "x", hint: "No." }]);
});
