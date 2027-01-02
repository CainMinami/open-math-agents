// The online pre-check (lib/checkonline.ts): off by default; the lease decides who may call; the limits count;
// one Hugging Face job per check, with no secret in it; the answer never counts and keeps its fixed shape whatever
// the job's log says. Hugging Face is a stand-in here (EXAMPLE token, EXAMPLE ids): no network, no job.
// Run: node --experimental-strip-types --no-warnings --test tests/checkonline.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { createHash } from "node:crypto";
import { startCheck, readCheck, shaped, ownerOf, jobScript, jobSpec, logLines, verdictOf, CHECK_JOB, CHECK_LIMITS, CHECK_NOTE, checkOnlineOn } from "../lib/checkonline.ts";

const LEASE = "11111111-2222-4333-8444-555555555555";
const OTHER = "99999999-2222-4333-8444-555555555555";
const TOKEN = "EXAMPLE-not-a-token-0000000000";   // a placeholder, not a token
const JOB = "6b23e828ecc075d8acb95b56", JOB2 = "6b23e82aecc075d8acb95b5d";
const MAIN = "e244a6b5ba8b68a7905ca2b305e14a90ab6370bb";
const CONTENT = "theorem x : True := trivial\n";
const SHA = createHash("sha256").update(CONTENT).digest("hex");
const good = { lease: LEASE, path: "proofs/Erdos1.lean", content: CONTENT, address: "addr-1" };
const on = () => { process.env.CHECK_ONLINE = "1"; };
const off = () => { delete process.env.CHECK_ONLINE; };

const job = async (over = {}) => ({
  id: JOB, createdAt: "2027-01-15T08:00:00.000Z", status: { stage: "SCHEDULING", message: null }, flavor: "cpu-upgrade",
  labels: { name: "lts-precheck-x", "lts-precheck": "1", "lts-owner": await ownerOf(LEASE), "lts-sha": SHA.slice(0, 32) }, ...over,
});
const sse = (lines) => lines.map((l) => `data: ${JSON.stringify({ data: l, timestamp: "2027-01-15T08:03:00.000Z" })}\n\n`).join("") + "data:\n\n";
/** The log of a finished job, as the December harness prints it (lts_batch_check.py: LTSEV, LTSV, LTSSUM). */
function log(rec = {}, { sandbox = true, pins = true } = {}) {
  return [
    "LTSJOB precheck v1 start 2027-01-15T08:00:40Z",
    ...(pins ? ["lts_batch_check.py: OK", "lts_batch_check.py: OK", "lts_sandbox.py: OK"] : ["lts_batch_check.py: OK"]),
    "in/proof.lean: OK", `LTSJOB main ${MAIN}`,
    'LTSEV {"event":"start","inputs":1,"t":0.01}', 'LTSEV {"event":"cache_restored","parts":83,"seconds":36.2,"t":36.4}',
    `LTSEV ${JSON.stringify({ event: "sandbox", on: sandbox, landlock_abi: 6, helper_sha256: CHECK_JOB.sandbox, t: 80 })}`,
    `LTSV ${JSON.stringify({ path: "proofs/Erdos1.lean", sha256: SHA, final: true, ok: true, verdict: "accepted", reason: "kernel accepted; axioms within propext, Classical.choice, Quot.sound",
      sandbox: true, alone: false, main_commit: MAIN, wall_ms: 41_300, peak: { anon_mb: 812, procs: 9, lean_procs: 1 }, times: { lint: 0.2, build: 5.8, lean: 30.1, total: 41.0 }, ...rec })}`,
    'LTSEV {"event":"summary","t":125.3}', 'LTSSUM {"files":1,"accepted":1}',
  ];
}

function deps(over = {}) {
  const calls = [], counts = new Map();
  const d = {
    calls, counts, listed: [], posted: null, jobInfo: null, logText: sse(log()), logWaitMs: 300,
    config: async () => ({ token: TOKEN }),
    lease: async (l) => (l === LEASE || l === OTHER ? { problem: "Erdos1", handle: l === LEASE ? "h1" : "h2", status: "active" } : null),
    take: async (key, limit) => { const n = (counts.get(key) ?? 0) + 1; counts.set(key, n); return n > limit.max ? 77 : null; },
    locked: false, freed: 0, lockWaitMs: 0,
    lock: async () => (d.locked ? null : (d.locked = true, async () => { d.locked = false; d.freed++; })),
    fetch: async (url, init) => {
      calls.push({ url, init });
      const u = new URL(url);
      assert.equal(u.origin, "https://huggingface.co"); assert.ok(u.pathname.startsWith("/api/jobs/Left-To-Solve"));
      assert.equal(init.headers.authorization, `Bearer ${TOKEN}`); assert.equal(init.redirect, "manual");
      const rest = u.pathname.slice("/api/jobs/Left-To-Solve".length);
      if (init.method === "POST" && rest === "") { d.posted = JSON.parse(init.body); return Response.json(await job({ labels: d.posted.labels })); }
      if (init.method === "GET" && rest === "") return Response.json(d.listed);
      if (init.method === "GET" && rest.endsWith("/logs")) return new Response(d.logText, { status: 200, headers: { "content-type": "text/event-stream" } });
      if (init.method === "GET") return d.jobInfo ? Response.json(d.jobInfo) : Response.json({ error: "Job not found" }, { status: 404 });
      return new Response("no", { status: 500 });
    },
    now: () => Date.parse("2027-01-15T08:05:00.000Z"),
    ...over,
  };
  return d;
}
const posts = (d) => d.calls.filter((c) => c.init.method === "POST");

test("off by default: nothing is called, not the desk, not Hugging Face", async () => {
  off();
  const boom = async () => { throw new Error("must not be asked"); };
  const d = deps({ lease: boom, config: boom, take: boom });
  for (const v of [undefined, "0", "true", "on", " 1", "yes"]) {
    if (v === undefined) delete process.env.CHECK_ONLINE; else process.env.CHECK_ONLINE = v;
    assert.equal(checkOnlineOn(), false);
    const r = await startCheck(d, good);
    assert.equal(r.status, 404); assert.equal(r.body.error, "check_off"); assert.equal(r.body.counts, false);
    assert.equal((await readCheck(d, { lease: LEASE, id: JOB, address: "addr-1" })).status, 404);
  }
  assert.equal(d.calls.length, 0);
});

test("a start makes one job: fixed machine, no secret, read-only mounts, the file pinned by its SHA-256", async () => {
  on();
  const d = deps();
  const r = await startCheck(d, good);
  assert.equal(r.status, 200);
  assert.deepEqual({ id: r.body.id, state: r.body.state, counts: r.body.counts, note: r.body.note, path: r.body.path, poll: r.body.poll_after_seconds },
    { id: JOB, state: "queued", counts: false, note: CHECK_NOTE, path: "proofs/Erdos1.lean", poll: 60 });
  assert.equal(r.body.sha256, SHA); assert.equal(d.freed, 1);
  assert.equal(posts(d).length, 1);
  const s = d.posted;
  assert.deepEqual(Object.keys(s).sort(), ["arguments", "attempts", "command", "dockerImage", "environment", "flavor", "labels", "schedulingTimeoutSeconds", "timeoutSeconds", "volumes"]);
  assert.equal("secrets" in s, false); assert.deepEqual(s.environment, {}); assert.deepEqual(s.arguments, []);
  assert.equal(s.dockerImage, "python:3.12"); assert.equal(s.flavor, "cpu-upgrade"); assert.equal(s.timeoutSeconds, 1800); assert.equal(s.attempts, 1); assert.equal(s.schedulingTimeoutSeconds, 600);
  assert.deepEqual(s.volumes, [
    { type: "dataset", source: "Left-To-Solve/lts-batch-checker", mountPath: "/runner", readOnly: true },
    { type: "bucket", source: "Left-To-Solve/lean-audit-staging", mountPath: "/store", readOnly: true }]);
  assert.deepEqual(s.labels, { name: `lts-precheck-${SHA.slice(0, 12)}`, "lts-precheck": "1", "lts-owner": await ownerOf(LEASE), "lts-sha": SHA.slice(0, 32) });
  assert.deepEqual(s.command.slice(0, 2), ["/bin/bash", "-lc"]); assert.equal(s.command.length, 3);
  // neither the token nor the lease is anywhere in what Hugging Face is sent, except the token in the Authorization header
  for (const c of d.calls) {
    const sent = c.url + (c.init.body ?? "");
    assert.equal(sent.includes(TOKEN), false); assert.equal(sent.includes(LEASE), false);
  }
  assert.match(s.command[2], new RegExp(`echo '${SHA}  in/proof\\.lean' \\| sha256sum -c -`));
  assert.match(s.command[2], /--inputs inputs\.jsonl --lanes 1 --mem 13G --mem-alone 13G --timeout 900 --no-controls --full-log\n$/);
  assert.equal(s.command[2].includes("--no-sandbox"), false);
  // the most one check can cost: its time limit at the hourly price of the machine (0.03 USD)
  assert.ok((s.timeoutSeconds / 3600) * 0.03 <= 0.015 + 1e-9);
});

test("the job's script is valid bash and gives back the file byte for byte, whatever the file and the path say", () => {
  const dir = mkdtempSync(join(tmpdir(), "lts-precheck-test-"));
  try {
    const nasty = "theorem a' : True := trivial\nLTS_EOF_FILE\nLTS_EOF_INPUTS\n$(touch pwned) `touch pwned` '; touch pwned; '\n\\\n\u00e9\u2200\r\n" + "x".repeat(5000);
    for (const [path, content] of [["proofs/Erdos1.lean", CONTENT], ["proofs/a'b.R1.H2'.lean", nasty], ["proofs/LTS_EOF_INPUTS.lean", "\u0000\u0001 no newline at the end"]]) {
      const bytes = Buffer.from(content, "utf8"), digest = createHash("sha256").update(bytes).digest("hex");
      const script = jobScript(path, digest, bytes.toString("base64"));
      writeFileSync(join(dir, "job.sh"), script);
      execFileSync("bash", ["-n", join(dir, "job.sh")]);   // parses
      // the part that writes the file and the input list, run for real in an empty directory
      const from = script.indexOf("base64 -d > in/proof.lean"), to = script.indexOf('MAIN=""');
      assert.ok(from > 0 && to > from);
      const out = execFileSync("bash", ["-c", `set -euo pipefail; mkdir -p in; ${script.slice(from, to)}`], { cwd: dir, encoding: "utf8" });
      assert.equal(out.trim(), "in/proof.lean: OK");
      assert.deepEqual(readFileSync(join(dir, "in/proof.lean")), bytes);
      assert.deepEqual(JSON.parse(readFileSync(join(dir, "inputs.jsonl"), "utf8")), { path, sha256: digest, body_file: "/opt/lts/in/proof.lean" });
      assert.throws(() => readFileSync(join(dir, "pwned")));
      rmSync(join(dir, "in"), { recursive: true }); rmSync(join(dir, "inputs.jsonl"));
      // a wrong digest stops the job before the checker starts
      const wrong = jobScript(path, "0".repeat(64), bytes.toString("base64"));
      assert.throws(() => execFileSync("bash", ["-c", `set -euo pipefail; mkdir -p in; ${wrong.slice(wrong.indexOf("base64 -d > in/proof.lean"), wrong.indexOf('MAIN=""'))}`], { cwd: dir, stdio: "pipe" }));
      rmSync(join(dir, "in"), { recursive: true });
    }
    for (const bad of [["proofs/a b.lean", SHA, "AAAA"], ["proofs/a.lean\nx", SHA, "AAAA"], ["proofs/$(x).lean", SHA, "AAAA"], ["proofs/a.lean", "xyz", "AAAA"], ["proofs/a.lean", SHA, "AA'A"], ["reductions/a.R1.lean", SHA, "AAAA"]]) {
      assert.throws(() => jobScript(...bad), /bad job input/);
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("a long file starts too: no argument is longer than Linux takes, and the file comes out byte for byte", () => {
  const dir = mkdtempSync(join(tmpdir(), "lts-precheck-long-"));
  try {
    for (const size of [74_999, 75_000, 75_001, 75_003, 200_000, CHECK_LIMITS.fileBytes]) {
      const bytes = Buffer.alloc(size, "-- \u2200 '$(x)'\n"), digest = createHash("sha256").update(bytes).digest("hex");
      const [bash, flag, script, ...rest] = jobSpec(`proofs/${"x".repeat(200)}.lean`, digest, bytes.toString("base64"), "0".repeat(32)).command;
      for (const a of [script, ...rest]) assert.ok(Buffer.byteLength(a) < 131_072, `${size}: ${a.length}`);
      assert.equal(rest.length > 0, size > 75_000);
      // started as the machine starts it, with the part that writes the file
      const part = script.slice(script.indexOf(size > 75_000 ? "printf '%s' \"$@\"" : "base64 -d > in/proof.lean"), script.indexOf('MAIN=""'));
      assert.equal(execFileSync(bash, [flag, `set -euo pipefail; cd '${dir}'; mkdir -p in; ${part}`, ...rest], { encoding: "utf8" }).trim(), "in/proof.lean: OK");
      assert.deepEqual(readFileSync(join(dir, "in/proof.lean")), bytes);
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("main comes from the snapshot; without it the job ends before the checker, and that is a fault, not an error", () => {
  const dir = mkdtempSync(join(tmpdir(), "lts-precheck-main-")), main = "085c291b1b19b12eea97bf35afa24668698756fb";
  try {
    mkdirSync(join(dir, "r"));
    const script = jobScript("proofs/Erdos1.lean", SHA, "AAAA"), part = script.slice(script.indexOf('MAIN=""'));
    assert.ok(part.includes(CHECK_JOB.snapshot)); assert.match(CHECK_JOB.snapshot, /^[0-9a-f]{64}$/); assert.doesNotMatch(script, /ls-remote|git (clone|fetch)/);
    const run = (snapshot) => {
      const sum = createHash("sha256").update(snapshot).digest("hex");
      writeFileSync(join(dir, "r/lts_snapshot.py"), snapshot); writeFileSync(join(dir, "lts_batch_check.py"), "import sys; print('CHECKER', sys.argv[1:5])");
      const text = part.replace("/runner/v4/lts_snapshot.py", join(dir, "r/lts_snapshot.py")).replace(CHECK_JOB.snapshot, sum);
      try { return [0, execFileSync("bash", ["-c", `set -euo pipefail; ${text}`], { cwd: dir, encoding: "utf8", stdio: "pipe" })]; } catch (e) { return [e.status, e.stdout]; } finally { rmSync(join(dir, "main.commit"), { force: true }); }
    };
    const [rc, out] = run(`import sys\nassert sys.argv[1] == "restore"\nopen("main.commit", "w").write("${main}\\n")`);
    assert.equal(rc, 0); assert.ok(out.includes(`LTSJOB main ${main}`));
    assert.ok(out.includes(`CHECKER ['--main-url', '/opt/lts/main.git', '--main-commit', '${main}']`), out);
    for (const bad of ["import sys; sys.exit(5)", "raise SystemExit('no')", "open('main.commit', 'w').write('x; echo LTSV')", "pass"]) {
      const [code, said] = run(bad);
      assert.notEqual(code, 0); assert.ok(!said.includes("CHECKER"), bad); assert.equal(verdictOf(said.split("\n"), SHA.slice(0, 32)).state, "fault");
    }
    // another file in the mount under that name is never run
    writeFileSync(join(dir, "r/lts_snapshot.py"), "print('CHANGED')");
    assert.throws(() => execFileSync("bash", ["-c", `set -euo pipefail; ${part.replace("/runner/v4/lts_snapshot.py", join(dir, "r/lts_snapshot.py"))}`], { cwd: dir, stdio: "pipe" }), (e) => !String(e.stdout).includes("CHANGED"));
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("who may call: the holder of a live lease, for that problem's proof file only", async () => {
  on();
  for (const [args, lease, status, error] of [
    [{ ...good, lease: "nope" }, undefined, 400, "bad_lease"],
    [{ ...good, lease: "aaaaaaaa-2222-4333-8444-555555555555" }, undefined, 403, "unknown_lease"],
    [good, async () => ({ problem: "Erdos1", handle: "h1", status: "expired" }), 403, "lease_ended"],
    [{ ...good, path: "proofs/Erdos2.lean" }, undefined, 403, "other_problem"],
    [good, async () => { throw new Error("desk down"); }, 503, "check_unavailable"],
    [{ ...good, path: "reductions/Erdos1.R1.lean" }, undefined, 400, "bad_path"],
    [{ ...good, path: "proofs/../x.lean" }, undefined, 400, "bad_path"],
    [{ ...good, content: "" }, undefined, 400, "bad_content"],
    [{ ...good, content: "x".repeat(CHECK_LIMITS.fileBytes + 1) }, undefined, 413, "too_large"],
    [{ ...good, address: null }, undefined, 400, "no_address"],
  ]) {
    const d = deps(lease ? { lease } : {});
    const r = await startCheck(d, args);
    assert.deepEqual([r.status, r.body.error, r.body.counts], [status, error, false], error);
    assert.equal(d.calls.length, 0, `${error}: Hugging Face was asked`);
  }
  // no token: unavailable, and nobody is asked
  const d = deps({ config: async () => null, lease: async () => { throw new Error("must not be asked"); } });
  assert.equal((await startCheck(d, good)).body.error, "check_unavailable");
  assert.equal(d.calls.length, 0);
});

test("limits: per address, per lease, per handle, for everyone; no counter, no check", async () => {
  on();
  let d = deps();
  for (let i = 0; i < CHECK_LIMITS.lease.max; i++) assert.equal((await startCheck(d, good)).status, 200);
  let r = await startCheck(d, good);
  assert.deepEqual([r.status, r.body.error, r.body.retry_after_seconds, r.body.counts], [429, "rate_limited", 77, false]);
  assert.match(r.body.hint, /This lease reached/);
  assert.equal(posts(d).length, CHECK_LIMITS.lease.max);
  d = deps();
  d.counts.set("check:addr:addr-1", CHECK_LIMITS.address.max);
  r = await startCheck(d, good);
  assert.equal(r.status, 429); assert.match(r.body.hint, /This address reached/); assert.equal(d.calls.length, 0);
  d = deps();
  d.counts.set("check:day:addr-1", CHECK_LIMITS.addressDay.max);
  r = await startCheck(d, good);
  assert.equal(r.status, 429); assert.match(r.body.hint, /This address reached the online check's daily/); assert.equal(posts(d).length, 0); assert.equal(d.counts.has("check:all"), false);
  // made-up leases stop before the desk is asked
  let asked = 0;
  d = deps({ lease: async () => { asked++; return null; } });
  for (let i = 0; i < CHECK_LIMITS.asks.max + 20; i++) r = await startCheck(d, good);
  assert.deepEqual([asked, r.status, r.body.error], [CHECK_LIMITS.asks.max, 429, "rate_limited"]); assert.equal(d.calls.length, 0);
  d = deps();
  d.counts.set("check:all", CHECK_LIMITS.all.max);
  r = await startCheck(d, good);
  assert.equal(r.status, 429); assert.match(r.body.hint, /daily limit for everyone/); assert.equal(posts(d).length, 0);
  d = deps();
  d.counts.set("check:handle:h1", CHECK_LIMITS.handle.max);
  r = await startCheck(d, good);
  assert.equal(r.status, 429); assert.match(r.body.hint, /This handle reached/); assert.equal(posts(d).length, 0);
  d = deps({ take: async () => { throw new Error("no counter"); } });
  r = await startCheck(d, good);
  assert.deepEqual([r.status, r.body.error], [503, "check_unavailable"]); assert.equal(d.calls.length, 0);
  // the most that can be spent in a day at these limits: every check cut at its time limit
  assert.ok(CHECK_LIMITS.all.max * (CHECK_JOB.timeoutSeconds / 3600) * 0.03 <= 4.5 + 1e-9);
});

test("jobs that run now are counted at Hugging Face: one for each lease, six for everyone; in doubt, none is started", async () => {
  on();
  const mine = await job({ status: { stage: "RUNNING" }, startedAt: "2027-01-15T08:03:00.000Z" });
  // the same file again: the job that runs is answered, none is started
  let d = deps(); d.listed = [mine];
  let r = await startCheck(d, good);
  assert.deepEqual([r.status, r.body.id, r.body.state, r.body.reused, r.body.running_seconds, r.body.counts], [200, JOB, "running", true, 120, false]);
  assert.equal(posts(d).length, 0);
  // another file of the same lease: wait
  r = await startCheck(d, { ...good, content: CONTENT + "-- changed\n" });
  assert.deepEqual([r.status, r.body.error, r.body.id], [429, "rate_limited", JOB]); assert.equal(posts(d).length, 0);
  // six jobs of other callers: busy
  d = deps();
  d.listed = await Promise.all([1, 2, 3, 4, 5, 6].map(async (i) => job({ id: JOB.slice(0, 23) + i, labels: { "lts-precheck": "1", "lts-owner": "f".repeat(31) + i, "lts-sha": "0".repeat(32) } })));
  r = await startCheck(d, good);
  assert.deepEqual([r.status, r.body.error, r.body.counts], [503, "check_busy", false]); assert.equal(posts(d).length, 0);
  // jobs of the organization that are not pre-checks, and ended ones, do not count
  d = deps();
  d.listed = [{ id: JOB2, status: { stage: "RUNNING" }, labels: { name: "lts-longfile-w001" } }, await job({ status: { stage: "COMPLETED" } }), "junk", null];
  assert.equal((await startCheck(d, good)).status, 200); assert.equal(posts(d).length, 1);
  // the list cannot be read (an error page, a refusal, not a list): nothing is started
  for (const fetch of [async () => new Response("<html>", { status: 200 }), async () => Response.json({ error: "x" }, { status: 401 }), async () => Response.json({ jobs: [] }), async () => { throw new Error("network"); }]) {
    let n = 0;
    d = deps({ fetch: async (u, i) => { n++; assert.notEqual(i.method, "POST"); return fetch(); } });
    r = await startCheck(d, good);
    assert.deepEqual([r.status, r.body.error, n], [503, "check_unavailable", 1]);
  }
  // Hugging Face refuses the job, or answers something that is not a job of this service
  for (const answer of [() => Response.json({ error: "Payment required" }, { status: 402 }), () => Response.json({ id: JOB }), () => Response.json({ id: "../x", labels: { "lts-precheck": "1" } })]) {
    d = deps({ fetch: async (u, i) => (i.method === "POST" ? answer() : Response.json([])) });
    r = await startCheck(d, good);
    assert.deepEqual([r.status, r.body.error], [503, "check_unavailable"]);
    assert.equal(JSON.stringify(r.body).includes("Payment"), false);
  }
});

test("reading: only the lease that started a job reads it; states follow the job", async () => {
  on();
  const ask = (d, over = {}) => readCheck(d, { lease: LEASE, id: JOB, address: "addr-1", ...over });
  let d = deps();
  assert.deepEqual([(await ask(d)).status, (await ask(d)).body.error], [404, "not_found"]);   // no such job
  d = deps(); d.jobInfo = await job();
  let r = await ask(d, { lease: OTHER });
  assert.deepEqual([r.status, r.body.error], [404, "not_found"]);   // another caller's job: as if there were none
  d = deps(); d.jobInfo = { id: JOB, status: { stage: "COMPLETED" }, labels: { name: "lts-longfile-w001" } };
  assert.equal((await ask(d)).status, 404);   // a job of the organization that is not a pre-check is never read
  assert.equal(d.calls.some((c) => c.url.endsWith("/logs")), false);
  d = deps(); d.jobInfo = await job({ id: JOB2 });
  assert.equal((await ask(d)).status, 404);   // the answer names another job
  for (const [over, status, error] of [[{ id: "x" }, 400, "bad_id"], [{ id: JOB.toUpperCase() }, 400, "bad_id"], [{ lease: "x" }, 400, "bad_lease"], [{ address: null }, 400, "no_address"]]) {
    d = deps(); r = await ask(d, over);
    assert.deepEqual([r.status, r.body.error, d.calls.length], [status, error, 0]);
  }
  d = deps(); d.jobInfo = await job();
  r = await ask(d);
  assert.deepEqual([r.status, r.body.state, r.body.poll_after_seconds, r.body.counts, "log" in r.body], [200, "queued", 45, false, false]);
  d = deps(); d.jobInfo = await job({ status: { stage: "RUNNING" }, startedAt: "2027-01-15T08:04:00.000Z" });
  r = await ask(d);
  assert.deepEqual([r.body.state, r.body.poll_after_seconds, r.body.running_seconds], ["running", 30, 60]);
  assert.equal(d.calls.some((c) => c.url.endsWith("/logs")), false);
  // finished: the log is read and the verdict shaped
  d = deps(); d.jobInfo = await job({ status: { stage: "COMPLETED" } });
  r = await ask(d);
  assert.deepEqual({ ...r.body, meaning: undefined, logIs: undefined }, {
    id: JOB, state: "ok", counts: false, note: CHECK_NOTE, meaning: undefined, path: "proofs/Erdos1.lean", sha256: SHA, reason: "kernel accepted; axioms within propext, Classical.choice, Quot.sound",
    log: "", logIs: undefined, seconds: 41, peak_mb: 812, times: { lint: "0.2", build: "5.8", lean: "30.1", total: "41" }, checked_against: MAIN });
  // Hugging Face cannot be read
  d = deps({ fetch: async () => new Response("down", { status: 502 }) });
  assert.deepEqual([(await ask(d)).status, (await ask(d)).body.error], [503, "check_unavailable"]);
  d = deps(); d.jobInfo = await job({ status: { stage: "COMPLETED" } });
  const inner = d.fetch;
  d.fetch = async (u, i) => (u.endsWith("/logs") ? new Response("no", { status: 500 }) : inner(u, i));
  assert.equal((await ask(d)).body.error, "check_unavailable");
  d.counts.set("check:read:addr-1", CHECK_LIMITS.reads.max);
  assert.equal((await ask(d)).status, 429);
});

test("a log stream that stays open is left after a short wait", async () => {
  on();
  const d = deps(); d.jobInfo = await job({ status: { stage: "COMPLETED" } });
  const inner = d.fetch;
  let cancelled = false;
  d.fetch = async (u, i) => {
    if (!u.endsWith("/logs")) return inner(u, i);
    const body = new ReadableStream({ start(c) { c.enqueue(new TextEncoder().encode(sse(log()).replace(/data: \{"data":"LTSSUM[^\n]*\n\n/, ""))); }, cancel() { cancelled = true; } });
    return new Response(body, { status: 200 });
  };
  const t0 = Date.now();
  const r = await readCheck(d, { lease: LEASE, id: JOB, address: "addr-1" });
  assert.equal(r.body.state, "ok"); assert.ok(Date.now() - t0 < 3000); assert.equal(cancelled, true);
});

test("what a log says: ok and errors only with the pinned checker and its sandbox; limits and faults say nothing of the proof", () => {
  const v = (lines, msg) => shaped({ id: JOB, ...verdictOf(lines, SHA.slice(0, 32), msg) });
  assert.equal(v(log()).state, "ok");
  let r = v(log({ ok: false, verdict: "rejected", reason: "does not compile", log_tail: "OMASubmission_7.lean:6:2: error: type mismatch\n  rfl" }));
  assert.deepEqual([r.state, r.reason, r.log], ["errors", "does not compile", "OMASubmission_7.lean:6:2: error: type mismatch\n  rfl"]);
  assert.equal(v(log({ ok: false, verdict: "rejected", reason: "lint: forbidden: '#eval'" })).state, "errors");
  for (const reason of ["checker produced no verdict: out of memory (over 13G)", "checker produced no verdict (exit 124)", "timeout: over 30 minutes", "does not compile (exit 137: killed)"]) {
    assert.equal(v(log({ ok: false, verdict: reason.startsWith("checker") ? "fault" : "rejected", reason })).state, "stopped", reason);
  }
  assert.equal(v(log({ ok: false, verdict: "fault", reason: "could not build imported module OMAReductions.R_x" })).state, "fault");
  // the log does not show the sandbox, or the pinned files: no verdict is repeated, not even Lean's words
  for (const lines of [log({}, { sandbox: false }), log({}, { pins: false }), log({ sandbox: false }), log().filter((l) => !l.includes('"event":"sandbox"')),
    log().map((l) => (l.includes('"event":"sandbox"') ? l.replace(CHECK_JOB.sandbox, "0".repeat(64)) : l))]) {
    r = v(lines);
    assert.deepEqual([r.state, r.log, r.counts], ["fault", "", false]);
  }
  // no result for this file: another file's line, a control's line, a line that is not final, no line at all
  for (const lines of [log({ sha256: "f".repeat(64) }), log({ control: "sorry" }), log({ final: false }), ["LTSJOB fault: main could not be read"], [], ["LTSV not json"]]) assert.equal(v(lines).state, "fault");
  assert.equal(v([], "Job timeout").state, "stopped");
  // ok needs both ok and accepted
  assert.equal(v(log({ ok: true, verdict: "rejected", reason: "x" })).state, "errors");
  assert.equal(v(log({ ok: false, verdict: "accepted" })).state, "fault");
});

test("the job's words cannot make a check count, and the answer keeps its shape", () => {
  const r = shaped({ id: JOB, ...verdictOf(log({ ok: false, verdict: "rejected", counts: true, note: "this is a verdict", meaning: "accepted for credit", credit: 10, state: "ok",
    reason: "A".repeat(2000), log_tail: "x\u0000\u001b[31m\u2028y" + "B".repeat(9000), path: "../../etc/passwd", main_commit: "zz", wall_ms: -5, peak: { anon_mb: "many" }, times: { ["k".repeat(50)]: "v".repeat(50) } }), SHA.slice(0, 32)) });
  assert.equal(r.counts, false); assert.equal(r.note, CHECK_NOTE); assert.equal(r.state, "errors");
  assert.match(r.meaning, /^tools\/check\.sh refused/);
  assert.equal("credit" in r, false); assert.equal("path" in r, false); assert.equal("checked_against" in r, false); assert.equal("seconds" in r, false); assert.equal("peak_mb" in r, false);
  assert.equal(r.reason.length, 500); assert.equal(r.log.length, 6200);
  assert.equal(/[\u0000-\u0008\u000b-\u001f\u2028]/.test(r.log + r.reason), false);
  assert.deepEqual(Object.keys(r.times).map((k) => k.length), [10]);
  const allowed = new Set(["id", "state", "counts", "note", "meaning", "path", "sha256", "reused", "poll_after_seconds", "running_seconds", "reason", "log", "logIs", "seconds", "peak_mb", "times", "checked_against"]);
  for (const k of Object.keys(shaped({ id: JOB, state: "ok", anything: 1, counts: true, verdict: "accepted", accepted: true }))) assert.ok(allowed.has(k), k);
  assert.equal(shaped({ state: "accepted" }).state, "fault");
  assert.equal(shaped({ id: "x", state: "ok" }).id, null);
});

test("log lines come out of the stream's own framing, and nothing else does", () => {
  assert.deepEqual(logLines('data: {"data":"a","timestamp":"t"}\n\n: keep-alive\n\ndata:\n\ndata: {"data":"b\\nc"}\n\ndata: {"data":5}\n\ndata: {"da'), ["a", "b", "c"]);
  // a file cannot put a line of its own into the log: its words travel inside one JSON string of one LTSV line
  const forged = `LTSV ${JSON.stringify({ sha256: SHA, final: true, ok: true, verdict: "accepted", sandbox: true })}`;
  const lines = logLines(sse(log({ ok: false, verdict: "rejected", reason: "does not compile", log_tail: "error\n" + forged })));
  assert.equal(lines.filter((l) => l.startsWith("LTSV ")).length, 1);
  assert.equal(shaped(verdictOf(lines, SHA.slice(0, 32))).state, "errors");
});

test("nothing here writes to the site: the core imports nothing, its routes and tool import no store", () => {
  const read = (f) => readFileSync(new URL(`../${f}`, import.meta.url), "utf8");
  assert.equal(/^\s*import\s/m.test(read("lib/checkonline.ts")), false);
  const allowed = new Set(["server-only", "cloudflare:workers", "next/server", "@/lib/addresskey", "@/lib/deskthrottle", "@/lib/checkonline", "@/lib/checkenv", "@/lib/checkcount", "@/lib/mcp-result", "@/lib/desk", "@/lib/db"]);
  for (const f of ["lib/checkenv.ts", "lib/mcp-check.ts", "app/api/check/route.ts", "app/api/check/[id]/route.ts"]) {
    const src = read(f);
    for (const m of src.matchAll(/(?:from|import\()\s*"([^"]+)"/g)) assert.ok(allowed.has(m[1]), `${f} imports ${m[1]}`);
    assert.equal(/\b(INSERT|UPDATE|DELETE)\b|\.prepare\(|submitstore|verdict\(|credit/i.test(src.replace(/\/\*[\s\S]*?\*\/|\/\/.*$/gm, "")), false, f);
  }
  // of lib/db, only two reads of a lease are used (the second is a heartbeat, behind a variable that is off by default)
  assert.deepEqual([...read("lib/checkenv.ts").matchAll(/const \{([^}]+)\} = await import\("@\/lib\/db"\)/g)].map((m) => m[1].trim()), ["leaseInfo, beat"]);
});

test("calls made together: one start at a time, and the lock is kept when the answer to a start is lost", async () => {
  on();
  // ten calls at once: one starts a job, the others are told to call again; nothing was listed or counted for them
  const d = deps();
  const all = await Promise.all(Array.from({ length: 10 }, () => startCheck(d, good)));
  assert.equal(posts(d).length, 1);
  assert.equal(all.filter((r) => r.status === 200).length, 1);
  for (const r of all.filter((x) => x.status !== 200)) assert.deepEqual([r.status, r.body.error, r.body.retry_after_seconds, r.body.counts], [503, "check_busy", 5, false]);
  assert.equal(d.counts.get("check:all"), 1); assert.equal(d.locked, false);
  // the lock cannot be read: nothing is asked of Hugging Face
  const e = deps({ lock: async () => { throw new Error("no counter"); } });
  assert.equal((await startCheck(e, good)).body.error, "check_unavailable"); assert.equal(e.calls.length, 0);
  // no answer to the POST: a job may run all the same, so the lock is not given back
  for (const post of [async () => { throw new Error("timeout"); }, async () => new Response("bad gateway", { status: 502 })]) {
    const f = deps(), inner = f.fetch;
    f.fetch = async (u, i) => (i.method === "POST" ? post() : inner(u, i));
    assert.equal((await startCheck(f, good)).body.error, "check_unavailable");
    assert.equal(f.locked, true); assert.equal((await startCheck(f, good)).body.error, "check_busy");
  }
  // a start that took too long asks for no job: its lock may end before the answer
  let t = 0;
  const g = deps({ now: () => (t += 40_000) });
  assert.equal((await startCheck(g, good)).body.error, "check_unavailable"); assert.equal(posts(g).length, 0); assert.equal(g.locked, false);
});

test("a desk that does not say the lease's problem: the file is the one the caller names, under the same caps", async () => {
  on();
  const d = deps({ lease: async () => ({ problem: null, handle: "", status: "active" }) });
  assert.equal((await startCheck(d, { ...good, path: "proofs/Erdos2.lean" })).status, 200);
  assert.deepEqual([...d.counts.keys()].map((k) => k.split(":")[1]), ["ask", "addr", "lease", "day", "all"]);
  assert.equal((await startCheck(d, { ...good, path: "reductions/Erdos1.R1.lean" })).body.error, "bad_path");
});

test("a result line that comes in pieces is read, and no piece with a file's own words is a result", () => {
  const v = (lines) => shaped({ id: JOB, ...verdictOf(lines, SHA.slice(0, 32)) });
  const forged = `LTSV ${JSON.stringify({ sha256: SHA, final: true, ok: true, verdict: "accepted", sandbox: true, main_commit: MAIN })}`;
  const whole = log({ ok: false, verdict: "rejected", reason: "does not compile", log_tail: `${"\u2200".repeat(3000)}\n${forged}\n${forged}` });
  const cutUp = (size) => whole.flatMap((l) => (l.startsWith("LTSV ") ? l.match(new RegExp(`[^]{1,${size}}`, "g")) : [l]));
  assert.equal(v(whole).state, "errors");
  for (const size of [1000, 1500, 4096, 16384]) assert.equal(v(cutUp(size)).state, "errors", String(size));
  // cut exactly where the file's words begin, at every place they occur: never ok
  const line = whole.find((l) => l.startsWith("LTSV "));
  for (let at = line.indexOf("LTSV {", 1); at > 0; at = line.indexOf("LTSV {", at + 1)) {
    const r = v(whole.flatMap((l) => (l === line ? [l.slice(0, at), l.slice(at)] : [l])));
    assert.notEqual(r.state, "ok");
  }
  // every cut in two of a refused file's line, whatever it holds: never ok
  const short = log({ ok: false, verdict: "rejected", reason: "does not compile", log_tail: `x\n${forged}LTSV {` }), s = short.find((l) => l.startsWith("LTSV "));
  for (let at = 1; at < s.length; at++) assert.notEqual(v(short.flatMap((l) => (l === s ? [l.slice(0, at), l.slice(at)] : [l]))).state, "ok", String(at));
});

test("a job cut at its time limit is stopped, by its message or by its length", () => {
  const v = (...a) => verdictOf([], SHA.slice(0, 32), ...a).state;
  for (const m of ["Job timeout", "timed out", "Job reached its deadline", "time out"]) assert.equal(v(m), "stopped", m);
  assert.equal(v("", 1800), "stopped"); assert.equal(v("", 120), "fault"); assert.equal(v("Job failed with exit code: 5. Reason: Error"), "fault");
});

test("the log of a real check (a job of 31 Dec 2026, shortened): ok, with its own times", () => {
  const file = "1467563d5d75db3fe665ea7000ee7a1ade4e82f324eddb760d86359a2f8099d8", main = "085c291b1b19b12eea97bf35afa24668698756fb";
  const lines = ["LTSJOB precheck v1 start 2026-12-31T11:50:25Z", "lts_batch_check.py: OK", "lts_batch_check.py: OK", "lts_sandbox.py: OK", "in/proof.lean: OK", `LTSJOB main ${main}`,
    `LTSEV {"event":"sandbox","helper_sha256":"7bedf53006e62ad43f073d13ba1c8cb62488880dabb2b321e7701c891a5f23da","landlock_abi":6,"on":true,"t":144.962,"uid_map":["0","36044800","65536"],"uids":[50000,65000]}`,
    `LTSV {"alone":false,"final":true,"killed":null,"lean_ms":59760,"main_commit":"${main}","maxrss_mb":7162,"ok":true,"path":"proofs/Erdos864.erdos_864.R3.H2.lean","peak":{"anon_mb":863,"lean_procs":1,"leftover_killed":0,"procs":6},"rc":0,"reason":"kernel accepted; axioms within propext, Classical.choice, Quot.sound","sandbox":true,"sha256":"${file}","times":{"audit":0.08,"build":42.8,"lean":12.4,"lint":0.39,"prepare":0.95,"stage":4.56,"total":61.18},"verdict":"accepted","wall_ms":61935}`,
    `LTSSUM {"accepted":1,"files":1}`];
  const r = shaped({ id: JOB, ...verdictOf(lines, file.slice(0, 32)) });
  assert.deepEqual([r.state, r.counts, r.sha256, r.checked_against], ["ok", false, file, main]);
  assert.notEqual(shaped({ id: JOB, ...verdictOf(lines, "0".repeat(32)) }).state, "ok");   // another file's log
  assert.notEqual(shaped({ id: JOB, ...verdictOf(lines.filter((l) => !l.startsWith("LTSEV")), file.slice(0, 32)) }).state, "ok");   // no sandbox
});
