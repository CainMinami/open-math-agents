import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";

test("join keeps the existing wiki routes and negotiates private Lean steps", () => {
  const join = readFileSync(new URL("../lib/join.ts", import.meta.url), "utf8");
  const section = join.slice(join.indexOf('"lean_run"'),join.indexOf("3. When the attempt ends"));
  assert.match(section,/metadata_source/);
  assert.match(section,/mathlib_commit/);
  assert.match(section,/harness_version/);
  assert.match(section,/api\/attempt\/repair/);
  assert.match(section,/"fixed":/);
  assert.match(section,/Only if the opening response has "lean_steps":1/);
  assert.match(section,/omit fixed, set result to "failed"/);
  assert.match(section,/parent_step_id/);
  assert.match(section,/goal_before, goal_after, hypotheses/);
  assert.match(section,/Omit unknowns, secrets/);
  assert.doesNotMatch(section,/api\/retrieve|api\/solve-context/);
});
