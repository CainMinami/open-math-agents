// (LEAN_STATS) lib/jsonrows.ts: the rows of one JSON array read from a byte stream are exactly the rows JSON.parse gives for the whole
// text, however the stream is cut into pieces; a stream that ends before its array does is an error, never a shorter list; a stored
// copy ({"at":…,"value":[…]}) gives its date and must end with its one closing brace.
// Run: node --experimental-strip-types --no-warnings --test tests/json-rows.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import test from "node:test";
const { RowReader, openCopy } = await import("../lib/jsonrows.ts");

let seed = 7;
const rnd = () => { seed = (seed + 0x6d2b79f5) >>> 0; let t = seed; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const int = (n) => Math.floor(rnd() * n);
/** A stream of these bytes in pieces of the given sizes (the last size repeats). */
const stream = (bytes, sizes) => {
  let i = 0, k = 0;
  return new ReadableStream({ pull(c) { if (i >= bytes.length) return c.close(); const n = Math.max(1, sizes[Math.min(k++, sizes.length - 1)]); c.enqueue(bytes.slice(i, i + n)); i += n; } });
};
const enc = (s) => new TextEncoder().encode(s);
const all = async (reader) => { const rows = []; for (let p = await reader.next(); p; p = await reader.next()) rows.push(...p); return rows; };
const HARD = ['a,b', '],[', '"', '\\', '\\"', '{"x":[1,2]}', 'é', '😀 ]}', '\u2028', 'x\ny', '', ' ', 'ends with a backslash \\'];
const value = (depth = 0) => {
  const r = int(depth > 2 ? 5 : 8);
  if (r === 0) return int(2000) - 1000;
  if (r === 1) return HARD[int(HARD.length)] + (int(3) ? "" : HARD[int(HARD.length)]);
  if (r === 2) return null;
  if (r === 3) return int(2) === 0;
  if (r === 4) return rnd() * 1e6;
  if (r === 5) return Array.from({ length: int(4) }, () => value(depth + 1));
  if (r === 6) return Object.fromEntries(Array.from({ length: int(4) }, (_, i) => [HARD[int(HARD.length)] + i, value(depth + 1)]));
  return [HARD[int(HARD.length)], int(9), int(2), null, "2026-12-31T00:00:00.000Z", `g:${int(99999)}#*`];
};

test("the rows are JSON.parse's rows, whatever the pieces", async () => {
  for (let round = 0; round < 400; round++) {
    seed = round + 1;
    const rows = Array.from({ length: int(60) }, () => value());
    const text = round % 5 === 0 ? JSON.stringify(rows, null, 1) : JSON.stringify(rows); // (with and without spaces between the rows)
    const bytes = enc((round % 3 === 0 ? " \n" : "") + text);
    for (const sizes of [[1], [2], [3], [7], [1 + int(40), 1 + int(40), 1 + int(40)], [bytes.length], [1, bytes.length]]) {
      const reader = new RowReader(stream(bytes, sizes).getReader());
      assert.deepEqual(await all(reader), JSON.parse(text), `round ${round}, pieces of ${sizes}`);
      assert.equal(await reader.rest(), "");
      assert.equal(await reader.next(), null);
    }
  }
});

test("a text that ends before its array does throws, wherever it is cut", async () => {
  const text = JSON.stringify([["a.R1.H1", 3, 0, "x]", "2026", null], ["b\"]", 1], { k: [1, 2] }, "last"]);
  const bytes = enc(text);
  for (let cut = 0; cut < bytes.length; cut++) {
    const reader = new RowReader(stream(bytes.slice(0, cut), [5]).getReader());
    await assert.rejects(all(reader), /ends before its array does/, `cut at ${cut}`);
  }
  // (whole: no error)
  assert.equal((await all(new RowReader(stream(bytes, [5]).getReader()))).length, 4);
  // a stream that fails is the stream's error
  const failing = new ReadableStream({ pull(c) { c.error(new Error("network")); } });
  await assert.rejects(all(new RowReader(failing.getReader())), /network/);
});

test("what is not one array is refused", async () => {
  for (const text of ['{"a":1}', '"text"', "12", "null", "[1,2}", "x[1]"]) await assert.rejects(all(new RowReader(stream(enc(text), [3]).getReader())), /not an array|ends before/, text);
  // text after the array is given, up to a limit
  const reader = new RowReader(stream(enc("[1,2] tail"), [4]).getReader());
  assert.deepEqual(await all(reader), [1, 2]);
  assert.equal(await reader.rest(), " tail");
  const long = new RowReader(stream(enc(`[1]${"x".repeat(500)}`), [50]).getReader());
  await all(long);
  await assert.rejects(long.rest(), /text after the array/);
  // bytes that are not UTF-8 are an error, not other characters
  await assert.rejects(all(new RowReader(stream(new Uint8Array([91, 34, 0xff, 34, 93]), [9]).getReader())));
});

test("a long piece is read a part at a time, and nothing of it is lost", async () => {
  const rows = Array.from({ length: 60_000 }, (_, i) => [`oeis-a${i}.R1.H${1 + (i % 4)}`, i % 9, 0, "someone", "2026-12-31T00:00:00.000Z", `g:${i}#*`]);
  const text = JSON.stringify(rows), bytes = enc(`${text}}`);
  assert.ok(bytes.length > 4 * RowReader.AT_ONCE);
  const reader = new RowReader(stream(bytes, [bytes.length]).getReader());
  let n = 0, most = 0;
  for (let p = await reader.next(); p; p = await reader.next()) { assert.deepEqual(p[0], rows[n]); n += p.length; most = Math.max(most, p.length); }
  assert.equal(n, rows.length);
  assert.ok(most < rows.length / 4, `at most ${most} rows at once`);
  assert.equal(await reader.rest(), "}");
  // the array closed in the first part of a long piece: what follows it is still given
  const short = new RowReader(stream(enc(`[1]${" ".repeat(RowReader.AT_ONCE)}}`), [10_000_000]).getReader());
  assert.deepEqual(await all(short), [1]);
  assert.equal((await short.rest(RowReader.AT_ONCE + 8)).trim(), "}");
});

test("a stored copy: its date, its rows, and the brace that ends it", async () => {
  const rows = [["a", 1], ["b", 2]], copy = JSON.stringify({ at: 1767139200000, value: rows });
  for (const sizes of [[1], [9], [copy.length]]) {
    const c = await openCopy(stream(enc(copy), sizes));
    assert.equal(c.at, 1767139200000);
    assert.deepEqual(await all(c.rows), rows);
    assert.equal(await c.rows.rest(), "}");
  }
  // cut before its end: either the rows throw or the brace is missing; never a whole copy
  for (let cut = 0; cut < copy.length; cut++) {
    const c = await openCopy(stream(enc(copy.slice(0, cut)), [4]));
    if (!c) continue;
    let whole = false;
    try { await all(c.rows); whole = await c.rows.rest() === "}"; } catch { whole = false; }
    assert.equal(whole, false, `cut at ${cut}`);
  }
  // what does not begin as a copy does
  for (const text of ["", "[]", '{"value":[],"at":1}', '{"at":"1","value":[]}', '{"at":1.5,"value":[]}', "null"]) assert.equal(await openCopy(stream(enc(text), [64])), null, text);
});

test("a comma without an element and a U+FEFF outside a string are refused, wherever the pieces end", async () => {
  // (each is invalid JSON; a comma separates two elements and nothing else, and JSON has no byte order mark)
  const bad = ["[ ,]", "[,]", "[,[ ],{}]", "[1,,2]", "[1,]", "[1, ]", "[1,2,\n]", "[[1],,[2]]", "[,1]", " [ , 1]", "[\uFEFF1]", "[1,\uFEFF2]", "[1, \uFEFF]", "\uFEFF[1]", "[[1],\uFEFF[2]]"];
  for (const text of bad) {
    assert.throws(() => JSON.parse(text), undefined, text);
    const bytes = enc(text);
    const cuts = [[bytes.length]];
    for (let a = 1; a < bytes.length; a++) { cuts.push([a, bytes.length]); for (let b = 1; a + b < bytes.length; b++) cuts.push([a, b, bytes.length]); }
    for (const sizes of [[1], ...cuts]) {
      await assert.rejects(all(new RowReader(stream(bytes, sizes).getReader())), undefined, `${JSON.stringify(text)} in pieces of ${sizes}`);
      // the same as a stored copy
      await assert.rejects((async () => { const c = await openCopy(stream(enc(`{"at":5,"value":${text}}`), [64, ...sizes])); await all(c.rows); })(), undefined, `copy of ${JSON.stringify(text)}`);
    }
  }
  // (and what is valid stays read: a U+FEFF inside a string, an empty array, spaces around commas)
  for (const text of ['["\uFEFF"]', "[]", " [ ] ", "[ 1 , 2 ]", '[[],{}, "a,b" ]']) {
    const bytes = enc(text);
    for (let a = 1; a <= bytes.length; a++) assert.deepEqual(await all(new RowReader(stream(bytes, [a, 1]).getReader())), JSON.parse(text), `${text} cut at ${a}`);
  }
});
