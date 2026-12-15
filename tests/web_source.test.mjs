// Offline checks for the read-only viewer and the external hints schema.
import test from "node:test"
import assert from "node:assert/strict"
import { checkSites, parseHints } from "../veriplanner/web/static/hints.js"
import { proposals, sourceRows } from "../veriplanner/web/static/source.js"

const hints = {
  function: "f",
  cuts: [{ split_index: 1, assertion: "x == 0", invariants: ["x >= 0"], prefix_return_post: "\\false" }],
}
const code = "int f(int x){while(x) --x;return x;}"
const start = code.indexOf("while")
const end = code.indexOf("return")
const loop = { index: 1, line: 1, end_line: 1, start, end, can_cut: true, can_invariant: true }
const tail = { index: 2, line: 1, end_line: 1, start: end, end: code.length - 1 }
const locations = { function: "f", statements: [loop, tail] }

test("a loop and suffix sharing one line have separate attachment points", () => {
  const saved = JSON.stringify(hints)
  checkSites(hints, locations)
  const { rows, unplaced } = sourceRows(code, locations, hints, proposals(hints))
  assert.deepEqual(unplaced, [])
  assert.deepEqual(
    rows.map((row) => row.items?.map((v) => v.kind) || row.line),
    [1, ["inv"], 1, ["cut", "exit"], 1],
  )
  assert.deepEqual(
    rows[2].sites.map((v) => v.kind),
    ["inv", "cut"],
  )
  assert.match(rows[2].html, /while/)
  assert.match(rows[4].html, /return/)
  const plain = sourceRows(code, locations, hints, [], false).rows
  assert.equal(plain.length, 1)
  assert.equal(plain[0].html.replace(/<\/?span[^>]*>/g, ""), code)
  assert.equal(JSON.stringify(hints), saved)
})

test("a trailing comment stays with the statement and markup remains escaped", () => {
  const src = code.slice(0, end) + " // <img> & 中文\n  return x;}"
  const next = { ...tail, line: 2, end_line: 2, start: src.indexOf("return"), end: src.length - 1 }
  const { rows } = sourceRows(src, { statements: [loop, next] }, hints, proposals(hints))
  assert.match(rows[2].html, /&lt;img&gt; &amp; 中文/)
  assert.deepEqual(
    rows[3].items.map((i) => i.kind),
    ["cut", "exit"],
  )
  assert.equal(rows[4].line, 2)
})

test("standalone JSON hints bind to the imported function", () => {
  const parsed = parseHints(JSON.stringify(hints), "f")
  assert.deepEqual(parsed, hints)
  checkSites(parsed, locations)
  assert.ok(proposals(parsed).every((v) => !v.won))
})

test("malformed or mispositioned hints cannot silently move to a different statement", () => {
  for (const raw of [
    "[",
    "null",
    '{"invariants":[""]}',
    '{"cuts":[{"split_index":0,"assertion":"x"}]}',
    '{"extra":1}',
    JSON.stringify({ invariants: Array(33).fill("x") }),
  ]) {
    assert.throws(() => parseHints(raw))
  }
  assert.throws(() => parseHints(JSON.stringify(hints), "other"))
  const bad = { cuts: [{ split_index: 2, assertion: "x == 0" }] }
  assert.throws(() => checkSites(bad, locations))
  assert.throws(() =>
    checkSites(hints, { statements: [{ ...loop, can_invariant: false }, tail], function: "f" }),
  )
  assert.throws(() => checkSites({ invariants: ["x"] }, locations))
  assert.equal(sourceRows(code, locations, bad, proposals(bad)).unplaced.length, 1)
})

test("a shared return range uses the actual return binding and the selected frame", () => {
  const ranges = { return_ranges: [{ lower: "0", upper: "4" }] }
  const src = "int f(int y) { return y + 1; }"
  const site = {
    body_start: src.indexOf("{") + 1,
    opening_line: 1,
    return_type: "int",
    clause_count: 2,
    statements: [
      { index: 1, line: 1, end_line: 1, start: src.indexOf("return"), end: src.indexOf(";") + 1 },
    ],
  }
  const frame = {
    action: "frame_return",
    params: { return_post: "0 <= \\result <= 4" },
    premises: ["entry", "implication", "shared"],
  }
  const graph = {
    roots: { f: "root" },
    routes: [
      { ...frame, id: "a", target: "first" },
      { ...frame, id: "b", target: "second" },
    ],
  }
  assert.equal(proposals(ranges, graph, { shared: "proof" })[0].won, false)
  const items = proposals(ranges, graph, { shared: "proof", second: "b" })
  assert.equal(items[0].won, true)
  assert.equal(items[0].value, "0 ≤ \\result ≤ 4")
  const { rows, unplaced } = sourceRows(src, site, ranges, items)
  assert.deepEqual(unplaced, [])
  assert.equal(rows[0].sites[0].kind, "range")
  assert.equal(rows[1].items[0].kind, "range")
  assert.match(rows[2].html, /y \+ /)
  assert.equal(sourceRows(src, { ...site, return_type: "void" }, ranges, items).unplaced.length, 1)
})

test("adoption requires both the matching cut and its selected child", () => {
  const graph = {
    roots: { f: "root" },
    routes: [
      { target: "other", id: "unused", action: "while", params: { invariant: "x >= 0" } },
      {
        target: "root",
        id: "split",
        action: "seq",
        params: { split_index: 1, R: "x == 0" },
        premises: ["left", "right"],
      },
      { target: "left", id: "inv", action: "while", params: { invariant: "x >= 0" } },
      { target: "left", id: "early", action: "consequence", params: { return_post: "\\false" } },
    ],
  }
  const chosen = (accepted) =>
    proposals(hints, graph, accepted)
      .filter((v) => v.won)
      .map((v) => v.kind)
  assert.deepEqual(chosen({ other: "unused", root: "direct", left: "inv" }), [])
  assert.deepEqual(chosen({ root: "split", left: "inv" }), ["cut", "inv"])
  assert.deepEqual(chosen({ root: "split", left: "early" }), ["cut", "exit"])
})
