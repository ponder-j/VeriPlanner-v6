// Offline schema checks shared by local files, JSON mode and the hint editor.
import test from "node:test"
import assert from "node:assert/strict"
import { checkSites, hasHints, parseHints, readHints } from "../veriplanner/web/static/hints.js"

const range = { lower: "-0.1250", upper: "0.125" }
const parse = (ranges) => parseHints(JSON.stringify({ return_ranges: ranges }))
const entry = { function: "f", return_type: "double", clause_count: 4, statements: [] }

test("a file with only return ranges survives import and preserves its decimal strings", async () => {
  const data = {
    function: "f",
    return_ranges: [range, { lower: "0", upper: "1", clauses: [1, 4] }],
  }
  const input = new Blob([JSON.stringify(data)])
  const hints = await readHints(input, "f")
  assert.deepEqual(hints, data)
  assert.ok(hasHints(hints))
  checkSites(hints, entry)
  await assert.rejects(readHints(input, "anotherFunction"))
  assert.equal(hasHints(null), false)
  assert.equal(hasHints({ function: "f", return_ranges: [] }), false)
})

test("bounds are exact inclusive decimal literals, including negative values", () => {
  const a = "0.1" + "0".repeat(59) + "1"
  const b = "0.1" + "0".repeat(59) + "2"
  assert.equal(Number(a), Number(b))
  parse([
    { lower: a, upper: a + "0" },
    { lower: a, upper: b },
    { lower: "-" + b, upper: "-" + a },
  ])
  assert.throws(() => parse([{ lower: b, upper: a }]))
  assert.throws(() => parse([{ lower: "-" + a, upper: "-" + b }]))
  assert.throws(() => parse([{ lower: "9007199254740993", upper: "9007199254740992" }]))
  assert.throws(() =>
    parse([
      { lower: "-0", upper: "1.0" },
      { lower: "0.00", upper: "1", clauses: [1] },
    ]),
  )
  for (const lower of [
    "",
    "0 ",
    "00",
    "01.0",
    "-",
    "+1",
    "1e3",
    ".2",
    "0.",
    "\n1",
    a + "00",
    "y",
    "\\result",
    0,
    null,
  ]) {
    assert.throws(() => parse([{ ...range, lower }]))
  }
})

test("clause ids are unique 1-based positions in the selected contract", () => {
  for (const clauses of [null, "1", [], [0], [1, 1], [2.5], ["1"], [33], [false]]) {
    assert.throws(() => parse([{ ...range, clauses }]))
  }
  const hints = parse([{ ...range, clauses: [5] }])
  assert.throws(() => checkSites(hints, entry))
  assert.throws(() => checkSites(parse([range]), { ...entry, return_type: "void" }))
  checkSites(hints, null)
  checkSites(hints, { ...entry, clause_count: 5 })
})

test("ranges share the workbench candidate limit with cuts and invariants", () => {
  const ranges = Array.from({ length: 16 }, (_, i) => ({ lower: "0", upper: String(i) }))
  const data = {
    return_ranges: ranges,
    cuts: [{ split_index: 1, assertion: "x == 0", invariants: Array(15).fill("x >= 0") }],
  }
  assert.deepEqual(parseHints(JSON.stringify(data)), data)
  data.cuts[0].invariants.push("x > 0")
  assert.throws(() => parseHints(JSON.stringify(data)))
  for (const invalid of [null, {}, [{}], [null], [{ ...range, variable: "x" }], [...ranges, range]]) {
    assert.throws(() => parse(invalid))
  }
})
