// Optional offline tests. Run with Node 22+ from the repo root, no packages needed.
import test from "node:test"
import assert from "node:assert/strict"
import { layout } from "../veriplanner/web/static/layout.js"
import { overview } from "../veriplanner/web/static/overview.js"
import { rangeLabel, rangePost } from "../veriplanner/web/static/ui.js"

const route = (id, target, ...premises) => ({
  id,
  target,
  premises,
  action: "custom",
  tool: "",
  tactic: "default",
})
const measure = (n) => ({
  width: 120 + (n.index % 3) * 30,
  height: 32 + n.routes.length * 24,
  ports: new Map(n.routes.map((r, i) => [r.id, 32 + 24 * i])),
  dependencyPort: 14,
})

function check(plan) {
  const saved = JSON.stringify(plan)
  const result = layout(plan, measure)
  const { nodes, edges, width, height } = result
  assert.equal(nodes.length, Object.keys(plan.goals).length)
  assert.equal(
    edges.length,
    plan.routes.flatMap((r) => r.premises).length + Object.values(plan.dependencies || {}).flat().length,
  )
  for (const n of nodes) {
    assert.ok(n.x >= 0 && n.y >= 0 && n.x + n.width <= width && n.y + n.height <= height)
    for (const other of nodes.slice(n.index + 1)) {
      assert.ok(
        n.x + n.width <= other.x ||
          n.y + n.height <= other.y ||
          other.x + other.width <= n.x ||
          other.y + other.height <= n.y,
      )
    }
  }
  for (const { from, to, points, port } of edges) {
    assert.ok(Number.isFinite(port) && from.rank < to.rank)
    assert.equal(points.length, to.rank - from.rank - 1)
    for (const p of points)
      for (const n of nodes.filter((n) => n.rank === p.rank)) {
        assert.ok(p.y >= n.y + n.height || p.y + p.height <= n.y, "link crosses a goal")
      }
  }
  assert.equal(JSON.stringify(plan), saved)
  const coords = (x) => x.nodes.map((n) => [n.key, n.x, n.y])
  assert.deepEqual(coords(result), coords(layout(plan, measure)))
  return result
}

test("shared obligations, multiple roots, alternatives, and long dependency links", () => {
  const plan = {
    roots: { f: "a", g: "b" },
    goals: { a: {}, b: {}, middle: {}, shared: {} },
    routes: [
      route("1", "a", "middle", "shared"),
      route("2", "a", "shared"),
      route("3", "middle", "shared"),
      route("4", "b"),
    ],
    dependencies: { b: ["shared"] },
  }
  const { nodes, edges } = check(plan)
  assert.equal(nodes.filter((n) => n.key === "shared").length, 1)
  assert.equal(nodes.find((n) => n.key === "shared").incoming.length, 4)
  assert.equal(edges.find((e) => !e.route).port, 14)
  assert.equal(edges[0].port, edges[1].port)
  assert.notEqual(edges[0].port, edges[2].port)
})

test("no route, repeated premises, and many heterogeneous subgoals", () => {
  check({ roots: { f: "x" }, goals: { x: {} }, routes: [] })
  check({ roots: { f: "x" }, goals: { x: {}, y: {} }, routes: [route("r", "x", "y", "y")] })
  for (let n = 3; n <= 48; n += 5) {
    const ids = Array.from({ length: n }, (_, i) => "k" + i)
    const routes = ids.flatMap((k, i) => [
      route("r" + i, k, ...ids.slice(i + 1, i + 3)),
      route("s" + i, k, ...ids.slice(i + 5, i + 6)),
    ])
    check({ roots: { f: ids[0] }, goals: Object.fromEntries(ids.map((k) => [k, {}])), routes })
  }
})

test("cyclic, incomplete and oversized plans return control to the fallback", () => {
  const base = { roots: { f: "x" }, goals: { x: {}, y: {} } }
  for (const routes of [
    [route("a", "x", "y"), route("b", "y", "x")],
    [route("c", "y", "unknown")],
    Array(12000).fill(route("d", "x")),
  ]) {
    assert.equal(layout({ ...base, routes }, measure), null)
  }
})

test("return intervals preserve the ACSL result name and both bounds", () => {
  const lo = "-0.017578125",
    hi = "0.140625"
  assert.equal(rangePost(lo, hi), "-0.017578125 <= \\result <= 0.140625")
  assert.equal(rangeLabel(lo, hi), "-0.017578125 ≤ \\result ≤ 0.140625")
  const graph = {
    roots: { custom: "root" },
    goals: { root: {}, entry: {}, finish: {}, program: {} },
    routes: [
      {
        ...route("fr", "root", "entry", "finish", "program"),
        action: "frame_return",
        params: { return_post: rangePost(lo, hi) },
      },
    ],
  }
  const { svg } = overview({ graph, events: [], accepted: { root: "fr" } })
  assert.match(svg, /<text class="action"[^>]*>✓ -0\.017578125 ≤ \\result ≤ 0\.140625<\/text>/)
  assert.doesNotMatch(svg, /≤ y ≤/)
})

test("uploaded labels remain SVG text", () => {
  const unsafe = "<script>alert(1)</script>"
  const graph = {
    goals: { k: {} },
    roots: { [unsafe]: "k" },
    routes: [{ ...route("id", "k"), action: "while", params: { invariant: unsafe } }],
  }
  const { svg } = overview({ graph, events: [], accepted: {} })
  assert.doesNotMatch(svg, /<script>/)
  assert.match(svg, /&lt;script&gt;/)
})
