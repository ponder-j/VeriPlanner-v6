import test from "node:test"
import assert from "node:assert/strict"
import { toolRows, poolSummary } from "../veriplanner/web/static/portfolio.js"
import { overview } from "../veriplanner/web/static/overview.js"
import { viewKind } from "../veriplanner/web/static/graph.js"
import { state } from "../veriplanner/web/static/ui.js"

const config = {
  tools: ["a", "b", "c"],
  rules: ["direct", "domain"],
  recipes: {},
  max_slots: 2,
  max_mem_mb: 4096,
}
const catalog = { ...config, recipes: { a: ["default", "special"], domain: ["math"] } }
const leaf = (tool, target, tactic = "default") => ({
  id: [tool, target, tactic].join("/"),
  action: "verify",
  target,
  tool,
  tactic,
  premises: [],
})

test("an explicit tool/rule/recipe restriction is never presented as a full pool", () => {
  assert.match(poolSummary(config, catalog), /全量候选.*3 项工具.*2 类规则.*3 项策略/)
  assert.match(poolSummary({ ...config, recipes: { a: ["default"] } }, catalog), /手动配置.*2 项策略/)
  assert.match(poolSummary({ ...config, tools: ["a"] }, catalog), /手动配置/)
  assert.match(poolSummary({ ...config, rules: ["direct"] }, catalog), /手动配置/)
})

test("candidate counts distinguish tools, targets, attempts and audited winners", () => {
  const attempts = [leaf("a", "root"), leaf("a", "root", "special"), leaf("b", "child")]
  const graph = {
    routes: [...attempts, { action: "seq", id: "merge", tool: "", target: "root" }],
    filtered: { c: { fragment: 1, precision: 3 } },
  }
  const events = attempts
    .slice(0, 2)
    .map((r, i) => ({ ...r, route: r.id, verdict: i ? "PROVED" : "UNKNOWN" }))
  const rows = toolRows(graph, config, events, {}, { b: [1, 8192] })
  assert.equal(rows[0].targets, 1)
  assert.equal(rows[0].options.length, 2)
  assert.equal(rows[0].attempts.length, 2)
  assert.equal(rows[0].wins.length, 0)
  assert.equal(rows[1].status, "资源不足")
  assert.equal(rows[2].status, "不适用")
  assert.equal(rows[2].blocked, 4)
  assert.equal(toolRows(graph, config, events, { root: attempts[1].id })[0].wins.length, 1)
})

test("folding never removes structural connectors or loses the identifying winner", () => {
  const routes = [
    {
      id: "seq",
      target: "root",
      action: "seq",
      premises: ["first", "last"],
      params: { split_index: 1, R: "a>=1" },
    },
  ]
  for (const key of ["first", "last", "root"])
    for (let i = 0; i < 10; i++) routes.push(leaf("s" + i, key))
  const graph = { goals: { root: {}, first: {}, last: {} }, roots: { f: "root" }, routes }
  const st = { graph, events: [], accepted: {} }
  const before = overview(st)
  assert.equal((before.svg.match(/data-options="10"/g) || []).length, 3)
  const winner = "s8/first/default"
  const final = overview({ ...st, accepted: { root: "seq", first: winner } })
  assert.equal(final.height, before.height)
  assert.match(final.svg, /✓ s8/)
  assert.equal((final.svg.match(/data-level="2"/g) || []).length, 2)
  assert.equal(graph.routes.length, 31)
})

test("mixed proof retains both the whole map and an explicitly labelled range projection", (t) => {
  const saved = { graph: state.graph, config: state.config }
  t.after(() => Object.assign(state, saved))
  state.config = { hints: { return_ranges: [{ lower: "0", upper: "4" }] } }
  state.graph = {
    roots: { g: "root" },
    goals: { root: {}, entry: {}, exit: {}, actual: {} },
    routes: [
      leaf("a", "root"),
      {
        target: "root",
        id: "range",
        action: "frame_return",
        premises: ["entry", "exit", "actual"],
        params: { return_post: "0 <= \\result <= 4" },
      },
    ],
  }
  const model = viewKind()
  assert.equal(model.frame, undefined)
  assert.equal(model.projection, "范围分解")
  assert.equal(model.rangeTree.ranges.length, 1)
  assert.equal(state.graph.routes.length, 2)
})
