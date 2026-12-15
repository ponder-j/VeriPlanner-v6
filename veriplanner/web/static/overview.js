import { layout } from "./layout.js"
import { actions, display, escape as h, verdicts } from "./ui.js"

// Stable geometry is cached separately from the changing verification state.
const layouts = new WeakMap()
const roles = {
  seq: ["前缀", "后缀"],
  while: ["初始", "保持", "退出"],
  frame_return: ["入口", "推论", "范围"],
  error_decomp: ["预算", "舍入", "逼近", "规约"],
  rel_error_decomp: ["预算", "舍入", "逼近", "规约"],
}
const nick = {
  "esbmc-bitwuzla": "ESBMC",
  "esbmc-z3": "E-Z3",
  "coq-interval": "Coq",
  "lean4-bv": "BV",
  "lean4-real": "Lean",
  "framac-wp": "WP",
}

function measure(n) {
  const { routes, incoming } = n
  const callers = new Set(incoming.map((e) => e.route?.id || e.from.key)).size
  const leaves = routes.filter((r) => r.action === "verify")
  const structural = routes.filter((r) => r.action !== "verify")
  const folded = (leaves.length > 4 && !n.root) || (structural.length && leaves.length > 1)
  const compact = !n.root && leaves.length > 0 && !structural.length
  const visible = folded ? structural : routes
  const toolWidth = folded ? 120 : routes.length === 1 ? 70 : 54
  const labelWidth = 136 + (callers > 1 ? 54 : 0)
  // Leave room for both endpoints, the ACSL return binding and the status mark.
  const rangeWidth = routes.reduce((w, r) => {
    if (r.action !== "frame_return") return w
    return Math.max(w, 56 + 8 * Math.min(150, label(r).length))
  }, 0)
  const width = compact
    ? labelWidth + 6 + (folded ? 1 : routes.length) * (toolWidth + 3)
    : Math.max(n.root ? 248 : 184, rangeWidth)
  const height = compact ? 34 : 38 + 28 * (visible.length + (folded ? 1 : 0))
  const ports = new Map(visible.map((r, i) => [r.id, compact ? 17 : 46 + 28 * i]))
  if (folded) for (const r of leaves) ports.set(r.id, compact ? 17 : 46 + 28 * structural.length)
  return {
    width,
    height,
    ports,
    compact,
    callers,
    toolWidth,
    labelWidth,
    folded,
    leaves,
    visible,
    dependencyPort: 16,
  }
}

function clip(value, max) {
  let length = 0,
    out = ""
  for (const ch of String(value).replace(/\s+/g, " ")) {
    length += ch.charCodeAt(0) > 255 ? 1.8 : 1
    if (length > max) return out + "…"
    out += ch
  }
  return out
}

function role(n, g) {
  if (n.root) return n.root + "()"
  const edge = n.incoming[0],
    rule = edge?.route?.action
  const hint = roles[rule]?.[edge.index]
  if (hint && n.incoming.every((e) => e.route?.action === rule && e.index === edge.index)) return hint
  if (n.routes.some((r) => r.action === "split_post")) return "合取条件"
  if (n.routes.some((r) => r.action === "frame_return")) return "返回条件"
  if (n.incoming.length && !rule) return "先决条件"
  return g.body ? "程序片段" : "逻辑目标"
}

function label(r, i) {
  if (r.action === "verify") return display(r.tool) + (r.tactic !== "default" ? " / " + r.tactic : "")
  const args = r.params || {}
  if (r.action === "while" && args.invariant) return "I" + (i + 1) + "  " + args.invariant
  if (r.action === "seq" && args.R) return "切分 " + args.split_index + " · " + args.R
  if (r.action === "frame_return" && args.return_post) return args.return_post.replaceAll("<=", "≤")
  return (actions[r.action] || r.action) + " · " + r.premises.length + " 项"
}

function connector(edge) {
  const { from, to, points, port } = edge
  let x = from.x + from.width,
    y = from.y + port
  // Bend only in the gaps between columns, never through another box.
  const start = x
  x += (from.laneWidth - from.width) / 2
  let d = "M" + start + " " + y + " H" + x
  function hop(a, b) {
    const bend = (a - x) * 0.5
    d += ` C${x + bend} ${y},${a - bend} ${b},${a} ${b}`
    x = a
    y = b
  }
  for (const p of points) {
    hop(p.x - p.laneWidth / 2, p.y + p.height / 2)
    x += p.laneWidth
    d += " H" + x
  }
  hop(to.x - (to.laneWidth - to.width) / 2, to.y + to.height / 2)
  return d + " H" + to.x
}

function build(plan) {
  const result = layout(plan, measure)
  if (!result) return null
  for (const n of result.nodes) {
    n.code = "G" + String(n.index + 1).padStart(2, "0")
    n.label = role(n, plan.goals[n.key])
  }
  for (const edge of result.edges) edge.d = connector(edge)
  return result
}

const mark = (v) =>
  v === "ACCEPTED"
    ? "✓ "
    : v === "DISPROVED"
      ? "× "
      : v === "RUNNING"
        ? "… "
        : v === "PROVED"
          ? "+ "
          : v === "CANCELLED"
            ? "− "
            : v
              ? "! "
              : ""
const title = (v) => (v === "ACCEPTED" ? "已采纳" : verdicts[v] || "待验证")
function stateOf(events, accepted) {
  const route = new Map(),
    goal = new Map()
  for (const e of events) {
    route.set(e.route, e.verdict)
    const old = goal.get(e.target)
    if (
      !["PROVED", "DISPROVED"].includes(old) &&
      (old !== "RUNNING" || ["PROVED", "DISPROVED"].includes(e.verdict))
    )
      goal.set(e.target, e.verdict)
  }
  for (const [key, rid] of Object.entries(accepted)) {
    goal.set(key, "ACCEPTED")
    route.set(rid, "ACCEPTED")
  }
  return { goal, route }
}

function paintNode(n, st, states) {
  const { key, x, y, width: w, height, compact, callers } = n
  const status = states.goal.get(key)
  const about = n.code + " · " + n.label
  const selected = st.focus === key
  const nodeType = n.root ? "root" : compact ? "leaf" : "child"
  const description =
    n.callers > 1 ? n.callers + " 条路线引用" : n.routes.length > 1 ? n.routes.length + " 选 1" : ""
  const attr = (state, tip, route) =>
    `class="node" data-key="${h(key)}" ${route ? `data-route="${h(route.id)}"` : ""} role="button" tabindex="0" aria-label="${h(tip)}" data-state="${h(state)}"><title>${h(tip)}</title>`
  const references = n.incoming.filter(
    (edge) => edge.route && st.accepted[edge.from.key] === edge.route.id,
  ).length
  const extra =
    callers > 1
      ? st.summary?.audit_ok
        ? "引用 " + references
        : "共享 " + callers
      : !compact && n.routes.length > 1
        ? n.routes.length + " 选 1"
        : !n.routes.length
          ? "无路线"
          : ""
  const heading = clip(n.label, compact ? 9 : extra ? (n.root ? 15 : 8) : 13)
  let content = `<g class="auto-goal ${nodeType}" transform="translate(${x} ${y})">
  ${selected ? `<rect class="halo" x="-3" y="-3" width="${w + 6}" height="${height + 6}" rx="10"/>` : ""}
  <g data-state="${h(status)}"><rect class="shape" width="${w}" height="${height}" rx="8"/></g>
  <g ${attr(status, about + " " + description + " " + title(status))}
   <rect class="shape hit" width="${compact ? n.labelWidth : w}" height="${compact ? height : 30}" rx="8"/>
   <text x="9" y="${compact ? 21 : 20}" class="gid">${n.code}</text>
   <text x="42" y="${compact ? 22 : 21}" class="head">${h(mark(status) + heading)}</text>
   <text x="${compact ? n.labelWidth - 5 : w - 8}" y="${compact ? 21 : 20}" text-anchor="end" class="hint">${h(extra)}</text>
  </g>`
  const rw = compact ? n.toolWidth : w - 12
  if (n.folded) {
    // Fold only terminal choices. Preserve every structural hyperedge, and
    // expose the entire original leaf list in the ordinary goal inspector.
    const picked = n.leaves.find((r) => st.accepted[key] === r.id)
    const running = n.leaves.find((r) => states.route.get(r.id) === "RUNNING")
    const active = picked || running
    const value = active
      ? states.route.get(active.id)
      : n.leaves.some((r) => states.route.get(r.id) === "DISPROVED")
        ? "DISPROVED"
        : ""
    const count = new Set(n.leaves.map((r) => r.tool)).size
    const summary = active
      ? mark(value) + display(active.tool)
      : (compact ? "" : "直接验证 · ") + count + " 项工具"
    const tip = n.leaves.map((r) => label(r)).join("、")
    content += `<g transform="translate(${compact ? w - rw - 8 : 6} ${n.ports.get(n.leaves[0].id) - 11})" data-kind="tool" data-options="${n.leaves.length}" ${attr(value, tip)}
      <rect class="shape" width="${rw}" height="22" rx="5"/>
      <text class="action" x="${rw / 2}" y="15" text-anchor="middle">${h(clip(summary, compact ? 16 : 24))}</text></g>`
  }
  for (const [i, r] of n.visible.entries()) {
    const labelText = label(r, i),
      direct = r.action === "verify"
    const labelShort = compact ? nick[r.tool] || display(r.tool) : labelText
    const result =
      states.route.get(r.id) ||
      (r.premises.some((k) => states.goal.get(k) === "DISPROVED") ? "DISPROVED" : "")
    const text = (compact ? "" : mark(result)) + labelShort
    const rowX = compact ? w - 5 - (rw + 3) * (n.routes.length - i) : 6,
      rowY = n.ports.get(r.id) - 11
    const desc = labelText + " · " + (result === "DISPROVED" && !direct ? "前提被反驳" : title(result))
    content += `<g transform="translate(${rowX} ${rowY})" data-kind="${direct ? "tool" : "rule"}" ${attr(result, desc, r)}
    <rect class="shape ${selected && st.branch === r.id ? "current" : ""}" width="${rw}" height="22" rx="5"/>
    <text class="action" x="${rw / 2}" y="15" text-anchor="middle">${h(clip(text, compact ? Math.floor(rw / 7) : Math.floor(rw / 7.7)))}</text>
    ${r.premises.length ? `<circle cx="${rw + 6}" cy="11" r="3.3"/>` : ""}
   </g>`
  }
  return content + "</g>"
}

export function overview(st) {
  const g = st.graph
  if (!layouts.has(g)) layouts.set(g, build(g))
  const layout = layouts.get(g)
  if (!layout) return null
  const states = stateOf(st.events, st.accepted)
  const wires = [[], [], []]
  for (const e of layout.edges) {
    const accepted = e.route
      ? st.accepted[e.from.key] === e.route.id
      : st.accepted[e.from.key] && st.accepted[e.to.key]
    const nearby =
      e.to.key === st.focus || (e.from.key === st.focus && (!st.branch || e.route?.id === st.branch))
    const level = accepted ? 2 : nearby ? 1 : 0
    wires[level].push(
      `<path class="link ${e.route ? "" : "dependency"}" data-level="${level}" d="${e.d}"/>`,
    )
  }
  const svg = `<g class="auto-diagram">${wires.flat().join("")}${layout.nodes.map((n) => paintNode(n, st, states)).join("")}</g>`
  return { svg, width: layout.width, height: layout.height }
}
