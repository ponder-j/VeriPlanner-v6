import {
  $,
  state as st,
  root,
  rangeLabel,
  rangePost,
  group,
  byKey,
  winner,
  nameOf,
  goalStatus,
  display,
  actions,
  verdicts,
  pretty,
  icon,
  tone,
  escape as h,
} from "./ui.js"

import { overview } from "./overview.js"

const colors = {
  root: ["#e5f5ee", "#228673", "#095e50"],
  step: ["#edf3fd", "#8aa9d7", "#244f89"],
  goal: ["#fff", "#c3d1db", "#2a4557"],
  option: ["#f4f0fc", "#b7a3da", "#64409b"],
  ACCEPTED: ["#ddf4e9", "#23906c", "#086344"],
  PROVED: ["#e9f7f2", "#62ab99", "#137961"],
  RUNNING: ["#e7f1ff", "#3173be", "#165799"],
  DISPROVED: ["#fdecea", "#d98074", "#a3332d"],
  FAILED: ["#fff1df", "#da9c54", "#945112"],
  CANCELLED: ["#f1f3f4", "#becbd1", "#6d7c84"],
}
const palette = (type, v) => colors[v] || (v ? colors.FAILED : colors[type])
const short = (s, n = 25) => (String(s).length > n ? String(s).slice(0, n - 1) + "…" : s)
const title = (status) => (status === "ACCEPTED" ? "已采纳" : verdicts[status] || "待验证")
const text = (x, y, label, cls = "caption", ink = "#587081", anchor = "middle") =>
  `<text x="${x}" y="${y}" class="${cls}" text-anchor="${anchor}" fill="${ink}">${h(label)}</text>`
const path = (d, win = false, dashed = false) =>
  `<path d="${d}" fill="none" stroke="${win ? "#23876c" : "#9db1bf"}" stroke-width="${win ? 2.3 : 1.5}" ${dashed ? 'stroke-dasharray="4 4"' : ""}/>`
function box(key, x, y, w, height, label, sub = "", type = "goal", route = null, force) {
  const status = force ?? goalStatus(key)
  const [bg, border, ink] = palette(type, status)
  const focus = st.focus === key && (route ? st.branch === route.id : !st.branch)
  const cy = y + height / 2
  const visual = label.startsWith("I") || label.includes("(") ? "monotext" : "label"
  const prefix =
    status === "ACCEPTED" ? "✓ " : status === "DISPROVED" ? "× " : status === "RUNNING" ? "… " : ""
  return `<g class="node" role="button" tabindex="0" aria-label="${h(label + " " + sub + " " + title(status))}" data-key="${key}" ${route ? `data-route="${route.id}"` : ""}>
  <title>${h([nameOf(key), label, sub, title(status)].filter(Boolean).join(" · "))}</title>
  ${focus ? `<rect x="${x - 4}" y="${y - 4}" width="${w + 8}" height="${height + 8}" rx="11" fill="none" stroke="#9adacb" stroke-width="2" />` : ""}
  <rect class="shape" x="${x}" y="${y}" width="${w}" height="${height}" rx="8" fill="${bg}" stroke="${focus ? "#087568" : border}" stroke-width="${focus ? 2 : 1.3}"/>
  ${text(x + w / 2, cy + (sub ? -3 : 5), prefix + short(label, Math.floor(w / 9)), visual, ink)}
  ${sub ? text(x + w / 2, cy + 16, short(sub, Math.floor(w / 7)), "caption", ink) : ""}
 </g>`
}
function routeState(r) {
  if (winner(r.target) === r.id) return "ACCEPTED"
  const v = st.events.find((e) => e.route === r.id)?.verdict
  if (v) return v
  if (r.premises.some((k) => goalStatus(k) === "DISPROVED")) return "DISPROVED"
  return ""
}

function loopDiagram(parent, loopKey, opts) {
  const first = root(),
    suffix = parent?.premises[1],
    top = parent ? 6 : 15
  if ($("plot").clientWidth < 530) {
    const width = 380,
      offset = parent ? 126 : 75
    let svg = box(
      first,
      96,
      6,
      188,
      43,
      Object.keys(st.graph.roots)[0] + "()",
      parent ? "根目标 · seq" : "循环归纳",
      "root",
    )
    if (parent) {
      svg += path("M190 49V61H99V72M190 61H280V72", !!winner(first))
      svg += box(loopKey, 15, 72, 168, 39, "前缀 · 循环", "", "step")
      svg += box(suffix, 199, 72, 165, 39, "后缀 · 返回语句", "", "step")
    }
    svg += path(parent ? "M99 111V120H11" : "M190 49V61H11")
    for (const [i, r] of opts.entries()) {
      const y = offset + i * 86
      svg += path(
        "M11 " + (parent ? 120 : 61) + "V" + (y + 19) + "H32",
        routeState(r) === "ACCEPTED",
        true,
      )
      svg += box(
        loopKey,
        32,
        y,
        334,
        37,
        "I" + (i + 1) + "  " + r.params.invariant,
        "",
        "option",
        r,
        routeState(r),
      )
      r.premises.forEach((k, j) => {
        svg += path("M" + (86 + 112 * j) + " " + (y + 37) + "v7", !!winner(k))
        svg += box(k, 32 + j * 112, y + 44, 107, 32, ["初始", "保持", "退出"][j])
      })
    }
    return { svg, width, height: offset + opts.length * 86 }
  }
  const n = opts.length,
    gap = 14,
    width = 690,
    step = (width - 16 + gap) / n,
    w = step - gap
  const base = parent ? 201 : 118,
    cy = base - 26,
    center = parent ? 209 : 345
  let svg = ""
  if (parent) {
    const win = winner(first) === parent.id
    svg += path("M345 59 V77 H209 V97 M345 77 H505 V97", win)
    svg += box(first, 248, top, 194, 55, Object.keys(st.graph.roots)[0] + "()", "根目标  ·  seq", "root")
    svg += box(suffix, 400, 97, 210, 54, "后缀 · 返回语句", "return  ·  " + nameOf(suffix), "step")
  }
  svg += box(
    loopKey,
    center - 105,
    parent ? 97 : top,
    210,
    54,
    parent ? "前缀 · 循环" : "循环归纳",
    parent ? "while  ·  " + nameOf(loopKey) : Object.keys(st.graph.roots)[0] + "()",
    "step",
  )
  svg += path(`M${center} ${cy - 24} V${cy}`)
  for (const [i, r] of opts.entries()) {
    const x = 8 + i * step,
      mid = x + w / 2,
      status = routeState(r)
    const val = r.params.invariant
    svg += path(`M${center} ${cy} H${mid} V${base}`, status === "ACCEPTED", true)
    const [bg, border, ink] = palette("option", status)
    const selected = r.id === st.branch
    svg += `<g class="node" tabindex="0" role="button" data-key="${r.target}" data-route="${r.id}" aria-label="${h("候选 " + (i + 1) + " " + val)}">
   <title>${h(val)}</title><rect class="shape" x="${x}" y="${base}" width="${w}" height="124" rx="9" fill="${bg}" stroke="${selected ? "#007967" : border}" stroke-width="${selected ? 2.5 : 1.3}"/>
   ${text(x + 13, base + 23, "不变式 I" + (i + 1), "label", ink, "start")}
   ${text(x + w - 12, base + 23, status === "DISPROVED" ? "已排除" : status ? title(status) : "候选", "caption", ink, "end")}
   ${text(mid, base + 53, short(val, Math.floor(w / 8) - 3), "monotext", ink)}
  </g>`
    const sub = (w - 28) / 3
    for (const [k, child] of r.premises.entries()) {
      const dx = x + 9 + k * (sub + 5)
      svg += path(`M${dx + sub / 2} ${base + 69}v10`, !!winner(child))
      svg += box(child, dx, base + 79, sub, 34, ["初始", "保持", "退出"][k])
    }
  }
  return { svg, width, height: base + 132 }
}

// This projection compresses a tree of return conjuncts with one shared
// entry obligation. A mixed proof must retain its other alternatives.
function frameView(graph, hints = []) {
  const todo = Object.values(graph.roots)
  if (
    todo.length !== 1 ||
    Object.values(graph.dependencies || {}).some((deps) => deps.length) ||
    !graph.routes.some((r) => r.action === "frame_return")
  )
    return null
  const alternatives = new Map()
  for (const route of graph.routes) {
    if (!alternatives.has(route.target)) alternatives.set(route.target, [])
    alternatives.get(route.target).push(route)
  }
  const order = new Map(hints.map(({ lower, upper }, i) => [rangePost(lower, upper), i]))
  const visited = new Set(),
    ranges = new Map(),
    clauses = []
  let entry
  while (todo.length) {
    const key = todo.pop()
    if (visited.has(key)) return null
    visited.add(key)
    const options = alternatives.get(key)
    if (!options?.length) return null
    const [first] = options
    if (
      options.length === 1 &&
      first.action === "split_post" &&
      first.params?.exit_kind === "return" &&
      first.premises.length === 2
    ) {
      todo.push(first.premises[1], first.premises[0])
      continue
    }
    for (const r of options) {
      if (r.action !== "frame_return" || r.premises.length !== 3) return null
      entry ??= r.premises[0]
      if (
        entry !== r.premises[0] ||
        r.premises.some(
          (k) => !graph.goals[k] || alternatives.get(k)?.some((child) => child.action !== "verify"),
        )
      )
        return null
      const rangeKey = r.premises[2],
        post = r.params?.return_post
      const i = order.get(post)
      if (!post || (hints.length && i === undefined)) return null
      if (!ranges.has(rangeKey))
        ranges.set(rangeKey, {
          key: rangeKey,
          index: i ?? ranges.size,
          term: i === undefined ? pretty(post) : rangeLabel(hints[i].lower, hints[i].upper),
        })
    }
    clauses.push({ key, options })
  }
  return { entry, clauses, ranges: [...ranges.values()].sort((a, b) => a.index - b.index) }
}

function frameDiagram({ entry, clauses, ranges }) {
  const rangeWidth = Math.max(220, ...ranges.map((r) => 16 + 8 * r.term.length))
  const width = 500 + rangeWidth,
    height = Math.max(160, clauses.length * 54 + 12, ranges.length * 60 + 12),
    cy = height / 2
  const y = (i) => ((i + 0.5) * height) / clauses.length,
    ry = (i) => ((i + 0.5) * height) / ranges.length
  let lines = "",
    nodes = box(entry, 6, cy - 24, 112, 48, "入口事实", nameOf(entry), "step"),
    dark = ""
  if (clauses.length > 1) {
    nodes += box(root(), 10, 8, 120, 38, "合约 · " + clauses.length + " 项", "", "root")
    lines += path(`M70 46 V${cy - 24}`)
  }
  for (const [i, { key: k, options }] of clauses.entries()) {
    const a = options.find((r) => r.id === winner(k))
    const used = a ? st.events.find((e) => e.route === winner(a.premises[1])) : null
    const term = pretty(st.graph.goals[k].return_post)
    const active = st.focus === k || options.some((r) => r.premises.includes(st.focus))
    lines += path(`M118 ${cy}H146V${y(i)}H170`, !!a)
    for (const opt of options) {
      const j = ranges.findIndex((r) => r.key === opt.premises[2])
      const taken = opt === a
      const edge = path(
        `M394 ${y(i)} C437 ${y(i)},456 ${ry(j)},494 ${ry(j)}`,
        taken || (!st.summary && active && (k === st.focus || opt.premises.includes(st.focus))),
        !taken,
      )
      if (taken) dark += edge
      else lines += edge
    }
    nodes += box(
      k,
      170,
      y(i) - 22,
      224,
      45,
      "条件 " + (i + 1) + (used ? " · " + display(used.tool) : "  ·  " + options.length + " 条路线"),
      term,
      "goal",
    )
  }
  for (const [i, { key: k, index, term }] of ranges.entries()) {
    const count = clauses.filter(({ key, options }) =>
      options.some((r) => r.premises[2] === k && winner(key) === r.id),
    ).length
    nodes += box(
      k,
      494,
      ry(i) - 26,
      rangeWidth,
      52,
      "范围 " + String.fromCharCode(65 + index) + (count ? " · " + count + " 次引用" : ""),
      term,
      "option",
    )
  }
  return { svg: lines + dark + nodes, width, height }
}

function localDiagram() {
  const key = st.focus || root(),
    g = st.graph.goals[key],
    opts = group(key)
  const width = 690,
    height = Math.max(242, 113 + opts.reduce((n, r) => n + Math.max(1, r.premises.length) * 52 + 9, 0))
  let svg = box(
    key,
    226,
    9,
    238,
    53,
    key === root() ? Object.keys(st.graph.roots)[0] + "()" : nameOf(key),
    "可选路线  " + opts.length,
    "root",
  )
  let y = 93
  if (!opts.length) svg += text(345, 153, "没有可用路线，请检查工具和证明规则。")
  for (const r of opts) {
    const cy = y + Math.max(1, r.premises.length) * 26,
      status = routeState(r)
    const range = r.action === "frame_return" ? pretty(r.params?.return_post).replaceAll("<=", "≤") : ""
    svg += path(`M345 62V76H38V${cy}H86`, status === "ACCEPTED")
    svg += box(
      key,
      86,
      cy - 21,
      242,
      42,
      r.action === "verify" ? display(r.tool) : actions[r.action] || r.action,
      range || r.params?.R || r.tactic,
      "option",
      r,
      status,
    )
    if (!r.premises.length) {
      svg +=
        path(`M328 ${cy}H420`, status === "ACCEPTED") +
        text(515, cy + 5, title(status), "label", palette("step", status)[2])
    }
    for (const [j, k] of r.premises.entries()) {
      const pos = y + j * 52 + 26
      svg += path(`M328 ${cy}H371V${pos}H411`, !!winner(k))
      svg += box(
        k,
        411,
        pos - 20,
        253,
        40,
        nameOf(k) + "  ·  前提 " + (j + 1),
        range && j === 2 ? range : pretty(st.graph.goals[k].normal_post),
        "step",
      )
    }
    y += Math.max(1, r.premises.length) * 52 + 9
  }
  return { svg, width, height }
}

export function viewKind() {
  if (!st.graph) return {}
  const base = root(),
    candidates = group(base).filter((r) => r.action === "seq")
  const parent = candidates.length === 1 ? candidates[0] : null
  const k = parent ? parent.premises[0] : base
  const opts = group(k).filter((r) => r.action === "while")
  if (
    opts.length &&
    opts.length <= 3 &&
    opts.every((r) => r.premises.length === 3) &&
    (!parent || parent.premises.length === 2) &&
    group(base).filter((r) => r.action !== "verify").length === (parent ? 1 : opts.length) &&
    opts.length === group(k).filter((r) => r.action !== "verify").length
  )
    return {
      loop: true,
      opts,
      parent,
      k,
      projection:
        group(base).some((r) => r.action === "verify") || group(k).some((r) => r.action === "verify")
          ? "循环分解"
          : null,
    }
  const frame = frameView(st.graph, st.config?.hints?.return_ranges)
  if (frame) return { frame }
  // The full graph retains every competitor. The optional projection shows
  // just the connected return-clause tree, never a partial set of clauses.
  if (st.config?.hints?.return_ranges?.length) {
    const tree = st.graph.routes.filter((r) => r.action === "frame_return" || r.action === "split_post")
    const rangeTree = frameView({ ...st.graph, routes: tree }, st.config.hints.return_ranges)
    if (rangeTree) return { rangeTree, projection: "范围分解" }
  }
  return {}
}
export function draw() {
  const plot = $("plot"),
    legend = $("legend")
  plot.removeAttribute("data-scale")
  if (!st.graph) {
    plot.innerHTML = `<div class="empty">${icon("network")}<h3>${st.loading ? "正在构建证明计划" : "等待构建证明计划"}</h3><p>导入源代码或编辑辅助命题后，点「生成计划」查看候选路线。</p></div>`
    legend.replaceChildren()
    $("inspect").innerHTML = '<p class="muted">选中目标后，可在这里查看前置条件、出口与适用工具。</p>'
    return
  }
  const before = [plot.scrollLeft, plot.scrollTop]
  const model = viewKind()
  const auto = st.diagram === "map" ? overview(st) : null
  const fallback = st.diagram === "map" && !auto
  if (st.diagram === "list" || fallback) {
    plot.innerHTML =
      '<div class="listing">' +
      (fallback
        ? '<p class="sm">当前计划不适合全图布局，已切换到目标列表。点选目标后可查看局部。</p>'
        : "") +
      Object.entries(st.graph.goals)
        .map(([k, g]) => {
          const status = goalStatus(k)
          return `<button data-key="${k}" class="listrow ${st.focus === k ? "chosen" : ""}"><b>${nameOf(k)}</b><code>${h(short(pretty(g.body || g.normal_post), 72))}</code><span class="pill ${tone(status === "ACCEPTED" ? "PROVED" : status)}">${title(status)}</span></button>`
        })
        .join("") +
      "</div>"
  } else {
    const { svg, width, height } =
      auto ||
      (model.loop
        ? loopDiagram(model.parent, model.k, model.opts)
        : model.frame || model.rangeTree
          ? frameDiagram(model.frame || model.rangeTree)
          : localDiagram())
    const fit = auto
      ? Math.max(0.001, Math.min(1.3, (plot.clientWidth - 4) / width, (plot.clientHeight - 4) / height))
      : Math.max(
          Math.min(1.45, plot.clientWidth / (width + 12), plot.clientHeight / height),
          Math.min(0.86, plot.clientWidth / (width + 12)),
        )
    const scale = fit * st.zoom
    if (auto && scale > 0) plot.dataset.scale = scale
    plot.innerHTML = `<svg aria-label="可交互证明图" role="group" width="${width * scale}" height="${height * scale}" viewBox="0 0 ${width} ${height}" xmlns="http://www.w3.org/2000/svg">${svg}</svg>`
  }
  plot.scrollLeft = before[0]
  plot.scrollTop = before[1]
  for (const mode of ["map", "compact", "list"])
    $(mode).setAttribute("aria-pressed", st.diagram === mode)
  $("compact").textContent = model.projection || (model.loop || model.frame ? "简图" : "局部")
  $("compact").title = model.projection
    ? "仅查看" + model.projection + "，其他路线见全图"
    : model.loop || model.frame
      ? "查看简化后的证明结构"
      : "查看选中目标与直接前提"
  $("fit").textContent = Math.round(100 * st.zoom) + "%"
  document.querySelector(".zoom").hidden = st.diagram === "list" || fallback
  if (auto) {
    const small = Number(plot.dataset.scale) < 0.72
    legend.innerHTML =
      (small ? "<span>点击节点放大定位</span>" : st.zoom > 1 ? "<span>拖动平移</span>" : "") +
      "<span>同框路线择一</span><span>同点连线全部需要</span>" +
      (Object.values(st.graph.dependencies || {}).some((d) => d.length)
        ? "<span>虚线为先决条件</span>"
        : "") +
      (st.summary ? '<span class="good">✓ 已采纳</span>' : "")
    inspect()
    return
  }
  const kinds =
    st.summary || st.busy
      ? [
          ["ACCEPTED", "已采纳"],
          ["PROVED", "已证明"],
          ["DISPROVED", "已反驳"],
          ["CANCELLED", "未采纳"],
        ]
      : [
          ["root", "根目标"],
          ["step", "子目标"],
          ["option", "候选路线"],
          ["goal", "证明义务"],
        ]
  legend.innerHTML = kinds
    .map(
      ([k, label]) => `<span><i style="--tone:${colors[k][1]};--bg:${colors[k][0]}"></i>${label}</span>`,
    )
    .join("")
  if (st.diagram === "compact" && model.projection)
    legend.insertAdjacentHTML("afterbegin", "<span>仅展示" + model.projection + "</span>")
  inspect()
}
export function inspect() {
  const key = st.focus || root(),
    g = st.graph.goals[key],
    rows = group(key),
    ev = byKey(key)
  const branch = rows.find((r) => r.id === st.branch),
    shown = branch ? [branch] : rows
  const parents = [
    ...new Set(st.graph.routes.filter((r) => r.premises.includes(key)).map((r) => r.target)),
  ]
  const badge = branch ? title(routeState(branch)) : title(goalStatus(key))
  const back =
    key !== root() || branch
      ? `<button class="text" data-key="${branch ? key : parents[0] || root()}">${branch ? "返回目标" : parents.length > 1 ? "首个上级" : "返回上级"}</button>`
      : ""
  const heading = branch
    ? h(branch.action === "verify" ? display(branch.tool) : actions[branch.action] || branch.action)
    : key === root()
      ? "函数合约"
      : g.body
        ? "程序片段"
        : "逻辑前提"
  const tool = shown
    .filter((r) => r.tool)
    .map(
      (r) =>
        `<span class="${winner(key) === r.id ? "won" : ""}">${h(display(r.tool))}${r.tactic === "default" ? "" : " / " + h(r.tactic)}</span>`,
    )
  const related = [...new Set(shown.flatMap((r) => r.premises))].map(
    (k) => `<button data-key="${k}">${nameOf(k)}</button>`,
  )
  const deps = (st.graph.dependencies?.[key] || []).map(
    (k) => `<button data-key="${k}">${nameOf(k)}</button>`,
  )
  const w = ev.find((e) => e.witness && Object.keys(e.witness).length)?.witness
  const fields = [
    ["前置条件", g.pre],
    ["正常出口", g.normal_post !== "\\false" ? g.normal_post : ""],
    ["返回条件", g.return_post !== "\\true" ? g.return_post : ""],
  ]
  if (branch)
    for (const [k, v] of Object.entries(branch.params))
      fields.unshift([k === "invariant" ? "不变式" : k === "R" ? "切点断言" : k, v])
  if (w)
    fields.push([
      "局部反例",
      Object.entries(w)
        .map(([k, v]) => k + " = " + v)
        .join(", "),
    ])
  $("inspect").innerHTML =
    `<div class="split"><h3>${heading}<span class="count">${nameOf(key)}</span><span class="muted">${badge}</span></h3><div class="group">${back}<button class="text" id="inspectMore">查看详情 ${icon("right")}</button></div></div>
 <div class="fields">${fields
   .filter((r) => r[1])
   .map(([k, v]) => `<span>${h(k)}</span><code>${h(pretty(v))}</code>`)
   .join("")}
 ${tool.length ? `<span>候选工具</span><div class="taglist">${tool.join("")}</div>` : ""}
 ${related.length ? `<span>${shown.length > 1 ? "涉及前提" : "直接前提"}</span><div class="taglist">${related.join("")}</div>` : ""}
 ${parents.length > 1 ? `<span>共同引用</span><div class="taglist">${parents.map((k) => `<button data-key="${k}">${nameOf(k)}</button>`).join("")}</div>` : ""}
 ${deps.length ? `<span>先决条件</span><div class="taglist">${deps.join("")}</div>` : ""}</div>`
}
