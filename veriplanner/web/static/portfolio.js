// The catalog and graph are server data. No example identity participates here.
import {
  $,
  escape as h,
  state as st,
  labels,
  display,
  actions,
  icon,
  nameOf,
  fmt,
  verdicts,
} from "./ui.js"

function enabled(c, group) {
  return group === "domain" ? c.rules.includes(group) : c.tools.includes(group)
}

export function poolSummary(c, catalog) {
  const all =
    c.tools.length === catalog.tools.length &&
    c.rules.length === catalog.rules.length &&
    !Object.keys(c.recipes || {}).length
  const n = Object.entries(catalog.recipes).reduce(
    (sum, [key, options]) => sum + (enabled(c, key) ? (c.recipes?.[key] || options).length : 0),
    0,
  )
  return `${all ? "全量候选" : "手动配置"}　${c.tools.length} 项工具　${c.rules.length} 类规则　${n} 项策略与配方`
}

export function configure(catalog, modal, submit) {
  const c = st.config
  const checkboxes = (key, list, selected, names = {}) =>
    `<div class="options">${list
      .map(
        (v) =>
          `<label><input type="checkbox" name="${h(key)}" value="${h(v)}" ${selected.includes(v) ? "checked" : ""}>${h(names[v] || v)}</label>`,
      )
      .join("")}</div>`
  const select = (title, key, values) =>
    `<label class="line">${title}<select id="${key}">${values
      .map(
        ([v, s]) =>
          `<option value="${v}" ${String(v) === String(c[key]) ? "selected" : ""}>${s}</option>`,
      )
      .join("")}</select></label>`
  const groups = Object.entries(catalog.recipes)
  const choices = groups
    .map(
      ([key, names]) => `<details class="recipe-set" data-group="${h(key)}">
    <summary>${h(key === "domain" ? "领域策略" : display(key))} <span></span></summary>
    ${checkboxes("recipe-" + key, names, c.recipes[key] || names)}
    </details>`,
    )
    .join("")
  const hasRanges = !!c.hints?.return_ranges?.length
  const { slots, memory_mb: memory, source } = catalog.capacity
  const cpus = Array.from({ length: slots }, (_, i) => [i + 1, i + 1 + " 个"])
  const sizes = new Set([memory, Math.min(1024, memory), c.max_mem_mb])
  for (let n = 2048; n < memory; n += 2048) sizes.add(n)
  const memoryOptions = [...sizes]
    .sort((a, b) => a - b)
    .map((v) => [v, v % 1024 ? v.toLocaleString("en-US") + " MiB" : v / 1024 + " GiB"])
  modal(
    "验证配置",
    `<div class="split"><p id="configCount"></p><button class="text" id="enableAll">${icon("undo")}全部开放</button></div>
    <p>勾选的工具和策略进入候选池。规划器逐目标检查适用性，调度器决定实际派发。</p>
    <h3>证明器</h3>${checkboxes("tools", catalog.tools, c.tools, labels)}
    <h3>证明规则</h3>${checkboxes("rules", catalog.rules, c.rules, actions)}
    <h3>策略与证明配方</h3>
    <p>可按组展开。外部范围提示由「领域策略」启用，提供范围时可取消其他领域配方。</p>
    ${choices}
    <div class="split resource-head"><h3>资源限制</h3><button type="button" class="text" id="useCapacity">使用全部资源</button></div>
    <p class="sm">${source === "docker" ? "Docker 可用上限" : "Docker 离线，使用备用上限"}　${slots} 个 CPU，${memory.toLocaleString("en-US")} MiB</p>
    ${select("并发槽位", "max_slots", cpus)}
    ${select("内存预约上限", "max_mem_mb", memoryOptions)}
    <p class="sm">全局调度会跳过单次资源需求超过上限的工具。</p>`,
    () => {
      const values = collect()
      if (!values.tools.length || !values.rules.length) throw Error("至少选择一个工具和一类规则。")
      for (const [k, v] of Object.entries(values.recipes))
        if (!v.length && !(k === "domain" && hasRanges))
          throw Error(
            "请为" +
              (k === "domain" ? "领域策略" : display(k)) +
              "至少选择一项配方，或取消对应的工具或规则。",
          )
      Object.assign(c, values, {
        max_slots: Number($("max_slots").value),
        max_mem_mb: Number($("max_mem_mb").value),
      })
      submit()
    },
    "应用并建图",
  )
  const checked = (k) =>
    Array.from($("body").querySelectorAll('input[name="' + k + '"]:checked'), (e) => e.value)
  function collect() {
    const values = { tools: checked("tools"), rules: checked("rules"), recipes: {} }
    for (const [k, list] of groups) {
      if (!enabled(values, k)) continue
      const selected = checked("recipe-" + k)
      if (selected.length !== list.length) values.recipes[k] = selected
    }
    return values
  }
  function sync() {
    const c = collect()
    $("configCount").textContent = poolSummary(c, catalog)
    for (const row of $("body").querySelectorAll(".recipe-set")) {
      const k = row.dataset.group
      row.hidden = !enabled(c, k)
      row.querySelector("summary span").textContent =
        checked("recipe-" + k).length + " / " + catalog.recipes[k].length
    }
  }
  $("useCapacity").onclick = () => {
    $("max_slots").value = slots
    $("max_mem_mb").value = memory
  }
  $("enableAll").onclick = () => {
    for (const el of $("body").querySelectorAll('input[type="checkbox"]')) el.checked = true
    sync()
  }
  for (const el of $("body").querySelectorAll('input[type="checkbox"]')) el.onchange = sync
  sync()
}

export function toolRows(graph, config, events, accepted, reservations = {}) {
  return config.tools.map((tool) => {
    const options = graph.routes.filter((r) => r.action === "verify" && r.tool === tool)
    const attempts = events.filter((e) => e.action === "verify" && e.tool === tool)
    const wins = attempts.filter((e) => accepted[e.target] === e.route)
    const blocked = Object.values(graph.filtered?.[tool] || {}).reduce((n, v) => n + v, 0)
    const [cpu, mem] = reservations[tool] || [0, 0]
    const limited = cpu > config.max_slots || mem > config.max_mem_mb
    const status = wins.length
      ? "已采纳"
      : attempts.some((e) => e.verdict === "RUNNING")
        ? "执行中"
        : attempts.length
          ? "已尝试"
          : !options.length
            ? blocked
              ? "不适用"
              : "未涉及"
            : limited
              ? "资源不足"
              : "可选"
    return {
      tool,
      options,
      attempts,
      wins,
      blocked,
      limited,
      status,
      targets: new Set(options.map((r) => r.target)).size,
    }
  })
}

const filterLabels = {
  loop_annotations: "当前循环含源码注解，需要完整的 WP 义务检查",
  recipe: "证明配方的应用条件未满足",
  logic_only: "该翻译只接受纯逻辑目标，当前片段仍有 C 语句",
  straight_line: "该翻译要求直线代码与受支持的出口",
  memory: "指针或内存语义不在翻译范围内",
  bounds: "缺少所需的范围或有限性信息",
  precision: "无法保持规约要求的精确算术语义",
  fragment: "该表达式、数据类型或控制流不在支持范围内",
}

export function inspectTool(tool, catalog, modal) {
  const { graph, config, events, accepted } = st
  const row = toolRows(graph, config, events, accepted, catalog.reservations).find(
    (r) => r.tool === tool,
  )
  if (!row) return
  const byTarget = new Map()
  for (const option of row.options) {
    if (!byTarget.has(option.target)) byTarget.set(option.target, [])
    byTarget.get(option.target).push(option)
  }
  const reasons = Object.entries(graph.filtered?.[tool] || {})
    .map(([code, n]) => `<p>${h(filterLabels[code] || filterLabels.fragment)}（${n}）</p>`)
    .join("")
  const [cpu, memory] = catalog.reservations[tool] || [1, 0]
  const items = Array.from(byTarget, ([key, choices]) => {
    const attempts = row.attempts.filter((e) => e.target === key)
    const picked = choices.find((r) => r.id === accepted[key])
    const state = picked
      ? "✓ 已采纳 " + picked.tactic
      : attempts.length
        ? attempts.map((e) => verdicts[e.verdict]).join("、")
        : row.limited
          ? "资源不足"
          : "未派发"
    return `<tr><td><button class="text" data-key="${key}">${nameOf(key)}</button></td>
    <td>${choices.map((r) => h(r.tactic)).join("、")}</td><td class="${picked ? "good" : ""}">${h(state)}</td></tr>`
  }).join("")
  modal(
    display(tool) + " · 筛选详情",
    `<p>适用 ${row.targets} 个目标，共 ${row.options.length} 条候选路线。${memory ? "单次预约 " + cpu + " 个槽位和 " + memory + " MiB。" : "在进程内执行。"}</p>
    ${row.limited ? "<p>单次资源需求超出本轮上限。</p>" : ""}
    ${reasons ? "<h3>未通过适用性检查的组合</h3>" + reasons : ""}
    ${items ? '<h3>目标与配方</h3><table class="data tool-targets"><thead><tr><th>目标</th><th>适用配方</th><th>派发结果</th></tr></thead><tbody>' + items + "</tbody></table>" : ""}`,
  )
}

function routeLabel(r) {
  if (!r) return "—"
  if (r.action !== "verify") return actions[r.action] || r.action
  return display(r.tool) + (r.tactic === "default" ? "" : " / " + r.tactic)
}

const score = (x) => Number(x).toFixed(x < 0.1 ? 3 : 2)
function firstSelection(events, graph) {
  const first = events.find((e) => e.decision)?.decision
  if (!first) return ""
  const index = new Map(graph.routes.map((r) => [r.id, r]))
  const roots = Object.entries(first.root_costs || {})
    .filter(([key]) => index.has(key))
    .sort((a, b) => a[1] - b[1])
  const chosen = roots.find(([key]) => first.selected?.includes(key))
  if (!chosen) return ""
  function label(key) {
    const r = index.get(key)
    if (r.action === "while")
      return (
        routeLabel(r) +
        " I" +
        (graph.routes.filter((o) => o.target === r.target && o.action === r.action).indexOf(r) + 1)
      )
    if (r.action === "seq") return routeLabel(r) + " · " + r.params.split_index
    if (r.action === "frame_return") return "返回值范围 " + r.params.return_post
    return routeLabel(r)
  }
  if (graph.routes.length === 1)
    return `<div class="root-choice"><strong>唯一适用路线　${h(label(chosen[0]))}</strong>
      <span>该目标无其他候选，直接派发。</span></div>`
  const prices = roots
    .slice(0, 6)
    .map(([key, v]) => h(label(key)) + " " + score(v))
    .join("　")
  return `<div class="root-choice"><strong>首轮选择　${h(label(chosen[0]))}</strong>
  <span>${first.leaves} 个待证叶子，合计代价 ${score(first.effort)}</span>
  ${roots.length > 1 ? "<p>" + prices + "</p>" : ""}</div>`
}
function rationale(events, graph) {
  const recorded = events.filter((e) => e.decision)
  if (!recorded.length)
    return '<p class="sm">全局调度开始后，这里会列出各次派发的候选代价和反馈。其他策略可在时间线查看实际尝试。</p>'
  const index = new Map(graph.routes.map((r) => [r.id, r]))
  return (
    `<p class="sm">代价用于比较取得有效结论所需的工作量，越低越优。它不是预计耗时。共享前提只计一次，首轮直证只列最低估价。展开可比较各项配方。</p>` +
    recorded
      .map((e) => {
        const d = e.decision
        const active = st.accepted[e.target] === e.route
        const alternatives = d.comparisons
        const selected = alternatives.find((a) => a.route === e.route)
        const by = d.recovery
          ? "超时并行回退"
          : e.backup_for
            ? selected?.historical
              ? "延迟备用"
              : "空闲槽探索"
            : selected?.feedback
              ? "本轮反馈"
              : selected?.historical
                ? "历史校准"
                : "初始先验"
        const rows = alternatives
          .map(
            (
              a,
            ) => `<tr class="${a === selected ? "picked" : ""}"><td>${a === selected ? "✓ " : ""}${h(routeLabel(index.get(a.route)))}</td>
     <td>${a.historical ? a.completed + " / " + a.historical : "—"}</td><td>${a.feedback ? a.recent_failures + " / " + a.feedback : "—"}</td><td>${score(a.effort)}</td></tr>`,
          )
          .join("")
        return `<details class="decision" data-order="${e.order}"><summary>
     <span class="decision-id">#${e.order}　${nameOf(e.target)}</span>
     <b>${h(routeLabel(index.get(e.route)))}</b><span class="sm">${by}</span>
     <span class="${active ? "good" : "muted"}">${active ? "✓ 已采纳" : h(verdicts[e.verdict] || e.verdict)}</span></summary>
     <div class="split"><span class="sm">剩余 ${fmt(d.remaining_s)}　时间片 ${fmt(e.timeout_s)}　执行 ${fmt(e.worker_s)}</span>
     <button class="text" data-key="${e.target}" data-attempt="${e.order}">目标详情</button></div>
     <table class="data candidates"><thead><tr><th>工具与配方</th><th>历史已解 / 尝试</th><th>本轮未解 / 尝试</th><th>代价</th></tr></thead><tbody>${rows}</tbody></table></details>`
      })
      .join("")
  )
}

export function renderChoices(catalog) {
  const page = $("choices"),
    g = st.graph
  if (!g) {
    page.textContent = st.loading ? "正在筛选候选…" : "生成计划后可查看筛选结果。"
    return
  }
  const opened = new Set(Array.from(page.querySelectorAll("details[open]"), (el) => el.dataset.order))
  const rows = toolRows(g, st.config, st.events, st.accepted, catalog.reservations)
  const max = Math.max(1, ...rows.map((r) => r.targets))
  const counts = [
    ["开放", rows.length],
    ["适用", rows.filter((r) => r.targets).length],
    ["已派发", rows.filter((r) => r.attempts.length).length],
    ["已采纳", rows.filter((r) => r.wins.length).length],
  ]
  const table = rows
    .map(
      (r) => `<tr class="${r.wins.length ? "picked" : ""}">
    <td><button class="inspect-tool" data-inspect-tool="${h(r.tool)}" title="查看目标、配方与筛选原因">${h(display(r.tool))} ${icon("right")}</button></td><td><div class="coverage"><span>${r.targets}</span><i style="width:${(r.targets / max) * 100}%"></i></div></td>
    <td>${r.options.length}</td><td>${r.attempts.length}</td><td>${r.wins.length}</td><td>${r.status}</td>
  </tr>`,
    )
    .join("")
  const pos = page.scrollTop
  page.innerHTML = `<div class="decision-counts">${counts.map(([label, n]) => `<span>${label}<b>${n}</b></span>`).join("")}</div>
    ${firstSelection(st.events, g)}
    <table class="data tool-matrix"><thead><tr><th>工具配置</th><th>适用目标</th><th>路线</th><th>尝试</th><th>采纳</th><th>状态</th></tr></thead><tbody>${table}</tbody></table>
    <p class="sm">点击工具查看适用目标、配方和筛选原因。仅统计验证工具的派发，组合步骤见时间线。</p>
    <h3>派发依据</h3>${rationale(st.events, g)}`
  for (const detail of page.querySelectorAll("details")) detail.open = opened.has(detail.dataset.order)
  page.scrollTop = pos
}
