import { editHints, readHints, checkSites, hasHints } from "./hints.js"
import { showSource } from "./source.js"
import {
  $,
  state as st,
  icon,
  escape as h,
  schedulers,
  actions,
  root,
  verdicts,
  tone,
  fmt,
  nameOf,
} from "./ui.js"
import { draw } from "./graph.js"
import { empty, panel, trace, summary, details, badge } from "./panels.js"

import { configure, renderChoices, poolSummary, inspectTool } from "./portfolio.js"

let catalog
const modes = ["auto", "auto-frozen", "adaptive", "static", "sequential", "parallel"]
let ticket = 0,
  dirty = false,
  history = [],
  toastTimer,
  runTimer,
  start = 0,
  currentFile,
  origin
const dlg = $("dialog"),
  source = $("code")
const keyHistory = "vp6-imports-v1"
const locked = [
  "pick",
  "create",
  "upload",
  "fn",
  "importHints",
  "seconds",
  "settings",
  "edit",
  "tools",
  "scheduler",
  "restore",
  "history",
]
document.querySelectorAll("[data-i]").forEach((el) => (el.outerHTML = icon(el.dataset.i)))
function toast(text) {
  clearTimeout(toastTimer)
  $("toast").hidden = false
  $("toast").textContent = text
  toastTimer = setTimeout(() => ($("toast").hidden = true), 3000)
}
function error(text = "") {
  $("alert").hidden = !text
  $("alert").textContent = text
}
function modal(title, body, save, caption = "保存") {
  $("title").textContent = title
  $("body").innerHTML = body
  $("actions").replaceChildren()
  if (save) {
    $("actions").innerHTML =
      `<span role="alert" class="bad"></span><button class="outlined" id="dismiss">取消</button><button class="primary" id="save">${h(caption)}</button>`
    $("dismiss").onclick = () => dlg.close()
    $("save").onclick = () => {
      try {
        if (save() !== false) dlg.close()
      } catch (e) {
        $("actions").firstChild.textContent = e.message
      }
    }
  }
  if (!dlg.open) dlg.showModal()
  $("body").scrollTop = 0
}
$("close").onclick = () => dlg.close()
dlg.addEventListener("click", (e) => {
  if (e.target === dlg && e.clientX < dlg.getBoundingClientRect().left) dlg.close()
})

function selectTab(name) {
  panel(name)
  render()
}
function render() {
  const g = st.graph,
    r = st.summary
  const hasSource = !!st.config.source.trim()
  $("run").disabled = !hasSource || !!st.loading || st.busy
  const pass = r?.verdict === "PROVED" && r.audit_ok
  const left = st.busy
    ? badge(st.phase) + `<span id="time">${((performance.now() - start) / 1000).toFixed(1)} s</span>`
    : r
      ? badge(pass ? "已通过重放" : verdicts[r.verdict], pass ? "good" : "warn") +
        `<span>${h(fmt(r.wall_s))} · ${r.attempts} 次尝试</span>`
      : badge(st.loading ? "建图中" : g ? "计划就绪" : "待生成计划")
  const right = g
    ? `<span><b>${Object.keys(g.goals).length}</b> 个目标　<b>${g.routes.length}</b> 条路线</span>`
    : ""
  $("runline").innerHTML = `<div class="group">${left}</div><div class="group">${right}
 ${st.busy ? `<span>${st.events.filter((e) => e.verdict !== "RUNNING").length} 次完成</span>` : r ? '<button class="text" id="seeSummary">查看结果</button>' : '<button class="text" id="plan">' + icon("undo") + "生成计划</button>"}</div>`
  if ($("plan")) {
    $("plan").onclick = preview
    $("plan").disabled = !hasSource || !!st.loading
  }
  if ($("seeSummary")) {
    if (st.tab === "summary") $("seeSummary").textContent = "查看证明图"
    $("seeSummary").onclick = () => selectTab(st.tab === "summary" ? "graph" : "summary")
  }
  if (st.tab === "graph") draw()
  if (st.tab === "schedule") trace()
  if (st.tab === "summary") summary()
  const c = st.config
  $("toolList").textContent = poolSummary(c, catalog)
  if (st.tab === "choices") renderChoices(catalog)
  $("status").textContent =
    `${c.max_slots} 个槽位　${Number((c.max_mem_mb / 1024).toFixed(2))} GiB　${c.rules.map((v) => actions[v]).join(" / ")}${st.record ? "　·　已载入本页记录" : ""}`
}
function setBusy(on) {
  st.busy = on
  for (const id of locked) $(id).disabled = on
  showSource()
  $("run").disabled = on || !!st.loading
  $("run").innerHTML = on ? icon("clock") + "验证中" : icon("play") + "开始验证"
}
function reset(clearGraph = true) {
  ticket++
  Object.assign(st, {
    summary: null,
    events: [],
    accepted: {},
    usage: null,
    branch: null,
    loading: false,
    record: false,
  })
  if (clearGraph) Object.assign(st, { graph: null, focus: null, planId: null, zoom: 1, diagram: "map" })
  else showSource()
  error()
}
function invalidated() {
  reset()
  showSource()
  if (st.tab !== "graph") panel("graph")
  render()
}
function syncSchedulers() {
  const c = st.config
  if (!modes.includes(c.scheduler)) c.scheduler = catalog.scheduler
  $("scheduler").innerHTML = modes.map((m) => `<option value="${m}">${schedulers[m]}</option>`).join("")
  $("scheduler").value = c.scheduler
}
function configFor(c) {
  return {
    source: c.source,
    functions: c.function ? [c.function] : [],
    hints: c.hints || null,
    scheduler: catalog.scheduler,
    tools: [...catalog.tools],
    rules: [...catalog.rules],
    recipes: {},
    budget_s: 30,
    max_slots: catalog.capacity.slots,
    max_mem_mb: catalog.capacity.memory_mb,
  }
}
async function openDraft(config, file, previous) {
  reset()
  st.config = structuredClone(config)
  currentFile = file
  dirty = false
  origin = { config: structuredClone(config), file }
  const c = st.config
  $("filename").textContent = file
  $("fn").value = c.functions[0] || ""
  $("toggleHints").setAttribute("aria-pressed", "true")
  source.scrollTop = source.scrollLeft = 0
  syncSchedulers()
  $("seconds").value = c.budget_s
  if (previous)
    Object.assign(st, previous, { focus: Object.values(previous.graph.roots)[0], record: true })
  setBusy(false)
  panel("graph")
  render()
  if (!previous && c.source.trim()) await preview()
}
function replaceDraft(config, file, previous) {
  if (dirty && !confirm("切换后将放弃当前未保存的编辑，继续吗？")) return
  dlg.close()
  openDraft(config, file, previous)
}
function inputs() {
  const input = st.config
  if (!input.source.trim()) throw new Error("请先输入带 ACSL 合约的 C 代码。")
  if (new TextEncoder().encode(input.source).length > 65536) throw new Error("源码不能超过 64 KiB。")
  if (!input.source.includes("ensures")) throw new Error("请先在函数合约中写明 ensures 返回条件。")
  if (input.functions.length && !/^[a-zA-Z_]\w{0,127}$/.test(input.functions[0]))
    throw new Error("请输入合法的 C 函数名。")
  if (input.functions.length && input.hints?.function && input.functions[0] !== input.hints.function)
    throw new Error("入口函数与提示的 function 不一致，请修改辅助命题。")
  if (input.hints) checkSites(input.hints, st.graph?.locations)
  if (!$("seconds").checkValidity()) throw new Error("搜索时限需为 1 到 60 秒。")
  return input
}
function message(status) {
  return (
    {
      403: "请从本机工作台打开页面。",
      413: "源码或提示超出大小限制。",
      422: "当前输入无法建立验证任务。请检查入口函数、合约、提示和语法。",
      429: "本机正在处理另一个任务，请稍后再试。",
      503: "验证后端不可用，请检查 Docker 和工具镜像。",
      504: "验证超时。",
    }[status] || "请求失败，请检查本机服务。"
  )
}
async function post(path, input) {
  const res = await fetch("/workbench/" + path, {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify(input),
  })
  if (!res.ok) throw new Error(message(res.status))
  return res
}
async function preview() {
  if (st.busy) return
  reset()
  const id = ticket
  st.loading = true
  panel("graph")
  showSource()
  render()
  try {
    const data = await (await post("plan", inputs())).json()
    if (id !== ticket) return
    st.graph = data.graph
    st.planId = data.plan_id
    st.focus = root()
    if (st.config.hints) checkSites(st.config.hints, st.graph.locations)
    if (!st.graph.routes.some((r) => r.target === root()))
      error("根目标没有候选路线，请检查规则、工具或辅助命题。")
  } catch (e) {
    if (id === ticket) error(e.message)
  } finally {
    if (id === ticket) {
      st.loading = false
      showSource()
      render()
    }
  }
}
$("fn").oninput = (e) => {
  const fn = e.target.value.trim()
  st.config.functions = fn ? [fn] : []
  dirty = true
  invalidated()
}
$("seconds").oninput = (e) => {
  st.config.budget_s = Number(e.target.value)
  reset(false)
  render()
}
$("scheduler").onchange = (e) => {
  st.config.scheduler = e.target.value
  reset(false)
  render()
}
$("restore").onclick = () => replaceDraft(origin.config, origin.file)
$("copy").onclick = async () => {
  try {
    await navigator.clipboard.writeText(st.config.source)
    toast("已复制源代码")
  } catch {
    toast("浏览器未允许访问剪贴板，请选择原文后复制。")
  }
}
function applyHints(data) {
  if (st.busy) return
  st.config.hints = hasHints(data) ? data : null
  if (!st.config.hints?.return_ranges?.length && st.config.recipes?.domain?.length === 0) {
    delete st.config.recipes.domain
    toast("已清空范围，恢复内置领域策略")
  }
  syncSchedulers()
  dirty = true
  $("toggleHints").setAttribute("aria-pressed", "true")
  preview()
}

function manage(target) {
  if (st.busy) return
  editHints(st.config, modal, applyHints, st.graph?.locations, target)
}
function selectProposal(e) {
  const el = e.target.closest("[data-add],.proposal[data-kind]")
  if (el) manage(el.dataset)
}
source.onclick = selectProposal
$("hints").onclick = selectProposal
$("toggleHints").onclick = () => {
  const button = $("toggleHints")
  button.setAttribute("aria-pressed", button.getAttribute("aria-pressed") !== "true")
  showSource()
}
$("edit").onclick = () => manage()
$("downloadHints").onclick = () => {
  const hints = st.config.hints
  if (!hints) return
  downloadJSON(hints, currentFile.replace(/\.[^.]*$/, "") + ".hints.json")
}
$("importHints").onclick = () => $("loadHints").click()
async function loadFiles(files) {
  if (!files.length || st.busy || dlg.open) return
  const id = ticket
  try {
    const sources = files.filter((f) => !f.name.toLowerCase().endsWith(".json"))
    const configs = files.filter((f) => f.name.toLowerCase().endsWith(".json"))
    if (sources.length > 1 || configs.length > 1) throw Error("一次可导入一个 C 文件和一份提示 JSON。")
    const file = sources[0]
    if (!file) {
      const hints = await readHints(configs[0], st.config.functions[0] || st.graph?.locations?.function)
      if (id !== ticket || st.busy) return
      checkSites(hints, st.graph?.locations)
      if (st.config.hints && !confirm("用导入的 JSON 替换当前辅助命题？")) return
      applyHints(hints)
      return
    }
    if (file.size > 65536) throw Error("源码文件不能超过 64 KiB。")
    const raw = await file.arrayBuffer()
    const text = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(raw)
    const hints = configs.length ? await readHints(configs[0]) : null
    if (id !== ticket || st.busy) return
    replaceDraft(configFor({ source: text, hints, function: hints?.function }), file.name)
  } catch (e) {
    error(e instanceof TypeError ? "无法读取文件，请使用 UTF-8 编码。" : e.message)
  }
}
$("pick").onclick = $("upload").onclick = () => $("file").click()
for (const id of ["file", "loadHints"]) {
  $(id).onchange = (e) => {
    loadFiles([...e.target.files])
    e.target.value = ""
  }
}
window.addEventListener("dragover", (e) => e.preventDefault())
window.addEventListener("drop", (e) => e.preventDefault())
$("editor").ondragover = (e) => {
  e.preventDefault()
  $("editor").classList.add("drop")
}
$("editor").ondragleave = () => $("editor").classList.remove("drop")
$("editor").ondrop = (e) => {
  e.preventDefault()
  $("editor").classList.remove("drop")
  loadFiles([...e.dataTransfer.files])
}
$("create").onclick = () => {
  modal(
    "粘贴导入 C 文件",
    '<p>粘贴带函数合约的完整程序。载入后源码只读，辅助命题单独设置。</p><textarea id="pasteC" placeholder="/*@ requires ...; ensures ...; */" spellcheck="false" aria-label="要导入的 C 程序"></textarea>',
    () => {
      const text = $("pasteC").value
      if (!text.trim()) throw Error("请粘贴一份 C 程序。")
      if (new TextEncoder().encode(text).length > 65536) throw Error("源码文件不能超过 64 KiB。")
      replaceDraft(configFor({ source: text }), "input.c")
      return false
    },
    "载入源码",
  )
  $("pasteC").focus()
}
function remember() {
  const { graph, summary, accepted, events, usage } = st
  history.unshift({
    when: Date.now(),
    file: currentFile,
    config: structuredClone(st.config),
    data: { graph, summary, accepted, events, usage, planId: summary.plan_id },
  })
  history.length = Math.min(10, history.length)
  try {
    let text = JSON.stringify(history)
    while (text.length > 1700000 && history.length > 1) {
      history.pop()
      text = JSON.stringify(history)
    }
    sessionStorage.setItem(keyHistory, text)
  } catch {
    toast("本次记录仅在当前页面有效")
  }
}
function observe(kind, data) {
  if (kind === "error") throw new Error(message(data.status))
  if (kind === "started") {
    st.phase = "验证中"
    st.events.push({ ...data, verdict: "RUNNING" })
  }
  if (kind === "finished") {
    const index = st.events.findIndex((e) => e.order === data.order)
    if (index >= 0) st.events[index] = data
  }
  if (kind === "auditing") st.phase = "核查证据中"
  if (kind === "result") {
    Object.assign(st, data, { planId: data.summary.plan_id })
    if (!st.graph.goals[st.focus]) st.focus = root()
    remember()
    showSource()
  }
}
async function run() {
  if (st.busy || st.loading || dlg.open) return
  if (!st.graph) {
    await preview()
    if (!st.graph || st.busy || dlg.open) return
  }
  if (!st.graph.routes.some((r) => r.target === root())) {
    error("根目标没有可用路线，请修改验证配置。")
    return
  }
  let input
  try {
    input = inputs()
  } catch (e) {
    error(e.message)
    return
  }
  reset(false)
  setBusy(true)
  if (st.tab === "summary") panel("graph")
  st.phase = "准备验证"
  start = performance.now()
  runTimer = setInterval(() => {
    if ($("time")) $("time").textContent = ((performance.now() - start) / 1000).toFixed(1) + " s"
  }, 200)
  render()
  if (matchMedia("(max-width: 930px)").matches)
    document.querySelector(".results").scrollIntoView({ block: "start" })
  try {
    const reader = (await post("run", input)).body.pipeThrough(new TextDecoderStream()).getReader()
    let rest = ""
    while (true) {
      const { value, done } = await reader.read()
      if (done) break
      const parts = (rest + value).split("\n")
      rest = parts.pop()
      for (const part of parts) {
        if (!part) continue
        const msg = JSON.parse(part)
        observe(msg.kind, msg.data)
      }
      render()
    }
    if (!st.summary) throw new Error("验证连接已中断，请检查本地服务。")
    toast(st.summary.audit_ok ? "验证通过，根证明已重放" : "验证结束 · " + verdicts[st.summary.verdict])
  } catch (e) {
    st.events = []
    error(e.message || "连接已中断")
  } finally {
    clearInterval(runTimer)
    setBusy(false)
    render()
  }
}
$("run").onclick = run
document.addEventListener("keydown", (e) => {
  if ((e.ctrlKey || e.metaKey) && e.key === "Enter") {
    e.preventDefault()
    run()
  }
  if (e.key === "Escape" && !dlg.open) document.body.classList.remove("focus")
})
function inspectTarget(key, route = null) {
  if (!st.graph?.goals[key]) return
  st.focus = key
  st.branch = route
  const scale = Number($("plot").dataset.scale)
  if (st.diagram === "map" && scale > 0 && scale < 0.72) st.zoom = Math.min(12, st.zoom / scale)
  if (st.tab !== "graph") panel("graph")
  $("inspect").scrollTop = 0
  draw()
  if (st.diagram === "map") {
    const node = Array.from($("plot").querySelectorAll("g.node")).find(
      (el) => el.dataset.key === key && (el.dataset.route || null) === route,
    )
    if (node) {
      const rect = node.getBoundingClientRect(),
        view = $("plot").getBoundingClientRect()
      if (
        rect.left < view.left ||
        rect.right > view.right ||
        rect.top < view.top ||
        rect.bottom > view.bottom
      ) {
        $("plot").scrollLeft += (rect.left + rect.right - view.left - view.right) / 2
        $("plot").scrollTop += (rect.top + rect.bottom - view.top - view.bottom) / 2
      }
    }
  }
}
$("graph").onclick = (e) => {
  const elem = e.target.closest("[data-key]")
  if (elem) inspectTarget(elem.dataset.key, elem.dataset.route)
}
$("plot").onkeydown = (e) => {
  if (!["Enter", " "].includes(e.key) || !e.target.matches("g[data-key]")) return
  e.preventDefault()
  const key = e.target.dataset.key,
    r = e.target.dataset.route
  inspectTarget(key, r)
  Array.from($("plot").querySelectorAll("[data-key]"))
    .find((el) => el.dataset.key === key && el.dataset.route === r)
    ?.focus()
}
for (const mode of ["map", "compact", "list"]) {
  $(mode).onclick = () => {
    st.diagram = mode
    st.zoom = 1
    $("plot").scrollTo(0, 0)
    draw()
  }
}
const plot = $("plot")
const hasDiagram = () => plot.firstElementChild?.matches("svg")
function zoom(factor, x = plot.clientWidth / 2, y = plot.clientHeight / 2) {
  const next = factor ? Math.min(st.diagram === "map" ? 12 : 2.8, Math.max(0.5, st.zoom * factor)) : 1
  if (factor && next === st.zoom) return
  const anchorX = (plot.scrollLeft + x) / plot.scrollWidth
  const anchorY = (plot.scrollTop + y) / plot.scrollHeight
  st.zoom = next
  draw()
  if (factor) plot.scrollTo(anchorX * plot.scrollWidth - x, anchorY * plot.scrollHeight - y)
  else plot.scrollTo(0, 0)
}
plot.addEventListener(
  "wheel",
  (e) => {
    if (!e.deltaY || !hasDiagram()) return
    e.preventDefault()
    const rect = plot.getBoundingClientRect()
    // Scale small trackpad deltas proportionally, up to one button step per event.
    const delta = e.deltaMode === WheelEvent.DOM_DELTA_PIXEL ? e.deltaY / 100 : e.deltaY
    const steps = Math.max(-1, Math.min(1, -delta))
    zoom(1.25 ** steps, e.clientX - rect.left, e.clientY - rect.top)
  },
  { passive: false },
)
// Drag the empty canvas with the mouse. Touch keeps native scrolling.
let drag
plot.addEventListener("pointerdown", (e) => {
  if (e.button !== 0 || e.pointerType !== "mouse" || !hasDiagram() || e.target.closest("[data-key]"))
    return
  if (plot.scrollWidth <= plot.clientWidth && plot.scrollHeight <= plot.clientHeight) return
  drag = { left: plot.scrollLeft + e.clientX, top: plot.scrollTop + e.clientY }
  plot.setPointerCapture(e.pointerId)
  plot.classList.add("moving")
})
plot.addEventListener("pointermove", (e) => {
  if (drag) plot.scrollTo(drag.left - e.clientX, drag.top - e.clientY)
})
plot.addEventListener("lostpointercapture", () => {
  drag = null
  plot.classList.remove("moving")
})
$("minus").onclick = () => zoom(0.8)
$("plus").onclick = () => zoom(1.25)
$("fit").onclick = () => zoom()
$("expand").onclick = () => {
  document.body.classList.toggle("focus")
  $("expand").setAttribute("aria-pressed", document.body.classList.contains("focus"))
}
for (const btn of document.querySelectorAll("[data-tab]")) btn.onclick = () => selectTab(btn.dataset.tab)
$("home").onclick = () => {
  document.body.classList.remove("focus")
  selectTab("graph")
  window.scrollTo(0, 0)
}
$("inspect").addEventListener("click", (e) => {
  if (e.target.closest("#inspectMore")) targetModal(st.focus || root())
})
function targetModal(k, a) {
  modal(
    "目标详情 · " + nameOf(k),
    details(k, a),
    () => {
      st.diagram = "map"
      inspectTarget(k)
    },
    "定位到证明图",
  )
  $("body").onclick = (e) => {
    const node = e.target.closest("[data-key]")
    if (node) targetModal(node.dataset.key)
  }
}
$("schedule").onclick = (e) => {
  const row = e.target.closest("[data-key]")
  if (row) targetModal(row.dataset.key, row.dataset.attempt)
}
$("summary").onclick = (e) => {
  if (!e.target.closest("#export") || !st.summary) return
  const { summary, events, accepted, usage, graph } = st
  const { source: omitted, ...configuration } = st.config
  downloadJSON({ configuration, summary, events, accepted, usage, graph }, currentFile + ".report.json")
}
function downloadJSON(data, filename) {
  const url = URL.createObjectURL(
    new Blob([JSON.stringify(data, null, 2) + "\n"], {
      type: "application/json",
    }),
  )
  const a = document.createElement("a")
  a.href = url
  a.download = filename
  a.click()
  setTimeout(() => URL.revokeObjectURL(url), 1000)
}
$("history").onclick = () => {
  modal(
    "运行记录",
    history.length
      ? "<p>仅保留此标签页最近 10 次的源码和结果，关闭标签页后清除。</p>" +
          history
            .map(
              (v, i) =>
                `<button class="cardline" data-history="${i}">${icon("history")}<span><strong>${h(v.file)}　${h(schedulers[v.config.scheduler])}</strong><small>${new Date(v.when).toLocaleString("zh-CN")}　${h(fmt(v.data.summary.wall_s))}</small></span>${badge(verdicts[v.data.summary.verdict], tone(v.data.summary.verdict))}</button>`,
            )
            .join("") +
          '<button class="text" id="clear">清空记录</button>'
      : empty("history", "暂无运行记录", "完成验证后，可以在这里重新查看本标签页中的结果。"),
  )
  $("body").onclick = (e) => {
    if (e.target.id === "clear" && confirm("清空此标签页保存的运行记录？")) {
      history = []
      try {
        sessionStorage.removeItem(keyHistory)
      } catch {}
      dlg.close()
      toast("记录已清空")
    }
    const item = e.target.closest("[data-history]")
    if (item) {
      const v = history[Number(item.dataset.history)]
      replaceDraft(v.config, v.file, v.data)
    }
  }
}
$("help").onclick = () =>
  modal(
    "使用说明",
    `<h3>验证自己的代码</h3><p>导入或粘贴带 ensures 合约的 C 文件，最大 64 KiB。可同时选择配套的 .hints.json 文件。源码始终只读，复制时不包含候选提示。</p>
 <h3>在源码位置添加提示</h3><p>点击行号旁的「＋」在完整语句后添加断言，或在可归纳的 while 前添加候选不变式。循环后还有语句时，需要同时填写退出切点断言。多个候选逐个尝试，需要同时成立请用 &amp;&amp; 连接。「已采纳」表示该候选进入了通过重放的证明。点击提示可修改，隐藏仅改变显示。函数体里的 ACSL 注解不会自动成为候选。</p>
 <h3>工具与配方如何选择</h3><p>工作台默认开放全部通用工具、规则与内置配方。规划器先尝试翻译每个目标，再比较整条证明路线的代价。点击「选择依据」可查看可用工具、各次派发的估价和重放后采纳的工具。全局自适应会利用本次反馈，全局冻结使用默认估值。两者都会跳过失效路线。</p>
 <h3>读懂图和结果</h3><p>自动全图从左到右展示每个目标，同一框里的路线择一，同一圆点引出的前提要全部满足。用鼠标滚轮缩放，拖动空白处平移。点击节点可放大定位，点击缩放百分比恢复全图。选择「简图」或「局部」可看精简结构，切换列表可检查全部目标。选择「调度时间线」查看尝试与反例。只有根证明通过独立重放才显示验证通过。网页运行后自动清理完整回执。</p>
 <h3>返回值范围</h3><p>点击函数开头的「＋」添加候选范围。<code>\\result</code> 是函数真正返回的值。范围适用于整个函数，必须由证明器验证。普通切点断言仍须引用当前位置可见的变量。</p>
 <h3>本机服务</h3><p>单次只接受一个任务，关闭页面后已启动的任务仍可能执行至时限。本地服务在线不代表镜像齐全。可在终端使用 <code>veriplanner doctor</code> 检查工具。</p>`,
  )

$("settings").onclick = $("tools").onclick = () =>
  configure(catalog, modal, () => {
    syncSchedulers()
    dirty = true
    if (st.config.source.trim()) preview()
    else render()
  })
$("choices").onclick = (event) => {
  const tool = event.target.closest("[data-inspect-tool]")
  if (tool) {
    inspectTool(tool.dataset.inspectTool, catalog, modal)
    $("body").onclick = (e) => {
      const target = e.target.closest("[data-key]")
      if (target) targetModal(target.dataset.key)
    }
    return
  }
  const node = event.target.closest("[data-key]")
  if (node) targetModal(node.dataset.key, node.dataset.attempt)
}
$("dialog").addEventListener("close", () => {
  $("body").onclick = null
})
new ResizeObserver(() => {
  if (st.tab === "graph" && st.graph) draw()
}).observe($("plot"))
async function health() {
  try {
    const r = await fetch("/health")
    if (!r.ok) throw Error()
    $("health").className = "on"
    $("health").textContent = "本地服务在线"
  } catch {
    $("health").className = "off"
    $("health").textContent = "服务离线"
  }
}
health()
setInterval(health, 20000)
try {
  const saved = JSON.parse(sessionStorage.getItem(keyHistory) || "[]")
  if (Array.isArray(saved)) history = saved
} catch {}
try {
  const settings = await fetch("/workbench/catalog")
  if (!settings.ok) throw Error("catalog unavailable")
  catalog = await settings.json()
  await openDraft(configFor({ source: "" }), "未导入文件")
} catch {
  error("工作台载入失败，请检查本地服务并刷新。")
}
