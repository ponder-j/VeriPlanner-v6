const paths = {
  workspace: "M3 4h18v16H3zM3 9h18M10 9v11",
  library: "M4 4v16m5-16v16m5-15 5 14M2 20h9m1-14 4-2m1 16 4-2",
  history: "M3 11a9 9 0 1 1 2 7M3 5v6h6m3-4v6l4 2",
  chart: "M4 4v16h17M8 16v-5m5 5V6m5 10V9",
  help: "M21 12a9 9 0 1 1-18 0 9 9 0 0 1 18 0M9 9a3 3 0 1 1 5 2.2c-1.3 1-2 1.3-2 2.5M12 17h.01",
  down: "m6 9 6 6 6-6",
  right: "m9 6 6 6-6 6",
  upload: "M12 16V3M6 9l6-6 6 6M4 15v5h16v-5",
  download: "M12 3v13M6 10l6 6 6-6M4 17v4h16v-4",
  plus: "M12 5v14M5 12h14",
  minus: "M5 12h14",
  x: "M6 6l12 12M18 6 6 18",
  layers: "m12 3 10 5-10 5L2 8zM2 12l10 5 10-5M2 16l10 5 10-5",
  clock: "M21 12a9 9 0 1 1-18 0 9 9 0 0 1 18 0M12 7v5l3 2",
  sliders: "M3 6h5m4 0h9M3 12h10m4 0h4M3 18h3m4 0h11M8 4h4v4H8zM13 10h4v4h-4zM6 16h4v4H6z",
  play: "M6 3v18l15-9z",
  code: "m7 7-5 5 5 5m10-10 5 5-5 5M14 4l-4 16",
  copy: "M9 9h12v12H9zM15 6V3H3v12h3",
  undo: "M4 11a8 8 0 1 1 1 6M4 5v6h6",
  braces:
    "M9 3H7a2 2 0 0 0-2 2v4l-2 3 2 3v4a2 2 0 0 0 2 2h2M15 3h2a2 2 0 0 1 2 2v4l2 3-2 3v4a2 2 0 0 1-2 2h-2",
  edit: "M3 17 17 3l4 4L7 21H3zM14 6l4 4",
  chip: "M5 5h14v14H5zM9 9h6v6H9zM9 2v3m6-3v3M9 19v3m6-3v3M2 9h3m-3 6h3m14-6h3m-3 6h3",
  network: "M9 2h6v5H9zM3 16h6v5H3zm12 0h6v5h-6zM12 7v5m-6 4v-4h12v4",
  bars: "M3 5h9v3H3zM8 11h12v3H8zM13 17h8v3h-8z",
  shield: "m12 2 8 3v7q0 6-8 10-8-4-8-10V5zM8 12l3 3 5-6",
  expand: "M9 4H4v5m11-5h5v5M4 15v5h5m11-5v5h-5",
  check: "M4 12l5 5L20 6",
  file: "M5 3h9l5 5v13H5zM14 3v6h5M9 13h6m-6 4h4",
  external: "M14 4h6v6M20 4 10 14m1-9H4v15h15v-7",
  loop: "M5 6h13l-3-3m3 3-3 3M19 18H6l3-3m-3 3 3 3M3 8v6m18-4v6",
  branch: "M6 3v12a5 5 0 0 0 10 0V9m-4 4 4-4 4 4M3 6l3-3 3 3",
  warn: "M12 3 2 21h20zM12 9v5m0 3v.1",
}
export const $ = (id) => document.getElementById(id)
export const escape = (value) =>
  String(value ?? "").replace(
    /[&<>"']/g,
    (s) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" })[s],
  )
export function icon(id) {
  return `<svg aria-hidden="true" viewBox="0 0 24 24" fill="${id === "play" ? "currentColor" : "none"}" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="${paths[id]}"/></svg>`
}
export const labels = {
  z3: "Z3",
  "lean4-real": "Lean4 Real",
  "lean4-bv": "Lean4 BV",
  "esbmc-bitwuzla": "ESBMC · Bitwuzla",
  "esbmc-z3": "ESBMC · Z3",
  "framac-wp": "Frama-C WP",
  "coq-interval": "CoqInterval",
  gappa: "Gappa",
  cbmc: "CBMC",
}
export const schedulers = {
  auto: "全局自适应",
  "auto-frozen": "全局冻结",
  adaptive: "局部自适应",
  static: "静态调度",
  sequential: "顺序调度",
  parallel: "并行调度",
  joint: "共享自适应",
  "joint-frozen": "共享冻结",
  frozen: "范围局部冻结",
}
export const actions = {
  direct: "直接验证",
  seq: "顺序切分",
  while: "循环归纳",
  domain: "领域策略",
  partition: "输入分区",
  verify: "直接验证",
  split_post: "拆分合取",
  frame_return: "返回值推论",
  consequence: "后果规则",
  conditional: "条件分支",
  guarded_return: "条件覆盖",
  partition_join: "合并子域",
  error_decomp: "误差分解",
  rel_error_decomp: "相对误差分解",
}
export const verdicts = {
  PROVED: "已证明",
  TIMEOUT: "超时",
  ERROR: "运行错误",
  DISPROVED: "已反驳",
  CANCELLED: "已取消",
  REJECTED: "核查拒绝",
  UNCLOSED: "未闭合",
  UNKNOWN: "未知",
  UNSUPPORTED: "不支持",
  RUNNING: "运行中",
}
export const tone = (v) =>
  v === "PROVED"
    ? "good"
    : ["DISPROVED", "ERROR", "REJECTED"].includes(v)
      ? "bad"
      : ["TIMEOUT", "UNKNOWN", "UNCLOSED", "UNSUPPORTED"].includes(v)
        ? "warn"
        : ""
export const fmt = (s) =>
  s == null ? "—" : s < 0.001 ? "<1 ms" : s < 1 ? Math.round(s * 1000) + " ms" : s.toFixed(2) + " s"
export const display = (tool) => (Object.hasOwn(labels, tool) ? labels[tool] : tool)
export const pretty = (value) =>
  String(value || "")
    .replaceAll("vp_pre_", "入口_")
    .replaceAll("vp_value", "返回值")
export const state = {
  config: null,
  graph: null,
  summary: null,
  events: [],
  accepted: {},
  focus: null,
  tab: "graph",
  zoom: 1,
  diagram: "map",
  busy: false,
  phase: "",
  planId: null,
  usage: null,
  branch: null,
}
export function group(key) {
  return state.graph.routes.filter((r) => r.target === key)
}
export function byKey(key) {
  return state.events.filter((e) => e.target === key)
}
export const winner = (k) => state.accepted[k]
export function goalStatus(key) {
  if (winner(key)) return "ACCEPTED"
  const events = byKey(key)
  return (
    ["PROVED", "DISPROVED", "RUNNING"].find((v) => events.some((e) => e.verdict === v)) ||
    events.at(-1)?.verdict ||
    ""
  )
}
export function nameOf(key) {
  const index = Object.keys(state.graph.goals).indexOf(key)
  return "G" + String(index + 1).padStart(2, "0")
}
export const root = () => Object.values(state.graph?.roots || {})[0]

// Keep the actual ACSL binding visible. Render numbers from the original
// strings so the editor, proof route and diagram agree even for long decimals.
export const rangePost = (lower, upper) => `${lower} <= \\result <= ${upper}`
export const rangeLabel = (lower, upper) => rangePost(lower, upper).replaceAll("<=", "≤")
