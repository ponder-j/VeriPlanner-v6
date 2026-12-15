import {
  $,
  state as st,
  escape as h,
  actions,
  display,
  verdicts,
  tone,
  winner,
  nameOf,
  icon,
  group,
  byKey,
  pretty,
  schedulers,
  root,
  fmt,
} from "./ui.js"
export function panel(id) {
  st.tab = id
  for (const b of document.querySelectorAll("[data-tab]")) {
    const active = b.dataset.tab === id
    b.setAttribute("aria-selected", active)
    $(b.dataset.tab).hidden = !active
  }
}
export const badge = (label, color = "") => `<span class="pill ${color}">${h(label)}</span>`
export function trace() {
  if (st.tab !== "schedule") return
  const events = st.events
  const span = Math.max(0.001, ...events.map((e) => e.started_s + (e.worker_s ?? 0)))
  let html = `<div class="split"><h3>按派发顺序</h3><span class="sm">${events.length} 次尝试</span></div>`
  if (!events.length) {
    $("schedule").innerHTML = empty(
      "bars",
      st.busy ? "等待任务派发" : st.summary ? "没有可执行的任务" : "还没有调度记录",
      "开始验证后，这里按实际派发顺序显示证明器和组合任务。",
    )
    return
  }
  html += `<div class="trace tracehead"><span>工具 / 规则</span><div class="split"><span>0</span><span>${h(fmt(span))}</span></div><span>执行时长</span><span>结果</span></div>`
  for (const e of events) {
    const win = winner(e.target) === e.route
    html += `<button class="trace" data-key="${e.target}" data-attempt="${e.order}">
   <span class="label">${h(display(e.tool) || actions[e.action] || e.action)}
   <small>#${e.order} · ${nameOf(e.target)} ${e.backup_for ? "备用" : ""}</small></span>
   <span class="track"><i style="left:${Math.min(99, (e.started_s / span) * 100)}%;width:${((e.worker_s || 0) / span) * 100}%" class="${win ? "win" : tone(e.verdict) === "bad" || tone(e.verdict) === "warn" ? "miss" : ""}"></i></span>
   <span>${h(fmt(e.worker_s))}</span><span class="${tone(e.verdict)}">${verdicts[e.verdict] || "等待中"}${win ? " ✓" : ""}</span></button>`
  }
  $("schedule").innerHTML =
    html +
    '<p class="sm" style="margin-top:14px">横条表示工作线程执行区间，包含排队和清理。✓ 表示最终采纳。点击任一行检查目标、时间片与局部反例。</p>'
}
export function empty(symbol, heading, message) {
  return `<div class="empty">${icon(symbol)}<h3>${h(heading)}</h3><p>${h(message)}</p></div>`
}
export function summary() {
  const r = st.summary
  if (!r) {
    $("summary").innerHTML = empty(
      "shield",
      st.busy ? "验证进行中" : "等待验证",
      "所有根目标完成后，引擎将自动核对源码、获选路线和证明回执。",
    )
    return
  }
  const pass = r.verdict === "PROVED" && r.audit_ok === true
  const failMsg = {
    TIMEOUT: "本次搜索未能在预算内完成。可检查时间线、增大时限或切换调度策略。",
    UNCLOSED: "候选路线已耗尽或没有可用路线。检查辅助命题、配置和工具适用范围。",
    DISPROVED: "根目标被反驳，请检查合约和相关反例。",
    ERROR: "验证或重放时发生错误。请检查部署、工具镜像与资源限制。",
  }
  const accepted = st.events.filter((e) => e.route === winner(e.target))
  const rootAction = Object.values(r.roots)
    .filter(Boolean)
    .map((v) => actions[v] || v)
    .join("、")
  const tools = Array.from(
    new Set(accepted.filter((e) => e.action === "verify").map((e) => display(e.tool))),
  )
  const status = pass ? "根目标通过独立重放" : failMsg[r.verdict] || "尚未通过独立重放。"
  const rows = [
    ["入口函数", Object.keys(r.roots).join("、")],
    ["调度策略", schedulers[r.scheduler]],
    ...(["auto", "auto-frozen"].includes(r.scheduler)
      ? [["代价来源", r.policy_options?.online ? "默认估值与本轮反馈" : "默认估值，冻结估价"]]
      : []),
    ["根规则", rootAction || "—"],
    ["重放核查", pass ? "通过" : "没有通过重放的根证明"],
    ["采纳的证明器", tools.join("、") || "—"],
    ["已采纳路线", accepted.length + " 条"],
    ["候选计划", r.goals + " 个目标，" + r.routes + " 条路线"],
    ["跳过的候选", st.graph.rejected + " 个"],
    ["建图 / 搜索 / 重放阶段", [r.plan_s, r.search_s, r.replay_s].map(fmt).join(" / ")],
    [
      "资源峰值 / 上限",
      st.usage.peakSlots +
        " / " +
        r.limits.max_slots +
        " 槽　" +
        st.usage.peakMemMb +
        " / " +
        r.limits.max_mem_mb +
        " MiB 预约",
    ],
    ["计划标识", r.plan_id],
  ]
  $("summary").innerHTML =
    `<div class="verdict ${pass ? "good" : "bad"}"><h3>${icon(pass ? "shield" : "warn")}${pass ? "验证通过" : verdicts[r.verdict] || "验证未完成"} · ${h(r.verdict)}</h3><p>${h(status)}</p></div>
 <div class="stats">${[
   ["总耗时", fmt(r.wall_s)],
   ["工具调用 / 全部尝试", st.events.filter((e) => e.action === "verify").length + " / " + r.attempts],
   ["预约槽秒", st.usage.slotSeconds.toFixed(2)],
 ]
   .map(([k, v]) => `<div><span class="sm">${k}</span><b>${h(v)}</b></div>`)
   .join("")}</div>
 <div class="split"><h3>验证详情</h3><button class="text" id="export">${icon("download")}导出摘要</button></div>
 <table class="data">${rows.map(([k, v]) => `<tr><td>${h(k)}</td><td>${h(v)}</td></tr>`).join("")}</table><p class="sm">搜索预算与最终耗时分别计量。网页只保留查看用的摘要，完整的可重放证据请用 CLI 保存。</p>`
}
export function details(key, attempt) {
  const g = st.graph.goals[key]
  const events = byKey(key).filter((e) => !attempt || e.order === Number(attempt))
  let body =
    `<h3>证明义务</h3><table class="data">` +
    [
      ["前置条件", g.pre],
      ["语句", g.body || "空语句，检查逻辑蕴含"],
      ["正常出口", g.normal_post],
      ["返回条件", g.return_post],
    ]
      .map(([k, v]) => `<tr><td>${k}</td><td><pre class="codeblock">${h(v)}</pre></td></tr>`)
      .join("") +
    "</table>"
  if (events.length)
    body +=
      "<h3>实际尝试</h3>" +
      events
        .map(
          (
            e,
          ) => `<div class="line"><strong>#${e.order}　${h(display(e.tool) || actions[e.action] || e.action)}</strong>${badge(verdicts[e.verdict], tone(e.verdict))}${winner(key) === e.route ? badge("已采纳", "good") : ""}</div>
 <p class="sm">${e.decision ? "选择代价 " + e.estimate_s.toFixed(3) : "估计 " + h(fmt(e.estimate_s))}　时间片 ${h(fmt(e.timeout_s))}　执行 ${h(fmt(e.worker_s))}　核查 ${h(fmt(e.checker_s))}</p>
 ${
   e.witness
     ? `<p class="bad">局部反例　${h(
         Object.entries(e.witness)
           .map(([k, v]) => k + " = " + v)
           .join(", ") || "存在可满足的反例查询",
       )}</p>`
     : ""
 }`,
        )
        .join("")
  body +=
    "<h3>候选路线</h3>" +
    group(key)
      .map(
        (
          r,
        ) => `<div class="line"><b>${h(display(r.tool) || actions[r.action] || r.action)}</b><span class="sm">${h(r.tactic)}</span>${winner(key) === r.id ? badge("已采纳", "good") : ""}</div>
 ${Object.entries(r.params)
   .map(([k, v]) => `<p class="codeblock">${h(k)} = ${h(pretty(v))}</p>`)
   .join("")}
 <div class="taglist">${r.premises.map((k) => `<button data-key="${k}">${nameOf(k)}</button>`).join("")}</div>`,
      )
      .join("")
  if (!group(key).length) body += "<p>当前配置中没有适用工具或规则。</p>"
  if (key !== root())
    body +=
      '<h3>被以下目标引用</h3><div class="taglist">' +
      [...new Set(st.graph.routes.filter((r) => r.premises.includes(key)).map((r) => r.target))]
        .map((k) => `<button data-key="${k}">${nameOf(k)}</button>`)
        .join("") +
      "</div>"
  return body
}
