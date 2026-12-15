// The source and JSON are separate inputs. All rows below are presentation only.
import { $, escape as h, icon, rangeLabel, rangePost, state as st } from "./ui.js"

const tokens =
  /\/\*[\s\S]*?(?:\*\/|(?![\s\S]))|\/\/[^\n]*|^[ \t]*#.*$|"(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])*'|\b(?:int|short|unsigned|float|double|void|long|uint\d+_t|int\d+_t|const|char|union|return|do|while|for|if|else|switch|break|continue|struct|static)\b|\b(?:0x[\da-fA-F]+|\d+(?:\.\d+)?)(?:u|ULL|f)?\b|\b[a-zA-Z_]\w*(?=\s*\()/gm

// Split tokens at source line boundaries, retaining multiline comment colour.
function highlight(source) {
  let result = "",
    end = 0
  for (const m of source.matchAll(tokens)) {
    result += h(source.slice(end, m.index))
    const token = m[0]
    end = m.index + token.length
    const cls = /^\d/.test(token)
      ? "num"
      : /^[\/\s#'"]/.test(token)
        ? "cm"
        : /^\s*\(/.test(source.slice(end, end + 6)) &&
            !["while", "if", "for", "switch", "return"].includes(token)
          ? "fn"
          : "kw"
    result += token
      .split("\n")
      .map((v) => '<span class="' + cls + '">' + h(v) + "</span>")
      .join("\n")
  }
  return result + h(source.slice(end))
}

// Map proposals to the exact root and prefix routes, not just a matching
// expression elsewhere. A successful unused leaf is never a winning cut.
export function proposals(hints, graph, accepted = {}) {
  const rows = []
  const root = Object.values(graph?.roots || {})[0]
  const routes = graph?.routes || []
  function add(kind, value, cut, ordinal, route, parent) {
    rows.push({
      kind,
      value,
      cut,
      ordinal,
      route,
      won:
        !!route &&
        accepted[route.target] === route.id &&
        (!parent || accepted[parent.target] === parent.id),
    })
  }
  function invariants(item, cut, target, parent) {
    for (const [i, v] of (item.invariants || []).entries()) {
      add(
        "inv",
        v,
        cut,
        i,
        routes.find((r) => r.target === target && r.action === "while" && r.params.invariant === v),
        parent,
      )
    }
  }
  for (const [i, range] of (hints?.return_ranges || []).entries()) {
    const { lower, upper } = range
    const edges = routes.filter(
      (r) => r.action === "frame_return" && r.params.return_post === rangePost(lower, upper),
    )
    // A shared range can be available to several conjuncts. Count it only if
    // an accepted frame actually used the corresponding code proof.
    const won = edges.some((r) => accepted[r.target] === r.id && !!accepted[r.premises[2]])
    rows.push({
      kind: "range",
      value: rangeLabel(lower, upper),
      cut: null,
      ordinal: i,
      route: edges[0],
      won,
    })
  }
  invariants(hints || {}, null, root)
  for (const [i, c] of (hints?.cuts || []).entries()) {
    const seq = routes.find(
      (r) =>
        r.target === root &&
        r.action === "seq" &&
        r.params.split_index === c.split_index &&
        r.params.R === c.assertion,
    )
    add("cut", c.assertion, i, null, seq)
    const left = seq?.premises[0]
    if (c.prefix_return_post)
      add(
        "exit",
        c.prefix_return_post,
        i,
        null,
        routes.find(
          (r) =>
            r.action === "consequence" &&
            r.target === left &&
            r.params.return_post === c.prefix_return_post,
        ),
        seq,
      )
    invariants(c, i, left, seq)
  }
  return rows
}

// Anchor by JS offsets, so two statements sharing a line can have distinct
// cut points. Line numbers refer to the original input even in split rows.
export function sourceRows(text, locations, hints, items, enabled = true) {
  const slots = new Map()
  const statements = locations?.statements || []
  const insert = (point, site) => {
    if (!slots.has(point)) slots.set(point, { sites: [], items: [] })
    slots.get(point).sites.push(site)
  }
  if (enabled) {
    if (
      locations?.body_start != null &&
      locations.return_type !== "void" &&
      !(locations.clause_count > 32)
    ) {
      insert(locations.body_start, {
        kind: "range",
        index: 0,
        line: locations.opening_line,
        atLineEnd: statements[0]?.line > locations.opening_line,
      })
    }
    for (const [i, s] of statements.entries()) {
      if (s.can_invariant) insert(s.start, { kind: "inv", index: s.index, line: s.line })
      // Keep a trailing comment with its line when the next statement begins below.
      if (s.can_cut)
        insert(s.end, {
          kind: "cut",
          index: s.index,
          line: s.end_line,
          atLineEnd: statements[i + 1]?.line > s.end_line,
        })
    }
  }
  const unplaced = []
  for (const item of items) {
    if (item.kind === "range") {
      const slot = slots.get(locations?.body_start)
      if (slot) slot.items.push(item)
      else unplaced.push(item)
      continue
    }
    const s =
      item.cut == null ? statements[0] : statements[(hints?.cuts?.[item.cut]?.split_index || 0) - 1]
    if (item.kind === "inv" && item.cut == null && statements.length !== 1) {
      unplaced.push(item)
      continue
    }
    const point = item.kind === "inv" ? s?.start : s?.end
    if (slots.get(point)?.sites.some((site) => site.kind === (item.kind === "inv" ? "inv" : "cut"))) {
      slots.get(point).items.push(item)
    } else unplaced.push(item)
  }
  const rows = []
  const points = [...slots.keys()].sort((a, b) => a - b)
  let offset = 0,
    cursor = 0
  const highlighted = highlight(text).split("\n")
  for (const [i, line] of text.split("\n").entries()) {
    let from = offset,
      continuation = false,
      before = []
    const limit = offset + line.length
    const emit = (to, after = []) => {
      const fragment = text.slice(from, to)
      const html = from === offset && to === limit ? highlighted[i] : highlight(fragment)
      rows.push({ line: i + 1, html, continuation, sites: [...before, ...after] })
      continuation = true
      before = []
    }
    while (cursor < points.length && points[cursor] <= limit) {
      const point = points[cursor++],
        slot = slots.get(point)
      const cuts = slot.sites.filter((s) => s.kind === "cut" || s.kind === "range")
      // Keep indentation with the statement that follows the proposals.
      if (text.slice(from, point).trim() || cuts.length) {
        const end = cuts[0]?.atLineEnd ? limit : point
        emit(end, cuts)
        from = end
      }
      if (slot.items.length) rows.push({ items: slot.items })
      before = slot.sites.filter((s) => s.kind === "inv")
    }
    if (!continuation || text.slice(from, limit).trim() || before.length) emit(limit)
    offset = limit + 1
  }
  return { rows, unplaced }
}

const kinds = { cut: "中间断言", inv: "循环不变式", exit: "提前返回", range: "返回范围" }
function hintRow(row) {
  const { kind, cut, ordinal, won, route } = row
  const id =
    kind === "inv"
      ? "I" + (ordinal + 1)
      : kind === "range"
        ? String.fromCharCode(65 + ordinal)
        : "C" + (cut + 1)
  const suffix =
    kind === "inv" && cut !== null && st.config.hints.cuts.length > 1 ? " · C" + (cut + 1) : ""
  const title = kinds[kind] + " " + id + suffix
  const premises = kind === "range" ? route?.premises.slice(2) : route?.premises
  const missed = premises?.some((key) =>
    st.events.some((e) => e.target === key && e.verdict === "DISPROVED"),
  )
  const status = won
    ? "已采纳"
    : !route && st.graph
      ? "未入图"
      : missed
        ? "已排除"
        : st.summary
          ? "未采纳"
          : "候选"
  const badge = `<span class="note-tag">${title}</span><code>${h(row.value)}</code><small>${status}</small>`
  const klass = `proposal ${kind} ${won ? "taken" : missed ? "excluded" : ""}`
  return `<button type="button" class="${klass}" data-kind="${kind}" data-cut="${cut ?? ""}" data-ordinal="${ordinal ?? ""}" title="编辑${title}" ${st.busy ? "disabled" : ""}>${badge}</button>`
}

function lineRow(row) {
  if (row.items) return '<div class="proposal-group">' + row.items.map(hintRow).join("") + "</div>"
  const buttons = row.sites
    .filter(
      (site) => site.kind === "range" || st.config.rules.includes(site.kind === "inv" ? "while" : "seq"),
    )
    .map((site) => {
      const title =
        site.kind === "range"
          ? "为函数返回值添加范围（\\result）"
          : site.kind === "inv"
            ? "在第 " + site.line + " 行循环前添加不变式"
            : "在第 " + site.index + " 条语句后添加断言"
      return `<button type="button" class="add-point ${site.kind}" data-add="${site.kind}" data-index="${site.index}" title="${title}" aria-label="${title}" ${st.busy ? "disabled" : ""}>${icon("plus")}</button>`
    })
    .join("")
  return `<div class="source-row" data-line="${row.line}"><span class="gutter">${buttons}<span aria-hidden="true">${row.continuation ? "↳" : row.line}</span></span><span class="source-text">${row.html}</span></div>`
}

function hintHelp(visible, hasRanges, locations, rules) {
  if (st.loading) return "正在定位语句…"
  if (!visible) return "显示提示后可查看候选及其插入位置。"
  if (hasRanges)
    return rules.includes("domain")
      ? "\\result 表示函数返回值。点击范围可编辑，点击函数旁的 ＋ 可新增。"
      : "要让返回值范围参与证明，请在配置中启用领域策略。"
  if (!locations) return "生成计划后，可在语句旁添加候选。"
  if (rules.length === 1 && rules[0] === "direct")
    return "当前直接验证整个函数。源码中的注解由证明器检查。"
  if (
    locations.return_type !== "void" &&
    locations.statements.length <= 1 &&
    !locations.statements[0]?.can_invariant
  )
    return "点击函数旁的 ＋ 为返回值 \\result 添加候选范围。"
  const available = locations.statements.some(
    (s) => (s.can_cut && rules.includes("seq")) || (s.can_invariant && rules.includes("while")),
  )
  return available ? "点击行号旁的 ＋ 添加，点击候选可编辑。" : "当前函数和规则下没有可添加提示的位置。"
}

export function showSource() {
  const c = st.config
  const text = c.source.replace(/\r\n?/g, "\n")
  const locations = st.graph?.locations
  const items = proposals(c.hints, st.graph, st.accepted)
  const visible = $("toggleHints").getAttribute("aria-pressed") === "true"
  const { rows, unplaced } = sourceRows(text, locations, c.hints, visible ? items : [], visible)
  const view = $("code"),
    top = view.scrollTop,
    left = view.scrollLeft
  if (text) view.innerHTML = rows.map(lineRow).join("")
  else view.innerHTML = '<div class="empty"><h3>导入 C 源码</h3><p>将文件拖到这里，或从上方粘贴带有 ACSL 合约的代码。</p></div>'
  view.scrollTop = top
  view.scrollLeft = left
  $("cursor").textContent = text ? text.split("\n").length + " 行" : ""
  $("toggleHints").textContent = visible ? "隐藏提示" : "显示提示"
  $("hintCount").textContent = items.length
  $("downloadHints").disabled = !items.length || st.busy
  const help = hintHelp(visible, c.hints?.return_ranges?.length, locations, c.rules)
  const bound =
    st.summary && items.length
      ? "本次采纳 " + items.filter((r) => r.won).length + " / " + items.length + " 条。"
      : ""
  $("hints").innerHTML =
    `<p>${bound}${help}</p>` +
    (!st.loading && unplaced.length
      ? `<div class="unplaced"><span>以下提示尚未匹配语句位置</span>${unplaced.map(hintRow).join("")}</div>`
      : "")
}
