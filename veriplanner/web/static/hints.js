import { $, escape as h, icon } from "./ui.js"

const validText = (s) => typeof s === "string" && s.trim().length > 0
const validFields = (obj, names) =>
  obj &&
  !Array.isArray(obj) &&
  typeof obj === "object" &&
  Object.keys(obj).every((k) => names.includes(k))
const validInvariants = (arr) => arr === undefined || (Array.isArray(arr) && arr.every(validText))
const maxRanges = 16
const decimalLength = 64

export function hasHints(data) {
  return Boolean(data?.cuts?.length || data?.invariants?.length || data?.return_ranges?.length)
}

// Preserve the user's spelling in JSON. A common integer scale avoids rounding
// long bounds to the same binary64 number when checking order and duplicates.
function scaledBound(text) {
  if (
    typeof text !== "string" ||
    text.length > decimalLength ||
    !/^-?(?:0|[1-9]\d*)(?:\.\d+)?$/.test(text)
  )
    throw Error("范围上下界须为十进制字符串，最长 64 个字符。请勿填写变量、指数或多余的前导零。")
  const [whole, fraction = ""] = text.split(".")
  return BigInt(whole + fraction.padEnd(decimalLength, "0"))
}

function validateRanges(ranges) {
  if (!Array.isArray(ranges) || ranges.length > maxRanges)
    throw Error("return_ranges 应为数组，最多包含 16 个返回值范围。")
  const seen = new Set()
  for (const row of ranges) {
    if (!validFields(row, ["lower", "upper", "clauses"]))
      throw Error("返回值范围只接受 lower、upper 和可选的 clauses。")
    const lower = scaledBound(row.lower)
    const upper = scaledBound(row.upper)
    if (lower > upper) throw Error("返回值范围的下界不能大于上界。")
    const key = String(lower) + "," + String(upper)
    if (seen.has(key)) throw Error("返回值范围重复。请将相同范围的条件编号合并填写。")
    seen.add(key)
    const ids = row.clauses
    if (
      ids !== undefined &&
      (!Array.isArray(ids) ||
        !ids.length ||
        ids.length > 32 ||
        ids.some((id) => !Number.isInteger(id) || id < 1 || id > 32) ||
        new Set(ids).size !== ids.length)
    )
      throw Error("clauses 应为不重复的条件编号数组，编号从 1 到 32。适用全部条件时可省略此字段。")
  }
}

export function parseHints(text, fn) {
  if (!text.trim()) return {}
  let data
  try {
    data = JSON.parse(text)
  } catch {
    throw Error("JSON 格式错误，请检查括号和反斜杠转义。")
  }
  if (
    !validFields(data, ["function", "cuts", "invariants", "return_ranges"]) ||
    (data.function !== undefined &&
      (!validText(data.function) || !/^[a-zA-Z_]\w{0,127}$/.test(data.function))) ||
    !validInvariants(data.invariants) ||
    (data.cuts !== undefined &&
      (!Array.isArray(data.cuts) ||
        data.cuts.some(
          (c) =>
            !validFields(c, ["split_index", "assertion", "prefix_return_post", "invariants"]) ||
            !Number.isSafeInteger(c.split_index) ||
            c.split_index < 1 ||
            !validText(c.assertion) ||
            (c.prefix_return_post !== undefined && !validText(c.prefix_return_post)) ||
            !validInvariants(c.invariants),
        )))
  )
    throw Error("请检查切点序号、断言和不变式，或选择 .hints.json 文件。")
  if (fn && data.function && data.function !== fn)
    throw Error("提示属于 " + data.function + "，当前入口为 " + fn + "。")
  if (data.return_ranges !== undefined) validateRanges(data.return_ranges)
  const count =
    (data.return_ranges || []).length +
    (data.invariants || []).length +
    (data.cuts || []).reduce((sum, c) => sum + 1 + (c.invariants || []).length, 0)
  if (count > 32) throw Error("切点、不变式和返回值范围合计不能超过 32 个。")
  return data
}

export function checkSites(data, locations) {
  if (!locations || !data) return
  if (data.function && data.function !== locations.function) throw Error("提示与当前函数不匹配。")
  if (data.return_ranges?.length) {
    if (locations.return_type === "void") throw Error("void 函数没有可限定的返回值。")
    const count = locations.clause_count
    if (Number.isInteger(count)) {
      if (count > 32) throw Error("返回值范围最多支持 32 个返回条件。")
      if (data.return_ranges.some((r) => r.clauses?.some((id) => id > count)))
        throw Error("当前函数只有 " + count + " 个返回条件，请检查范围的条件编号。")
    }
  }
  const rows = locations.statements || []
  if (data.invariants?.length && !(rows.length === 1 && rows[0].can_invariant))
    throw Error(
      "顶层 invariants 只适用于函数体只有一个 while 的情况。若循环后还有语句，请把它写在第一个切点内。",
    )
  for (const c of data.cuts || []) {
    const row = rows[c.split_index - 1]
    if (!row?.can_cut) throw Error("第 " + c.split_index + " 条语句后不能切分，切点两侧都要有完整语句。")
    if (c.invariants?.length && !row.can_invariant)
      throw Error("第 " + c.split_index + " 个位置的左段不是可单独归纳的 while。")
  }
}

export async function readHints(file, fn) {
  if (file.size > 65536) throw Error("提示文件不能超过 64 KiB。")
  const text = await file.text()
  if (!text.trim()) throw Error("提示文件为空。")
  return parseHints(text, fn)
}

function cut(data = {}, locations) {
  const el = document.createElement("div")
  el.className = "cut"
  const rows = locations?.statements?.filter((row) => row.can_cut)
  const index = data.split_index || rows?.[0]?.index || 1
  const where = rows
    ? `<select class="index" aria-label="切点位置">${rows.map((s) => `<option value="${s.index}" ${index === s.index ? "selected" : ""}>第 ${s.index} 条语句后 · L${s.end_line}</option>`).join("")}</select>`
    : `第 <input type="number" min="1" class="index" aria-label="切点位置" value="${index}"> 条顶层语句之后`
  el.innerHTML = `<div class="split"><label>切点位置　${where}</label>
 <button class="text remove">删除切点</button></div>
 <label>中间断言<input class="assertion" spellcheck="false" placeholder="例如 x == 0" value="${h(data.assertion)}"></label>
 <label class="inv-field">循环不变式（每行一个候选）<textarea rows="${Math.min(7, Math.max(2, data.invariants?.length || 0))}" class="invs" spellcheck="false" placeholder="例如 0 <= x <= 1024">${h(data.invariants?.join("\n"))}</textarea></label>
 <label>前缀提前返回条件（可选）<input class="exit" spellcheck="false" value="${h(data.prefix_return_post)}"></label>`
  const select = el.querySelector(".index")
  function sync() {
    const enabled = !rows || !!locations.statements[Number(select.value) - 1]?.can_invariant
    el.querySelector(".inv-field").hidden = !enabled
  }
  select.onchange = sync
  sync()
  el.querySelector(".remove").onclick = () => el.remove()
  return el
}

function updateRanges() {
  const entries = Array.from($("ranges").children)
  entries.forEach((el, i) => {
    el.querySelector("strong").textContent = "范围 " + String.fromCharCode(65 + i)
  })
  $("addRange").disabled = entries.length >= maxRanges
}

function rangeEntry(data = {}) {
  const el = document.createElement("div")
  el.className = "cut range-entry"
  el.innerHTML = `<div class="split"><strong></strong><button class="text remove">删除范围</button></div>
 <div class="range-fields">
 <label>下界<input class="lower" spellcheck="false" placeholder="例如 -0.125" value="${h(data.lower)}"></label>
 <label>上界<input class="upper" spellcheck="false" placeholder="例如 0.25" value="${h(data.upper)}"></label>
 <label>条件编号（可选）<input class="clauses" spellcheck="false" placeholder="全部" value="${h(data.clauses?.join(", "))}"></label>
 </div>`
  el.querySelector(".remove").onclick = () => {
    el.remove()
    updateRanges()
  }
  return el
}

function readRange(el) {
  const value = (name) => el.querySelector("." + name).value.trim()
  const row = { lower: value("lower"), upper: value("upper") }
  const ids = value("clauses")
  if (ids) {
    if (!/^\d+(?:\s*[,，]\s*\d+)*$/.test(ids)) throw Error("请用逗号分隔条件编号，例如 1, 3。")
    row.clauses = ids.split(/[,，]/).map(Number)
  }
  return row
}

export function editHints(c, modal, submit, locations, target = {}) {
  let form = true
  const fn = c.functions[0] || locations?.function || c.hints?.function
  const toText = (a) => JSON.stringify(a, null, 2)
  const statements = locations?.statements
  const canCut = !statements || statements.some((row) => row.can_cut)
  const single = !statements || (statements.length === 1 && statements[0].can_invariant)
  const canRange = locations?.return_type !== "void" && !(locations?.clause_count > 32)
  const clauseInfo = locations?.clause_count ? "（共 " + locations.clause_count + " 项）" : ""
  let formFunction = fn
  function fill(data) {
    const cuts = data.cuts || []
    if (
      [
        ...(data.invariants || []),
        ...cuts.flatMap((c) => [c.assertion, c.prefix_return_post, ...(c.invariants || [])]),
      ].some((s) => /[\r\n]/.test(s || ""))
    )
      throw Error("含多行表达式，请在 JSON 中编辑，或将每个表达式改为一行再切换表单。")
    // Preserve an omitted function on import. New hints default to the selected entry.
    formFunction = hasHints(data) ? data.function : (data.function ?? fn)
    $("cuts").replaceChildren(...cuts.map((item) => cut(item, locations)))
    $("inv").value = (data.invariants || []).join("\n")
    $("ranges").replaceChildren(...(data.return_ranges || []).map(rangeEntry))
    updateRanges()
  }
  function fromForm(draft = false) {
    const lines = (s) =>
      s
        .split("\n")
        .map((v) => v.trim())
        .filter(Boolean)
    const result = {}
    if (formFunction) result.function = formFunction
    const cuts = Array.from($("cuts").children, (el) => {
      const field = (name) => el.querySelector("." + name).value.trim()
      const split_index = Number(field("index")),
        assertion = field("assertion")
      const invariants = el.querySelector(".inv-field").hidden ? [] : lines(field("invs"))
      if (!draft && (!Number.isInteger(split_index) || split_index < 1 || !assertion))
        throw Error("请填写每个切点的中间断言。")
      const row = { split_index, assertion }
      if (invariants.length) row.invariants = invariants
      if (field("exit")) row.prefix_return_post = field("exit")
      return row
    })
    const inv = lines($("inv").value)
    if (inv.length) result.invariants = inv
    if (cuts.length) result.cuts = cuts
    const ranges = Array.from($("ranges").children, readRange)
    if (ranges.length) result.return_ranges = ranges
    return result
  }
  function validate(text) {
    const obj = parseHints(text, fn)
    checkSites(obj, locations)
    return obj
  }
  modal(
    { inv: "添加循环不变式", cut: "添加中间断言", range: "添加返回值范围" }[target.add] ||
      "编辑辅助命题",
    `<div class="split"><div class="switch"><button id="formTab" aria-pressed="true">表单</button><button id="jsonTab" aria-pressed="false">JSON</button></div>
 <button class="text" id="hintImport">${icon("upload")}导入 JSON</button><input id="hintFile" type="file" accept=".json" hidden></div>
 <div id="formPane">
 <p class="sm" ${canCut || single ? "" : "hidden"}>${target.add === "inv" && !single ? "循环后还有语句，请在同一个切点中同时给出正常退出时的中间断言。" : "候选只写入提示 JSON。多个不变式逐项尝试，同时成立的条件请用 &amp;&amp; 连接。"}</p>
 <div id="cuts"></div><button class="text" id="addCut" ${canCut ? "" : "hidden"}>${icon("plus")}添加切点</button>
 <div id="fnHint" ${single ? "" : "hidden"}><label>整个函数的循环不变式（每行一个候选）<textarea id="inv" rows="3" spellcheck="false" placeholder="例如 0 <= x <= 10"></textarea></label></div>
 <div id="rangePane" ${canRange ? "" : "hidden"}>
 <h3>返回值范围</h3>
 <p class="sm"><code>\\result</code> 表示函数返回值，范围包含上下界。返回条件按合约中的合取项从 1 开始编号${h(clauseInfo)}。多个编号用逗号分隔，留空表示全部。</p>
 <div id="ranges"></div><button class="text" id="addRange">${icon("plus")}添加返回值范围</button>
 </div>
 ${!canCut && !single && !canRange ? "<p>当前函数没有可添加提示的位置。</p>" : ""}</div>
 <textarea hidden id="hintJson" spellcheck="false" aria-label="辅助命题 JSON"></textarea>
 <div class="split"><p class="sm">最多 32 个候选，其中返回值范围最多 16 个。</p><button class="text" id="hintClear">清空</button></div>`,
    () => {
      const obj = validate(form ? toText(fromForm()) : $("hintJson").value)
      submit(hasHints(obj) ? obj : null)
    },
    "保存并建图",
  )
  // A newly added cut may still be blank when the user switches to JSON.
  let formSnapshot
  function toggle(next) {
    const err = $("actions").firstChild
    err.textContent = ""
    if (next === form) return
    try {
      if (next) {
        if ($("hintJson").value !== formSnapshot) fill(validate($("hintJson").value))
      } else {
        formSnapshot = toText(fromForm(true))
        $("hintJson").value = formSnapshot
      }
      form = next
      $("formPane").hidden = !form
      $("hintJson").hidden = form
      $("formTab").setAttribute("aria-pressed", form)
      $("jsonTab").setAttribute("aria-pressed", !form)
    } catch (e) {
      err.textContent = e.message
    }
  }
  $("formTab").onclick = () => toggle(true)
  $("jsonTab").onclick = () => toggle(false)
  $("hintClear").onclick = () => {
    fill({})
    formSnapshot = undefined
    $("hintJson").value = ""
  }
  function addCut(index) {
    const el = cut({ split_index: index }, locations)
    $("cuts").append(el)
    return el
  }
  $("addCut").onclick = () => addCut().querySelector(".assertion").focus()
  function addRange() {
    if (!canRange) return
    if ($("addRange").disabled) {
      $("actions").firstChild.textContent = "最多可添加 16 个返回值范围。"
      return
    }
    const row = rangeEntry()
    $("ranges").append(row)
    updateRanges()
    row.querySelector(".lower").focus()
  }
  $("addRange").onclick = addRange
  $("hintImport").onclick = () => $("hintFile").click()
  $("hintFile").onchange = async (e) => {
    const file = e.target.files[0]
    if (!file) return
    const err = $("actions").firstChild
    try {
      const data = await readHints(file, fn)
      checkSites(data, locations)
      if (form) fill(data)
      $("hintJson").value = toText(data)
      err.textContent = ""
    } catch (ex) {
      err.textContent = ex.message
    } finally {
      e.target.value = ""
    }
  }
  try {
    checkSites(c.hints, locations)
    fill(c.hints || {})
  } catch (e) {
    // Preserve unplaceable JSON verbatim instead of snapping to the first select option.
    toggle(false)
    $("hintJson").value = toText(c.hints)
    $("actions").firstChild.textContent = e.message
    return
  }
  // Clicking a source row selects the corresponding field in the same form.
  const kind = target.add || target.kind
  if (!kind) return
  if (kind === "range") {
    if (target.add) addRange()
    else {
      const field = $("ranges").children[Number(target.ordinal)]?.querySelector(".lower")
      field?.focus()
      field?.select()
    }
    return
  }
  const index = Number(target.index)
  let row = target.cut ? $("cuts").children[Number(target.cut)] : null
  if (target.add && (!single || kind === "cut")) {
    if (kind === "inv")
      row = Array.from($("cuts").children).find(
        (el) => Number(el.querySelector(".index").value) === index,
      )
    row ??= addCut(index)
  }
  const field =
    kind === "inv"
      ? row?.querySelector(".invs") || $("inv")
      : row?.querySelector(kind === "exit" ? ".exit" : ".assertion")
  if (!field) return
  if (kind === "inv" && target.add && field.value) field.value += "\n"
  field.focus()
  if (kind === "inv") {
    const lines = field.value.split("\n")
    const i = target.add ? lines.length - 1 : Number(target.ordinal)
    const pos = lines.slice(0, i).reduce((n, line) => n + line.length + 1, 0)
    field.setSelectionRange(pos, pos + (lines[i]?.length || 0))
  } else field.select()
}
