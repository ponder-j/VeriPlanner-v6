// Pure, deterministic graph geometry. No DOM, verification state or solver calls.
// A goal owns a row per alternative, with one outgoing port for its AND group.
// The caller supplies dimensions so the same layout works for different labels.

const COLUMN_GAP = 68
const ROW_GAP = 10
const MARGIN = 10
const limit = 12000

export function layout(plan, measure) {
  const roots = new Map(Object.entries(plan.roots).map(([name, key]) => [key, name]))
  const nodes = Object.keys(plan.goals).map((key, index) => ({
    key,
    index,
    root: roots.get(key),
    routes: [],
    incoming: [],
    outgoing: [],
    rank: 0,
  }))
  const goals = new Map(nodes.map((n) => [n.key, n]))
  if (!nodes.length || nodes.length + plan.routes.length > limit) return null
  const edges = []
  function connect(from, key, route, index) {
    const to = goals.get(key)
    if (!from || !to || edges.length >= limit) return false
    const edge = { from, to, route, index, points: [] }
    edges.push(edge)
    from.outgoing.push(edge)
    to.incoming.push(edge)
    return true
  }

  for (const r of plan.routes) {
    const n = goals.get(r.target)
    if (!n) return null
    n.routes.push(r)
    for (const [i, key] of r.premises.entries()) {
      if (!connect(n, key, r, i)) return null
    }
  }
  for (const [key, deps] of Object.entries(plan.dependencies || {})) {
    for (const [i, dep] of deps.entries()) {
      if (!connect(goals.get(key), dep, null, i)) return null
    }
  }

  // Longest-path ranks ensure that a shared child follows ALL its parents.
  const queue = []
  for (const n of nodes) {
    n.pending = n.incoming.length
    if (!n.pending) queue.push(n)
    Object.assign(n, measure(n))
  }
  for (const n of queue) {
    for (const { to } of n.outgoing) {
      to.rank = Math.max(to.rank, n.rank + 1)
      if (--to.pending === 0) queue.push(to)
    }
  }
  if (queue.length !== nodes.length) return null

  const layers = []
  function insert(n) {
    n.left = []
    n.right = []
    const layer = (layers[n.rank] ??= [])
    n.seed = n.order = layer.length
    layer.push(n)
  }
  for (const n of nodes) insert(n)

  // Reserve lanes for links that span several columns. They must not cross a
  // goal box in an intervening layer, even when that box has many suppliers.
  let slots = nodes.length
  for (const edge of edges) {
    let prior = edge.from
    const port = edge.route ? prior.ports.get(edge.route.id) : prior.dependencyPort
    for (let rank = prior.rank + 1; rank <= edge.to.rank; rank++) {
      let next = edge.to
      if (rank !== edge.to.rank) {
        if (++slots > limit) return null
        next = { rank, height: 2 }
        insert(next)
        edge.points.push(next)
      }
      const offset = prior === edge.from ? port - prior.height / 2 : 0
      prior.right.push({ node: next, offset: -offset })
      next.left.push({ node: prior, offset })
      prior = next
    }
    edge.port = port
  }

  // Barycenter sweeps reorder siblings, never the premise array in the plan.
  // Include the port position so alternative rows fan out in the same order.
  const backwards = [...layers].reverse()
  const mean = (links, value) =>
    links.length ? links.reduce((sum, l) => sum + value(l), 0) / links.length : NaN
  for (let pass = 0; pass < 3; pass++) {
    for (const [columns, side] of [
      [backwards, "right"],
      [layers, "left"],
    ]) {
      for (const col of columns) {
        for (const n of col) {
          n.score = n[side].length
            ? mean(n[side], (l) => l.node.order + (side === "left" ? l.offset / l.node.height : 0))
            : n.order
        }
        col.sort((a, b) => a.score - b.score || a.seed - b.seed)
        col.forEach((n, i) => {
          n.order = i
        })
      }
    }
  }

  const sizes = layers.map((col) => col.reduce((h, n) => h + ROW_GAP + n.height, -ROW_GAP))
  const height = Math.max(...sizes)
  let x = MARGIN
  layers.forEach((column, i) => {
    const width = Math.max(...column.map((n) => n.width || 0))
    let y = (height - sizes[i]) / 2
    for (const n of column) {
      n.laneWidth = width
      n.x = x + (width - (n.width || 0)) / 2
      n.y = y
      y += n.height + ROW_GAP
    }
    x += width + COLUMN_GAP
  })
  // Pack neighbours without biasing all boxes toward one edge. Subtract
  // the mandatory gaps; the remaining slack is a non-decreasing sequence.
  for (let pass = 0; pass < 4; pass++) {
    for (const columns of [layers, backwards]) {
      for (const col of columns) {
        const slack = height - sizes[col[0].rank]
        if (!slack) continue
        const blocks = []
        let y = 0
        for (const [i, n] of col.entries()) {
          const ideal = mean([...n.left, ...n.right], (l) => l.node.y + l.node.height / 2 + l.offset)
          const value = Number.isFinite(ideal) ? ideal - n.height / 2 : n.y
          const block = { first: i, last: i, shift: value - y }
          while (blocks.length && blocks.at(-1).shift > block.shift) {
            const prev = blocks.pop()
            block.shift +=
              ((prev.shift - block.shift) * (prev.last - prev.first + 1)) / (i - prev.first + 1)
            block.first = prev.first
          }
          blocks.push(block)
          y += n.height + ROW_GAP
        }
        y = 0
        for (const block of blocks) {
          const shift = Math.min(slack, Math.max(0, block.shift))
          for (let i = block.first; i <= block.last; i++) {
            col[i].y = y + shift
            y += col[i].height + ROW_GAP
          }
        }
      }
    }
  }
  for (const col of layers) for (const n of col) n.y += MARGIN
  return { nodes, edges, width: x - COLUMN_GAP + MARGIN, height: height + 2 * MARGIN }
}
