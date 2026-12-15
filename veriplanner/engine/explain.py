"""Describe one saved run. No source loading, proof search or replay."""

from collections import defaultdict
from pathlib import Path

from veriplanner.ir.proof import read_json


def _code(text, limit=80):
    """Keep opaque expressions and diagnostics on one Markdown line."""
    value = " ".join(str(text).split())
    value = "".join(c for c in value if c.isprintable())
    if len(value) > limit:
        value = value[: limit - 1] + "…"
    return "`" + value.replace("`", "ˋ") + "`"


def _bindings(folder, report):
    if report["verdict"] != "PROVED" or not report["audit_ok"]:
        return {}, "本次运行没有形成通过重放的完整根证明。"
    path = folder / "evidence.json"
    if not path.is_file():
        return None, "运行记录显示通过重放，但缺少证据索引，无法判定最终采纳的路线。"
    evidence = read_json(path)
    proofs = evidence["proofs"]
    if (
        evidence.get("format") == "veriplanner.evidence.v6"
        or not proofs
        or any(not p.get("bindings") for p in proofs.values())
    ):
        return None, "运行记录显示通过重放。旧版证据缺少路线绑定，无法判定最终采纳的路线。"
    selected = {
        (target, binding["route"]): f"{name} #{binding['node']}"
        for name, proof in proofs.items()
        for target, binding in proof["bindings"].items()
    }
    return selected, "运行记录显示通过重放。最终采纳列按证据索引列出函数及证明树节点编号。"


def _domain_roles(action, count):
    if action in {"error_decomp", "rel_error_decomp"}:
        if count not in (3, 4):
            raise ValueError("expected three or four error premises")
        return ("预算", "舍入", "逼近", "规约")[:count]
    if action == "consequence":
        return ("前置条件", "正常出口", "返回出口", *(["标签出口"] * (count - 4)), "主体")
    roles = {
        "conditional": ("真分支", "假分支"),
        "frame_normal": ("入口条件", "主体"),
        "frame_return": ("入口条件", "返回条件", "主体"),
        "observe_normal": ("观测值",),
        "infeasible": ("输入域为空",),
    }
    return roles.get(action, tuple(f"前提 {i + 1}" for i in range(count)))


def _candidates(routes, labels, events, selected):
    by_goal = defaultdict(list)
    by_route = {}
    for event in events:
        outcome = f"#{event['order']} {event['verdict']}"
        if selected and (event["target"], event["route"]) in selected:
            outcome += "，已采纳"
        by_goal[event["target"]].append(outcome)
        by_route[event["route"]] = f"第 {event['order']} 次"
    for rid, route in routes.items():
        action = route["action"]
        domain = route["arguments"].get("domain")
        args = route["arguments"]["params"] if domain else route["arguments"]
        if action == "seq":
            description = f"第 {args['split_index']} 条语句后的断言 {_code(args['R'])}"
            roles = ("前缀", "后缀")
        elif action == "while":
            description = f"循环不变式 {_code(args['invariant'])}"
            roles = ("初始化", "保持", "退出")
        elif domain or action in {"error_decomp", "rel_error_decomp"}:
            roles = _domain_roles(action, len(route["premises"]))
            description = {
                "error_decomp": "绝对误差分解",
                "rel_error_decomp": "相对或混合误差分解",
            }.get(action, "")
        else:
            continue
        parts = []
        for role, goal in zip(roles, route["premises"], strict=True):
            outcomes = "、".join(by_goal[goal]) or "无尝试记录"
            parts.append(f"{role} {labels[goal]}（{outcomes}）")
        attempt = by_route.get(rid, "未执行组合")
        if selected and (route["target"], rid) in selected:
            attempt += "，已采纳"
        elif domain:
            attempt += "，采纳情况未知" if selected is None else "，未采纳"
        title = f"- {labels[route['target']]} {_code(action)}（{attempt}）"
        if domain:
            title += f"· 领域策略 {_code(domain['name'])}（版本 {_code(domain['version'])}）"
        if description:
            title += f"· {description}"
        if domain or action in {"error_decomp", "rel_error_decomp"}:
            yield title
            if args and action not in {"seq", "while"}:
                values = [
                    _code(f"{key}={value}", 4096 if key.startswith("eps_") else 150)
                    for key, value in args.items()
                    if value is not None
                ]
                if values:
                    yield f"  - 参数为 {'、'.join(values)}。"
            for part in parts:
                yield f"  - {part}。"
        else:
            yield f"{title}。{'，'.join(parts)}。"


def _partitions(routes, labels, goals):
    for route in routes.values():
        if route["action"] not in {"partition_join", "guarded_return"}:
            continue
        n = route["arguments"].get("logic_count", 1)
        side, cells = route["premises"][:n], route["premises"][n:]
        roles = ("覆盖", "正常出口", "返回出口")
        gate = "、".join(f"{labels[g]}（{label}）" for g, label in zip(side, roles))
        yield f"- {labels[route['target']]} 需要先证明 {gate}，再完成全部 {len(cells)} 个子目标。"
        for k in cells:
            yield f"  - {labels[k]} 在 {_code(goals[k]['pre'], 150)} 下求证。"


def explain(directory):
    """Produce a Markdown view of the recorded trials, including unused candidates."""
    folder = Path(directory)
    plan = read_json(folder / "plan.json")
    report = read_json(folder / "verification.json")
    events = sorted(read_json(folder / "schedule.json"), key=lambda e: e["order"])
    selected, status = _bindings(folder, report)
    routes = {r["id"]: r for r in plan["routes"]}
    labels = {k: f"G{i}" for i, k in enumerate(plan["goals"], 1)}
    names = "、".join(_code(name) for name in plan["roots"])
    lines = [
        f"# 验证记录 · {names}",
        "",
        (
            f"**{report['verdict']}** · {_code(report['scheduler'])} · {report['wall_s']:.3f} 秒 · "
            f"{len(labels)} 个目标 · {len(routes)} 条路线 · {len(events)} 次尝试"
        ),
        "",
        status,
        "",
    ]
    for name, target in plan["roots"].items():
        goal = plan["goals"][target]
        lines.append(f"- {labels[target]} {_code(name)} 的返回条件为 {_code(goal['return_post'], 110)}")
    if report.get("diagnostic"):
        lines.append(f"- 运行诊断为 {_code(report['diagnostic'], 140)}")

    candidates = list(_candidates(routes, labels, events, selected))
    if candidates:
        lines.extend(["", "## 候选与直接前提", "", *candidates])
    if any(e["verdict"] == "DISPROVED" and e["target"] not in plan["roots"].values() for e in events):
        lines.extend(["", "子目标的反例只排除依赖该前提的路线，不能据此判定原合约为假。"])

    partition_rows = list(_partitions(routes, labels, plan["goals"]))
    if partition_rows:
        lines.extend(["", "## 分区与覆盖", "", *partition_rows])
    lines.extend(["", "## 调度记录", ""])
    if "selection_s" in report:
        lines.extend(
            [f"调度决策共 {report['selections']} 次，累计 {1000 * report['selection_s']:.2f} 毫秒。", ""]
        )
    by_route = {e["route"]: e for e in events}
    for e in events:
        leader = by_route.get(e.get("backup_for"))
        if not leader:
            continue
        delay = leader.get("review_after_s")
        trigger = "使用空闲槽位" if delay is None else f"首选路线达到 {delay:.3f} 秒复查阈值"
        lines.extend(
            [
                f"- 第 {leader['order']} 次尝试尚在执行。{trigger}，"
                f"第 {e['order']} 次尝试以 {_code(e['tool'])} 竞争同一目标。",
                "",
            ]
        )
    if events:
        lines.extend(
            [
                "| 序号 | 目标 | 动作 | 证明器 / tactic | 估计（秒） | 耗时（秒） | 结果 | 最终采纳 |",
                "|---:|---|---|---|---:|---:|---|---|",
            ]
        )
    else:
        lines.append("没有执行尝试。")
    diagnostics = []
    for e in events:
        rid, target = e["route"], e["target"]
        route = routes[rid]
        if route["target"] != target:
            raise ValueError("schedule target differs from the plan")
        domain = route["arguments"].get("domain")
        if domain:
            strategy = f"{domain['name']} v{domain['version']}"
            tool = _code(f"{e['tool']} / {strategy}" if e["tool"] else strategy, 120)
        else:
            tool = _code(f"{e['tool']} / {e['tactic']}") if e["tool"] else "—"
        tool = tool.replace("|", r"\|")
        estimate = "—" if e.get("estimate_s") is None else f"{e['estimate_s']:.3f}"
        accepted = "未知" if selected is None else selected.get((target, rid))
        mark = _code(accepted) if accepted else "—"
        lines.append(
            f"| {e['order']} | {labels[target]} | {_code(route['action'])} | {tool} | "
            f"{estimate} | {e['wall_s']:.3f} | {_code(e['verdict'])} | {mark} |"
        )
        if e["verdict"] != "PROVED" and e.get("diagnostic"):
            diagnostics.append(f"- 第 {e['order']} 次 · {_code(e['diagnostic'], 110)}")
    if diagnostics:
        lines.extend(["", "## 诊断摘录", "", *diagnostics[:5]])
        if len(diagnostics) > 5:
            lines.append(f"- 另有 {len(diagnostics) - 5} 条，详见 `schedule.json`。")
    rejected = plan.get("rejected", [])
    if rejected:
        lines.extend(["", f"## 建图时跳过的候选（共 {len(rejected)} 条）", ""])
        for item in rejected[:3]:
            lines.append(
                f"- {labels[item['goal']]} {_code(item['candidate'])} · {_code(item['reason'])}"
            )
        if len(rejected) > 3:
            lines.append("- 其余记录见 `plan.json` 的 `rejected` 数组。")
    return "\n".join(lines)
