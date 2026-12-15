"""Explanation is a display of saved records and never launches a checker."""

import pytest

from veriplanner.cli import main
from veriplanner.engine.explain import explain
from veriplanner.ir.proof import read_json, write_json


@pytest.fixture
def record(tmp_path):
    def route(rid, target, action="verify", children=(), **args):
        return {
            "id": rid,
            "target": target,
            "action": action,
            "premises": children,
            "arguments": args,
        }

    routes = [
        route("join", "root", "seq", ("loop", "suffix"), split_index=1, R="x == 0"),
        route("wrong", "loop", "while", ("too_strong", "step", "end"), invariant="x > 0"),
        route("right", "loop", "while", ("init", "step", "end"), invariant="x >= 0"),
        route("failed", "too_strong"),
        route("entry", "init"),
        route("keep", "step"),
        route("stop", "end"),
        route("tail", "suffix"),
        route("unused", "suffix"),
    ]
    goals = {r["target"]: {"return_post": r"\result == 0"} for r in routes}
    write_json(tmp_path / "plan.json", {"routes": routes, "goals": goals, "roots": {"f": "root"}})
    events = []
    for i, r in enumerate(routes[::-1], 1):
        if r["id"] == "wrong":
            continue
        failed = r["id"] == "failed"
        events.append(
            {
                "order": len(events) + 1,
                "route": r["id"],
                "target": r["target"],
                "tool": "z3" if r["action"] == "verify" else "",
                "tactic": "default",
                "wall_s": i / 10,
                "verdict": "DISPROVED" if failed else "PROVED",
                "diagnostic": "x = 0\n" + "X" * 300 if failed else "",
            }
        )
    write_json(tmp_path / "schedule.json", events[::-1])
    write_json(
        tmp_path / "verification.json",
        {"verdict": "PROVED", "audit_ok": True, "scheduler": "adaptive", "wall_s": 1.234},
    )
    # No C source, proof tree or tool receipts are present.
    selected = [r for r in routes if r["id"] not in {"wrong", "unused", "failed"}]
    bindings = {r["target"]: {"route": r["id"], "node": i} for i, r in enumerate(selected)}
    write_json(
        tmp_path / "evidence.json",
        {"format": "veriplanner.evidence.v6.1", "proofs": {"f": {"bindings": bindings}}},
    )
    return tmp_path


def test_cli_orders_attempts_and_distinguishes_winning_route(record, capsys):
    def files():
        return {p.name: p.read_bytes() for p in record.iterdir()}

    before = files()
    assert main(["explain", "--run-dir", str(record)]) == 0
    text = capsys.readouterr().out
    assert files() == before
    assert "验证记录" in text and "1.234 秒" in text
    assert "初始化" in text and "DISPROVED" in text and "未执行组合" in text
    assert "已采纳）· 循环不变式 `x >= 0`" in text
    assert "第 1 条语句后的断言 `x == 0`" in text
    assert "x = 0" in text and "X" * 150 not in text
    rows = [s for s in text.splitlines() if s.startswith("| ") and s[2].isdigit()]
    assert [int(s.split("|")[1]) for s in rows] == list(range(1, 9))
    assert "PROVED" in rows[0] and rows[0].endswith("| — |")
    assert "z3 / default" in rows[1] and "f #5" in rows[1] and "0.200" in rows[1]
    assert "f #0" in rows[-1]


def test_old_format_does_not_guess_winners(record):
    write_json(record / "evidence.json", {"format": "veriplanner.evidence.v6", "proofs": {"f": {}}})
    text = explain(record)
    assert "旧版证据" in text and "无法判定" in text and "未知" in text
    assert "已采纳" not in text


def test_incomplete_run_requires_no_evidence_and_reports_rejections(record):
    report = read_json(record / "verification.json")
    write_json(record / "verification.json", report | {"verdict": "UNCLOSED", "audit_ok": False})
    write_json(record / "schedule.json", [])
    plan = read_json(record / "plan.json")
    plan["rejected"] = [{"goal": "root", "candidate": "seq", "reason": "invalid split"}]
    write_json(record / "plan.json", plan)
    (record / "evidence.json").unlink()
    text = explain(record)
    assert "没有形成通过重放的完整根证明" in text and "UNCLOSED" in text
    assert "没有执行尝试" in text and "invalid split" in text
    assert "已采纳" not in text


def test_domain_wrapped_sequence_still_shows_the_cut_and_children(record):
    plan = read_json(record / "plan.json")
    join = plan["routes"][0]
    join["arguments"] = {
        "domain": {"name": "angle.reduce", "version": "2.1"},
        "params": join["arguments"],
    }
    write_json(record / "plan.json", plan)
    text = explain(record)
    assert "领域策略 `angle.reduce`（版本 `2.1`）" in text
    assert "第 1 条语句后的断言 `x == 0`" in text
    assert "前缀 G2" in text and "后缀 G7" in text
    assert "`angle.reduce v2.1`" in text


@pytest.mark.parametrize(
    "action,params",
    [
        ("error_decomp", {"eps_rnd": "0x3p-10", "eps_approx": "0x9p-10"}),
        (
            "rel_error_decomp",
            {
                "eps_rnd_abs": "0x1p-50",
                "eps_rnd_rel": "0",
                "eps_approx_rel": "0x1p-10",
                "eps_red_rel": "0x1p-11",
                "ideal_red_expr": "1.0 + x / 2.0",
            },
        ),
    ],
)
def test_domain_allocations_and_shared_premises_use_only_saved_bindings(record, action, params):
    children = ["budget", "round", "approx"]
    if "eps_red_rel" in params:
        children.append("reduction")
    candidate = {
        "id": "winner",
        "action": action,
        "target": "root",
        "premises": children,
        "arguments": {"domain": {"name": "custom.bounds", "version": "3"}, "params": params},
    }
    other = candidate | {
        "id": "unused",
        "arguments": {"domain": {"name": "custom.other", "version": "1"}, "params": params},
    }
    leaves = [
        {"id": k, "target": k, "action": "verify", "arguments": {}, "premises": []}
        for k in children
    ]
    plan = {
        "goals": {k: {"return_post": "P"} for k in ["root", *children]},
        "roots": {"f": "root"},
        "routes": [candidate, other, *leaves],
    }
    events = [
        {
            "order": i,
            "target": route["target"],
            "route": route["id"],
            "tool": "coq-compose" if route is candidate else "z3",
            "tactic": "custom.bounds" if route is candidate else "default",
            "wall_s": 0.5,
            "verdict": "PROVED",
        }
        for i, route in enumerate([*leaves, candidate], 1)
    ]
    bindings = {r["target"]: {"node": i, "route": r["id"]} for i, r in enumerate([candidate, *leaves])}
    write_json(record / "plan.json", plan)
    write_json(record / "schedule.json", events)
    write_json(
        record / "evidence.json",
        {"format": "veriplanner.evidence.v6.1", "proofs": {"f": {"bindings": bindings}}},
    )
    text = explain(record)
    assert "已采纳）· 领域策略 `custom.bounds`（版本 `3`）" in text
    assert "未执行组合，未采纳）· 领域策略 `custom.other`" in text
    assert "coq-compose / custom.bounds v3" in text
    for key, value in params.items():
        assert f"`{key}={value}`" in text
    for i, role in enumerate(("预算", "舍入", "逼近"), 1):
        assert f"{role} G{i + 1}（#{i} PROVED，已采纳）" in text
    assert ("规约 G5" in text) == ("eps_red_rel" in params)

    write_json(record / "evidence.json", {"format": "veriplanner.evidence.v6", "proofs": {"f": {}}})
    old = explain(record)
    assert "采纳情况未知" in old and "已采纳" not in old and "未采纳" not in old
