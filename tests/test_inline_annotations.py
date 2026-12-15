"""Source contracts remain binding. Only external hints propose structural routes."""

from copy import deepcopy
from pathlib import Path

import pytest

from veriplanner.engine import plan
from veriplanner.ir.proof import write_json
from veriplanner.kernel.goals import DualExitGoal, _loop_properties
from veriplanner.kernel.rules import tactic_while
from veriplanner.planner.build import restore
from veriplanner.support._c_source import Unsupported, parse_units
from veriplanner.translators.bmc import lower_bmc
from veriplanner.translators.oracle import lower_oracle
from veriplanner.translators.wp import lower_wp

CLEAN = r"""/*@ requires 0 <= n <= 1024; ensures \result == 0; */
int drain(int n) {
    while (n > 0) { --n; }
    return n;
}
"""
HEADER = """/*@ loop invariant low: 0 <= n;
        loop invariant high: n <= 1024;
        loop assigns n;
        loop variant n; */
    """
ANNOTATED = CLEAN.replace("while", HEADER + "while").replace(
    "return n;", "//@ assert n == 0;\n    return n;"
)
HINTS = {"cuts": [{"split_index": 1, "assertion": "n == 0", "invariants": ["0 <= n <= 1024"]}]}
TOOLS = ["z3", "esbmc-bitwuzla", "framac-wp"]


def make(folder: Path, source, hints=None, rules=("direct", "seq", "while")):
    path = folder / "input.c"
    path.write_bytes(source.encode())
    graph = plan(path, tools=TOOLS, rules=rules, hints=hints)
    assert path.read_bytes() == source.encode()
    return graph


def test_json_and_in_memory_hints_construct_identical_plans(tmp_path):
    path = tmp_path / "input.hints.json"
    write_json(path, HINTS)
    before = deepcopy(HINTS)
    g = make(tmp_path, CLEAN, path, rules=("seq", "while"))
    assert g.to_dict() == make(tmp_path, CLEAN, HINTS, rules=("seq", "while")).to_dict()
    assert restore(g.to_dict()).fingerprint() == g.fingerprint()
    assert g.problem.hints == HINTS == before
    (loop,) = [r for r in g.routes if r.action == "while"]
    assert len(loop.premises) == 3
    assert loop.arguments["invariant"] == "0 <= n <= 1024"
    assert g.goals[g.roots["drain"]].body.strip() == CLEAN.split("{", 1)[1].rsplit("}", 1)[0].strip()
    assert all("/*@" not in x.body for x in g.goals.values())
    assert not {"annotations", "source_routes"}.intersection(g.to_dict())


def test_inline_clauses_do_not_add_hints_or_cuts(tmp_path):
    g = make(tmp_path, ANNOTATED)
    assert g.problem.hints == {}
    assert len(g.goals) == 1
    root = g.goals[g.roots["drain"]]
    assert root.pre != r"\true" and root.return_post != r"\true"
    assert [(r.action, r.tool) for r in g.routes] == [("verify", "framac-wp")]
    assert not {"annotations", "source_routes"}.intersection(g.to_dict())
    assert restore(g.to_dict()).to_dict() == g.to_dict()
    assert not make(tmp_path, ANNOTATED, rules=("seq", "while")).routes


def test_manual_hint_cannot_discard_an_existing_loop_header(tmp_path):
    g = make(tmp_path, ANNOTATED, HINTS)
    (seq,) = [r for r in g.routes if r.action == "seq"]
    head, tail = [g.goals[k] for k in seq.premises]
    assert "loop assigns n;" in head.body and "assert n == 0;" in tail.body
    assert not any(r.action == "while" for r in g.routes)
    with pytest.raises(Unsupported, match="annotated control header"):
        tactic_while(head, "n >= 0")


def test_direct_checks_do_not_erase_loop_clauses():
    goal = DualExitGoal.from_source(ANNOTATED.replace("\n", "\r\n"))
    code = lower_wp(goal).code
    assert "\r" not in code
    (unit,) = parse_units(code)
    start = code[: code.index("loop invariant")].count("\n") + 1
    assert list(_loop_properties(unit)) == [
        (start, "invariant"),
        (start + 1, "invariant"),
        (start + 2, "assigns"),
        (start + 3, "variant"),
    ]
    with pytest.raises(Unsupported, match="annotation"):
        lower_bmc(goal, "esbmc-bitwuzla")


def test_body_assertions_remain_obligations_for_direct_tools(tmp_path):
    code = r"""/*@ requires 0 <= n <= 5; ensures \result == n; */
    int identity(int n) {
       int t=n;
       /*@ assert keep: t == n; */
       return t;
    }"""
    g = make(tmp_path, code)
    assert all(r.action == "verify" for r in g.routes)
    goal = g.goals[g.roots["identity"]]
    assert "assert keep: t == n;" in lower_wp(goal).code
    harness = lower_bmc(goal, "esbmc-bitwuzla")[1]
    assert '"keep"' in harness and harness.count("__ESBMC_assert(") == 2
    with pytest.raises(Unsupported, match="annotations"):
        lower_oracle(goal)
