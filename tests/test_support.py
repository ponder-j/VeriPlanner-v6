"""Offline regressions for the shared frontend and native task builders."""
from __future__ import annotations

import json
from pathlib import Path
from types import SimpleNamespace

import pytest

from veriplanner.decomp._cfg import CFG
from veriplanner.decomp.dual_exit import DualExitGoal, lower_goal_to_task, tactic_seq
from veriplanner.support import _c_source
from veriplanner.support._c_source import Unsupported, parse_units, readonly_formals_before
from veriplanner.support._native import bmc_verdict, gappa_script, wp_verdict
from veriplanner.support._obligations import bmc_harness
from veriplanner.support._predicate import check_scope, parse, pre_expr, rename_free
from veriplanner.support.cut_point_extractor import _local_decls, live_variables

BUMP = r"""/*@ requires -100 <= x <= 100; ensures \result == \old(x) + 1; */
int bump(int x) {
    ++x;
    return x;
}
"""


def test_unset_asset_does_not_turn_working_directory_read_only(monkeypatch):
    assets = {"absent": {"read_only": True, "path": ""},
              "protected": {"read_only": True, "path": "readonly"}}
    monkeypatch.setattr(_c_source, "tools_config", lambda: {"assets": assets})
    assert _c_source.output_path("run") == Path.cwd() / "run"
    with pytest.raises(ValueError, match="read-only asset"):
        _c_source.output_path("readonly/run")


def test_scope_and_capture_avoiding_rename():
    predicate = parse(r"\forall integer i; i < x")
    renamed = rename_free(predicate, {"x": "i"})
    assert renamed == parse(r"\forall integer i_acsl; i_acsl < i")
    check_scope(renamed, {"i"}, set())
    with pytest.raises(ValueError, match="out-of-scope"):
        check_scope(renamed, set(), set())
    with pytest.raises(Unsupported):
        pre_expr(parse(r"\at(x, Here)"), {"x": "vp_pre_x"})
    with pytest.raises(ValueError):
        parse(r"\forall integer vp_pre_x; vp_pre_x > 0")


def test_loop_liveness_and_local_bindings():
    unit, = parse_units("""int count(int n, int ignored) {
        int i = 0;
        while (i < n) { ++i; }
        return i;
    }""")
    cfg = CFG(unit.function)
    incoming, _ = live_variables(cfg)
    assert incoming[cfg.entry] == {"n"}
    assert [decl.name for decl in _local_decls(unit.function.ast.body)] == ["i"]


def test_cut_preserves_pre_state_and_assertion_labels():
    unit, = parse_units(BUMP)
    assert readonly_formals_before(unit, unit.statements[0][0]) == {"x"}
    assert not readonly_formals_before(unit, unit.statements[1][0])
    goal = DualExitGoal.from_source(BUMP)
    left, right = tactic_seq(goal, 1, "x == vp_pre_x + 1")
    wp_left = lower_goal_to_task(left, "framac-wp")
    assert "const int vp_pre_x = x;" in wp_left.code
    assert "assert vp_normal_goal:" in wp_left.code
    wp_right = lower_goal_to_task(right, "framac-wp")
    assert "int vp_block(int x, const int vp_pre_x)" in wp_right.code
    assert "vp_pre_x = x;" not in wp_right.code
    bmc = lower_goal_to_task(goal, "esbmc-bitwuzla")
    harness = bmc_harness(bmc, "esbmc-bitwuzla", exact_logic=True)
    assert harness.index("int vp_entry_x = x;") < harness.index("++x;")
    assert '"vp_return_goal"' in harness
    assert "vp_entry_x" in harness.split("__ESBMC_assert", 1)[1]


def test_wp_must_report_generated_exit_assertion(tmp_path):
    left, _ = tactic_seq(DualExitGoal.from_source(BUMP), 1, "x == vp_pre_x + 1")
    task = lower_goal_to_task(left, "framac-wp")
    line = task.code[:task.code.index("/*@ assert vp_normal_goal:")].count("\n") + 1
    run = SimpleNamespace(returncode=0, stdout="[wp] Proved goals: 1 / 1\n", stderr="")
    prop = "vp_block_assert_vp_normal_goal"
    for location, expected in ((line, "PROVED"), (line + 1, "ERROR")):
        goal = dict(function=task.name, property=prop, file="/work/input.c", line=location,
                    passed=True, verdict="valid", smoke=False)
        (tmp_path / "goals.json").write_text(json.dumps([goal]), encoding="utf-8")
        (tmp_path / "properties.tsv").write_text(
            "file\tline\tfunction\tproperty kind\tproperty\tstatus\n"
            f"input.c\t{location}\t{task.name}\tuser assertion\t{prop}\tValid\n", encoding="utf-8")
        assert wp_verdict(run, task, tmp_path) == expected


def test_bmc_warning_cannot_be_accepted_as_proof():
    run = SimpleNamespace(returncode=0, stdout="VERIFICATION SUCCESSFUL\n",
                          stderr="WARNING: unsupported operation")
    assert bmc_verdict(run) == "UNSUPPORTED"


def test_gappa_keeps_rounding_and_postcondition():
    goal = DualExitGoal.from_source(r"""/*@ requires -1 <= x <= 1; ensures \abs(\result) <= 2; */
    double twice(double x) { return x * 2.; }""")
    script = gappa_script(lower_goal_to_task(goal, "gappa"))
    assert "@rnd = float<ieee_64, ne>;" in script
    assert "rt1 = rnd(t1);" in script and "|rt1| <= 2" in script
