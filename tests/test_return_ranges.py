"""Return hints bind the actual return value and regenerate ordinary checked routes."""

import json
import os
from collections import Counter
from copy import deepcopy

import pytest

from veriplanner.engine import plan, verify
from veriplanner.extensions import default_catalog
from veriplanner.planner.build import restore
from veriplanner.rules.structural import validate_hints
from veriplanner.tactics import Application
from veriplanner.tactics.return_ranges import count_return_clauses

ONE = r"/*@ requires 0 <= y <= 3; ensures \result > 0; */ int next(int y){return y+1;}"
MANY = ONE.replace(r"\result > 0;", r"\result > 0 && \result < 8; ensures \result <= 6;")
TOOLS = ["z3", "esbmc-bitwuzla"]


def build(tmp_path, ranges, source=ONE, *, rules=("domain",), **opts):
    path = tmp_path / "custom.c"
    path.write_text(source, encoding="utf-8")
    hints = path.with_suffix(".hints.json")
    hints.write_text(json.dumps({"return_ranges": ranges}), encoding="utf-8")
    return plan(path, tools=TOOLS, hints=hints, rules=rules, **opts)


def frames(graph):
    return [r for r in graph.routes if r.action == "frame_return"]


def test_return_value_is_not_a_free_y_and_restore_rechecks_the_plan(tmp_path):
    p = build(tmp_path, [{"lower": "1.00", "upper": "4.00"}])
    (frame,) = frames(p)
    assert frame.target == p.roots["next"] and frame.tactic == "hints.return_ranges"
    assert frame.arguments["params"]["return_post"] == r"1.00 <= \result <= 4.00"
    entry, implication, actual = [p.goals[k] for k in frame.premises]
    assert entry.body == implication.body == ""
    assert "vp_pre_y" in implication.pre and "vp_value" in implication.pre
    assert implication.normal_post == "(vp_value > 0)"
    assert actual.body == "return y+1;" and r"\result" in actual.return_post
    assert restore(p.to_dict()).fingerprint() == p.fingerprint()
    altered = deepcopy(p.to_dict())
    altered["problem"]["hints"]["return_ranges"][0]["lower"] = "0"
    with pytest.raises(ValueError, match="differs"):
        restore(altered)

    # A range does not introduce a program variable at a sequence cut.
    src = tmp_path / "without_y.c"
    src.write_text(r"/*@ ensures \result > 0; */ int f(int x){++x; return x;}", encoding="utf-8")
    hints = {"cuts": [{"split_index": 1, "assertion": "y > 0"}], **p.problem.hints}
    graph = plan(src, rules=["seq", "domain"], hints=hints, tools=TOOLS)
    assert frames(graph) and not any(r.action == "seq" for r in graph.routes)
    assert any("out-of-scope identifier y" in d["reason"] for d in graph.rejected)


def test_uneven_ranges_share_goals_and_do_not_skip_uncovered_clauses(tmp_path):
    p = build(
        tmp_path,
        [
            {"lower": "1", "upper": "4", "clauses": [1, 2]},
            {"lower": "0", "upper": "5", "clauses": [2]},
        ],
        MANY,
    )
    assert count_return_clauses(p.goals[p.roots["next"]].return_post) == 3
    assert Counter(p.goals[r.target].return_post for r in frames(p)) == {
        r"(\result > 0)": 1,
        r"(\result < 8)": 2,
    }
    # The first two clauses use the same checked code leaf for [1, 4].
    assert len({r.premises[2] for r in frames(p)}) == 2
    assert len({r.premises[0] for r in frames(p)}) == 1
    (root,) = p.route_index()[p.roots["next"]]
    last = root[1].premises[1]
    assert p.goals[last].return_post == r"(\result <= 6)"
    assert [r.action for _, r in p.route_index()[last]] == ["verify"]


def test_all_clauses_avoid_cartesian_product_and_explicit_tactics_still_run(tmp_path):
    calls = []

    def extra(goal):
        calls.append(goal)
        return Application("split_post", {"exit_kind": "return"})

    cat = default_catalog().with_strategy("test.other", extra, enabled_by_default=True)
    many = [{"lower": "0", "upper": str(i)} for i in range(1, 17)]
    with cat.activate():
        p = build(tmp_path, many, MANY)
        assert not calls and len(frames(p)) == 16 * 3
        assert sum(r.action == "split_post" for r in p.routes) == 2
        p = build(tmp_path, many[:1], MANY, tactics={"domain": ["test.other"]})
        assert len(calls) == 1 and any(r.tactic == "test.other" for r in p.routes)
        assert len(frames(p)) == 3
        assert not frames(build(tmp_path, many[:1], rules=("direct",)))


def test_memory_preconditions_are_not_carried_across_a_return_as_scalar_facts(tmp_path):
    src = r"/*@ requires \valid_read(s); ensures \result >= 0; */ int low(const char *s){return *s & 1;}"
    p = build(tmp_path, [{"lower": "0", "upper": "1"}], src)
    (frame,) = frames(p)
    assert frame.arguments["params"]["facts"] == r"\true"
    assert p.goals[frame.premises[2]].pre == r"\valid_read(s)"


@pytest.mark.parametrize(
    "ranges",
    [
        None,
        {},
        [None],
        [{}],
        [{"lower": "0"}],
        [{"lower": "1", "upper": "0"}],
        [{"lower": "-0", "upper": "2.0"}, {"lower": "0.00", "upper": "2"}],
        [{"lower": "-0.10000000000000000000001", "upper": "-0.10000000000000000000002"}],
        [{"lower": "0", "upper": "1", "other": True}],
        [{"lower": "0", "upper": str(i)} for i in range(17)],
        *[
            [{"lower": "0", "upper": bad}]
            for bad in (1, True, "1e2", "010", "y", r"\result", "NaN", "1" * 65, "2 || 1")
        ],
        *[
            [{"lower": "0", "upper": "1", "clauses": bad}]
            for bad in (None, 1, [], [1, 1], [0], [33], [True], ["1"])
        ],
    ],
)
def test_reject_invalid_range_data(ranges):
    with pytest.raises(ValueError):
        validate_hints({"return_ranges": ranges})


def test_reject_invalid_return_targets(tmp_path):
    bounds = {"lower": "0", "upper": "1"}
    with pytest.raises(ValueError, match="return clause"):
        build(tmp_path, [bounds | {"clauses": [2]}])
    with pytest.raises(ValueError, match="value-returning"):
        build(tmp_path, [bounds], r"/*@ ensures \true; */ void nothing(void) {return;}")
    with pytest.raises(ValueError, match="32"):
        build(tmp_path, [bounds], ONE.replace(r"\result > 0", " && ".join([r"\result > 0"] * 33)))


@pytest.mark.docker
@pytest.mark.skipif(os.getenv("RUN_DOCKER_ENGINE") != "1", reason="requires local ESBMC")
def test_range_is_proved_not_assumed(tmp_path):
    src = tmp_path / "increment.c"
    src.write_text(ONE, encoding="utf-8")
    for lower, accepted in [("1", True), ("2", False)]:
        result = verify(
            src,
            out=tmp_path / lower,
            tools=TOOLS,
            rules=["domain"],
            hints={"return_ranges": [{"lower": lower, "upper": "4"}]},
            budget_s=20,
        )
        assert result["audit_ok"] is accepted
        if accepted:
            assert result["roots"] == {"next": "frame_return"}
        else:
            assert result["verdict"] != "PROVED"
