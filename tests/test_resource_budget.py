"""Request scheduling and evidence reuse, without external solver containers."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from threading import Barrier, Event, Lock
from time import monotonic
from types import SimpleNamespace

import pytest

from veriplanner.backends import dispatch, smt
from veriplanner.decomp import coq_error_compose, dual_exit
from veriplanner.decomp.coq_interval import CoqTask, execute_coq_interval
from veriplanner.decomp.domain_partition import verify_full_domain_partition
from veriplanner.decomp.dual_exit import DualExitGoal, ProofTree, audit_proof_tree, verify_goal
from veriplanner.runtime.budget import ResourceBudget, ResourcePool


def test_tool_configuration_cache_isolated_and_follows_disk_and_environment(tmp_path, monkeypatch):
    from veriplanner.runtime.docker_runner import load_tools_config
    path = tmp_path / "tools.yaml"
    path.write_text('tools: {x: {image: "${VP_TEST_IMAGE}", default_args: ["a"]}}')
    monkeypatch.setenv("VP_TEST_IMAGE", "one")
    first = load_tools_config(path)
    assert first["tools"]["x"]["image"] == "one"
    first["tools"]["x"]["default_args"].append("edited")
    monkeypatch.setenv("VP_TEST_IMAGE", "two")
    assert load_tools_config(path)["tools"]["x"] == dict(image="two", default_args=["a"])
    path.write_text("tools: {}")
    assert load_tools_config(path)["tools"] == {}


def test_shared_admission_applies_both_limits_and_releases_after_timeout():
    pool = ResourcePool(3, 1024)
    first = ResourceBudget(1, 8192, pool=pool)
    second = ResourceBudget(8, 8192, pool=pool)
    assert (first.max_mem_mb, second.max_slots) == (1024, 3)
    with first.admit("build", 1, 800, 2):
        with pytest.raises(TimeoutError), second.admit("check", 1, 512, .02):
            pass
        with second.admit("z3", 1, 0, 1):
            assert pool.snapshot()["activeSlots"] == 2
    assert pool.snapshot()["queued"] == pool.snapshot()["activeMemMb"] == 0
    with pytest.raises(RuntimeError), second.admit("check", 2, 1024, 1):
        raise RuntimeError("backend failed")
    stats = second.snapshot()
    assert stats["calls"] == {"check": 1, "z3": 1}
    assert stats["expiredBeforeStart"] == {"check": 1}
    assert stats["toolQueueWaitS"]["check"] > .01
    assert "build" not in stats["toolWallS"]
    assert pool.snapshot()["activeSlots"] == pool.snapshot()["activeMemMb"] == 0
    for row in stats["timeline"]:
        assert 0 <= row["queuedS"] <= row["startS"] <= row["endS"]
        assert stats["toolMaxWallS"][row["tool"]] == stats["toolWallS"][row["tool"]]


def test_local_queue_does_not_block_another_request():
    pool = ResourcePool(2, 2048)
    first = ResourceBudget(1, 1024, pool=pool)
    second = ResourceBudget(1, 1024, pool=pool)
    def waiting():
        with first.admit("next", 1, 1024, 3):
            return 42
    with ThreadPoolExecutor(1) as threads:
        with first.admit("compile", 1, 1024, 3):
            future = threads.submit(waiting)
            deadline = monotonic() + 1
            while not pool.snapshot()["queued"] and monotonic() < deadline:
                Event().wait(.005)
            assert pool.snapshot()["queued"] == 1
            with second.admit("other", 1, 1024, .5):
                assert pool.snapshot()["activeMemMb"] == 2048 and not future.done()
        assert future.result() == 42
    assert pool.snapshot()["activeSlots"] == 0


def test_internal_replay_rechecks_receipts_and_does_not_cache_final_replay(tmp_path, monkeypatch):
    goal = DualExitGoal("", r"\true", r"\true", r"\true", {"x": "double"})
    tree = ProofTree(verify_goal(goal, "z3", log_dir=tmp_path))
    solve = smt._solve
    calls = []
    def count(task, seconds):
        calls.append(task)
        return solve(task, seconds)
    monkeypatch.setattr(smt, "_solve", count)
    with dual_exit.internal_replay_scope():
        assert audit_proof_tree(tree) and audit_proof_tree(tree.to_json())
        assert len(calls) == 1
        file = Path(tree.root.receipt.directory) / "input.smt2"
        raw = file.read_bytes()
        file.write_bytes(b"changed")
        with pytest.raises(ValueError, match="SHA256"):
            audit_proof_tree(tree)
        file.write_bytes(raw)
    assert audit_proof_tree(tree, expected_root=goal)
    assert len(calls) == 2


def test_historical_coq_script_only_changes_trial_order(tmp_path):
    import json

    from veriplanner.ir import sha256_bytes
    target = sha256_bytes(b"second")
    hints = {target}
    output = tmp_path / "trial"
    calls = []
    class Runner:
        budget = ResourceBudget(1, 4096, preferred_coq=hints)
        def run(self, name, args, **kwargs):
            calls.append((output / "IntervalGoal.v").read_text())
            return SimpleNamespace(command=(), stdout="", stderr="", returncode=1,
                                   timed_out=False, cancelled=False, termination_confirmed=True)
    task = CoqTask("fallback", (CoqTask("first"), CoqTask("second")))
    verdict, _ = execute_coq_interval(task, output, Runner(), 20)
    assert verdict == "UNCLOSED" and calls == ["second", "first", "fallback"]
    assert json.loads((output / "execution.json").read_bytes())["history_first"]


def test_global_admission_timeout_and_exception():
    budget = ResourceBudget(3, 2048)
    with pytest.raises(ValueError), budget.admit("large", 4, 512, 1):
        pass
    with pytest.raises(RuntimeError), budget.admit("compile", 2, 2048, 5):
        with pytest.raises(TimeoutError), budget.admit("extra", 1, 512, .01):
            pass
        with budget.admit("z3", 1, 0, .3):
            assert budget.snapshot()["activeSlots"] == 3
        raise RuntimeError("failed solver")
    state = budget.snapshot()
    assert state["activeSlots"] == state["activeMemMb"] == 0
    assert state["peakSlots"] == 3 and state["peakMemMb"] == 2048
    cancel = Event()
    cancel.set()
    with pytest.raises(TimeoutError), budget.admit("stopped", 1, 0, 1, cancel):
        pass
    expired = ResourceBudget(1, 512, deadline=monotonic() - 1)
    with pytest.raises(TimeoutError), expired.admit("stopped", 1, 0, 1):
        pass


def test_budget_deduplicates_workers_and_retries_failure():
    budget = ResourceBudget(4, 8192)
    barrier = Barrier(6)
    builds = []

    def one(_):
        barrier.wait(3)
        def build(seconds):
            builds.append(seconds)
            return "receipt"
        return budget.shared("test", b"key", 3, build, bool)

    with ThreadPoolExecutor(6) as pool:
        assert list(pool.map(one, range(6))) == ["receipt"] * 6
    assert len(builds) == 1 and budget.snapshot()["cacheHits"]["test"] == 5
    assert budget.shared("test", b"retry", 1, lambda _: False, bool) is False
    assert budget.shared("test", b"retry", 1, lambda _: True, bool)
    with pytest.raises(ZeroDivisionError):
        budget.shared("test", b"exception", 1, lambda _: 1/0, bool)
    assert budget.shared("test", b"exception", 1, lambda _: True, bool)


def test_unsat_reuse_does_not_skip_receipt_replay(tmp_path):
    runner = SimpleNamespace(budget=ResourceBudget(2, 128))
    goal = DualExitGoal("", "x > 2", "x >= 1", r"\true", {"x": "int"})
    first, second = [verify_goal(goal, "z3", runner=runner, log_dir=tmp_path) for _ in range(2)]
    assert first.receipt.directory != second.receipt.directory
    assert runner.budget.snapshot()["calls"]["z3"] == 1
    assert runner.budget.snapshot()["cacheHits"] == {"z3": 1}
    assert audit_proof_tree(ProofTree(first), expected_root=goal)
    log = Path(second.receipt.directory) / "execution.json"
    log.write_text("{}")
    with pytest.raises(ValueError, match="SHA256"):
        audit_proof_tree(ProofTree(second), expected_root=goal)


def test_parallel_error_premises_start_after_budget_and_keep_order(monkeypatch, tmp_path):
    gate = Barrier(3)
    budget = ResourceBudget(4, 8192)
    active = SimpleNamespace(budget=budget)
    calls = []
    lock = Lock()
    def prove(goal, tool, **kwargs):
        with lock:
            calls.append(tool)
        if goal != 0:
            gate.wait(2)
        return SimpleNamespace(verdict="PROVED", index=goal)
    monkeypatch.setattr(dispatch, "verify_goal", prove)
    nodes, result = coq_error_compose._prove_premises([0, 1, 2, 3], active, tmp_path, monotonic()+4)
    assert result == "PROVED" and calls[0] == "z3"
    assert [n.index for n in nodes] == [0, 1, 2, 3]


def test_lpt_only_changes_launch_order(tmp_path):
    goal = DualExitGoal("", r"\true", r"\true", r"\true", {"x": "double"})
    calls = []
    def prove(case):
        calls.append(case.pre)
        return verify_goal(case, "z3", log_dir=tmp_path)
    result = verify_full_domain_partition(goal, "x", prove, log_dir=tmp_path, max_workers=1,
                                          costs={r"\is_finite(x)": 99})
    assert calls[0] == r"\is_finite(x)"
    assert result["subdomains"][-1] == calls[0]
    assert audit_proof_tree(result["proof_tree"], expected_root=goal)
    with pytest.raises(ValueError):
        verify_full_domain_partition(goal, "x", prove, log_dir=tmp_path, costs={"x": float("nan")})


def test_light_taylor_and_preserved_legacy_replay():
    goal = DualExitGoal("", "4 <= x <= 8", r"\abs(1 - \tanh(x)) <= 1", r"\true", {"x": "double"})
    from veriplanner.decomp.coq_interval import lower_coq_interval
    task = lower_coq_interval(goal, bisect_reduced=True)
    assert [t.profile for t in task.attempts] == ["light", "fast", "taylor", "bisect", "deep"]
    assert "i_degree 8, i_prec 96" in task.attempts[0].source
    assert "i_degree 32, i_prec 192" in task.attempts[3].source
    assert all(t.source.split("Proof.")[0] == task.source.split("Proof.")[0] for t in task.attempts)


def test_retry_count_is_not_hard_coded(tmp_path):
    import json
    calls = []
    class Runner:
        def run(self, name, args, **kwargs):
            calls.append(name)
            return SimpleNamespace(command=(), stdout="", stderr="", returncode=1,
                                   timed_out=False, cancelled=False, termination_confirmed=True)
    task = CoqTask("final", tuple(CoqTask(str(i)) for i in range(7)))
    verdict, _ = execute_coq_interval(task, tmp_path / "run", Runner(), 30)
    assert verdict == "UNCLOSED" and len(calls) == 8
    log = json.loads((tmp_path / "run" / "execution.json").read_bytes())
    assert len(log["attempts"]) == 7
    assert all(r["wall_s"] >= 0 for r in log["runs"] + log["attempts"])
