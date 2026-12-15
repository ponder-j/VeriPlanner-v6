"""Pure lowering/audit checks and end-to-end tests using the offline image."""
import json
import os
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace

import pytest

from veriplanner.decomp import lean4_backend as backend
from veriplanner.decomp.coq_interval import CoqTask, lower_coq_interval
from veriplanner.decomp.dual_exit import (
    DualExitGoal,
    ProofTree,
    audit_proof_tree,
    lower_goal_to_task,
    tool_preconditions,
    verify_goal,
)
from veriplanner.decomp.lean4_worker import SCOPE, Lean4WorkerPool, command
from veriplanner.runtime.docker_runner import DockerRunner
from veriplanner.support._c_source import Unsupported
from veriplanner.support._predicate import parse
from veriplanner.tactics import (
    available_tactics,
    recorded_recipe,
    register_tactic,
    selected_tactic,
    use_tactic,
)
from veriplanner.translators import translate

docker = pytest.mark.skipif(os.environ.get("RUN_DOCKER_TACTICS") != "1", reason="set RUN_DOCKER_TACTICS=1")


def real(pre, post, params=(("x", "double"),)):
    return DualExitGoal("", pre, post, r"\false", params)


ATAN = real(r"\true", r"\forall real x; x >= 0x1p54 ==> \abs(\atan(x) - \pi/2) <= 0x1p-53", ())
TANH = real(r"\true", r"\forall real x; x >= 22 ==> \abs(\tanh(x) - 1) <= 0x1p-52", ())
SCALE = real(r"\true", r"\forall integer k; \forall real p,r; "
             r"\exp(k * \log(2) + p + r) == \pow(2,k) * \exp(p) * \exp(r)", ())
HIGH = DualExitGoal.from_source(r"""
#include <stdint.h>
/*@ ensures (\result == 1) <==> (\is_NaN(x) || \is_infinite(x)); */
int exceptional(double x) {
    union { double f; uint64_t i; } u = {x};
    uint32_t high = (uint32_t)(u.i >> 32);
    if ((high & 0x7ff00000U) == 0x7ff00000U) return 1;
    return 0;
}""")
# ceil(2^33 / 3) is the unsigned reciprocal for division by three.
MAGIC = DualExitGoal.from_source(r"""
#include <stdint.h>
/*@ ensures \result == n / 3; */
uint32_t magic(uint32_t n) { return ((uint64_t)n * 0xAAAAAAABULL) >> 33; }
""")
CASES = [(ATAN, "asymptotic"), (TANH, "asymptotic"), (SCALE, "scaling"), (HIGH, "bv"), (MAGIC, "bv")]
NEGATIVE = real(r"\true", r"\forall real x; x <= -22 ==> \abs(\tanh(x) + 1) <= 0x1p-52", ())
LOG_SCALE = real(r"\true", r"\forall integer k; \forall real m; m > 0 ==> "
                 r"\log(\pow(2,k)*m) == k*\log(2) + \log(m)", ())


@pytest.mark.parametrize("goal,mode", CASES)
def test_deterministic_lowering(goal, mode):
    tool = "lean4-" + mode
    assert tool_preconditions(goal, tool)
    task = lower_goal_to_task(goal, tool)
    assert task == lower_goal_to_task(goal, tool)
    assert task.source.startswith("import VeriPlannerPrelude\n\ntheorem certificate")
    assert ("bv_decide" in task.body) == (mode == "bv")
    if mode == "scaling":
        assert " : ℤ" in task.body and "^ q" in task.body
    assert DockerRunner().tools["lean4"]["trust_base"] == ["lean4-kernel"]


@pytest.mark.parametrize("word", ["sorry", "axiom", "opaque", "unsafe", "extern", "implemented_by", "admit"])
def test_forbidden_source(word):
    with pytest.raises(Unsupported):
        backend.LeanTask("real", backend.HEADER + "theorem certificate : True := by " + word)


@pytest.mark.parametrize("mode,goal", [("asymptotic", ATAN), ("scaling", SCALE), ("bv", HIGH)])
def test_audit_without_docker(tmp_path, monkeypatch, mode, goal):
    spec = DockerRunner().tools["lean4"]
    ident = "sha256:" + "a"*64
    lock = dict(toolchain="leanprover/lean4:v4.36.0", image_id=ident)
    monkeypatch.setattr(backend, "binding", lambda: (spec, lock))
    task = lower_goal_to_task(goal, "lean4-" + mode)
    source = tmp_path / "Goal.lean"
    source.write_bytes(task.source.encode())
    log = dict(image=ident, image_tag=spec["image"], mode=mode, axioms=["propext"], wall_ms=5,
               command=command("docker", "veriplanner-lean4-" + "0"*32, spec, ident),
               worker_version="VeriPlannerLeanWorker 4.36.0", verdict="PROVED", kernel_scope=SCOPE)
    def audit(**changes):
        execution = tmp_path / "execution.json"
        execution.write_text(json.dumps(log | changes), encoding="utf-8")
        backend.audit_lean4(goal, tmp_path, json.loads(execution.read_bytes()), "lean4-" + mode)
    audit()
    for ax in ("sorryAx", "invented", "Lean.ofReduceBool", "Lean.trustCompiler"):
        with pytest.raises(ValueError, match="axiom"):
            audit(axioms=[ax])
    for changes in (dict(image="sha256:"+"b"*64), dict(verdict="ERROR"), dict(mode="other"),
                    dict(image_tag="latest"), dict(command=["docker", ident])):
        with pytest.raises(ValueError):
            audit(**changes)
    for suffix in (b"-- changed", b"-- sorry", b"-- axiom"):
        source.write_bytes(task.source.encode() + suffix)
        with pytest.raises(ValueError, match="source goal"):
            audit()


@pytest.mark.parametrize("body", ["while (n) n--;", "return *(uint32_t*)n;",
                                   "double x = n; return x+1;", "uint32_t k; return k;"])
def test_reject_unsupported_c(body):
    with pytest.raises(Unsupported):
        lower_goal_to_task(replace(MAGIC, body=body), "lean4-bv")


def test_predicate_spellings_and_finiteness():
    for name in ("is_NaN", "is_infinite", "is_plus_infinity", "is_minus_infinity", "asin", "acos"):
        assert parse(f"\\{name}(x)").op == "\\" + name
    with pytest.raises(Unsupported, match="finiteness"):
        lower_goal_to_task(real(r"\true", "x == x"), "lean4")
    assert "Real.arctan" in lower_goal_to_task(
        real(r"\is_finite(x) && x >= 0x1p54", r"\abs(\atan(x) - \pi/2) <= 0x1p-53"), "lean4").body


@pytest.mark.parametrize("tool,fragment", [
    ("lean4-real", "v0 ≠ 0"),
    ("coq-interval", "v0 <> 0"),
])
def test_definedness_is_a_conclusion_and_strategies_cannot_erase_it(tool, fragment):
    goal = real(r"\is_finite(x)", "1.0/x == 1.0/x")
    statement = translate(goal, tool)
    assert fragment in statement.declaration
    assert "∧" in statement.declaration or "/\\" in statement.declaration
    assert "Proof." not in statement.declaration and ":= by" not in statement.declaration
    for tactic in available_tactics(tool, goal):
        with use_tactic(tool, tactic):
            task = lower_goal_to_task(goal, tool)
            assert statement.declaration in task.source
            assert (task.recipe is None) == (tactic == "default")


@pytest.mark.parametrize("post,domain", [
    (r"\sqrt(x) == \sqrt(x)", "(0 <= v0)"),
    (r"\log(x) == \log(x)", "(0 < v0)"),
    (r"\asin(x) == \asin(x)", "(-1 <= v0)"),
    (r"\tan(x) == \tan(x)", "(cos v0 <> 0)"),
    (r"x != 0 ==> 1.0/x == 1.0/x", "((v0 <> 0) -> (v0 <> 0))"),
])
def test_coq_domain_conditions(post, domain):
    goal = real(r"\is_finite(x)", post)
    assert domain in translate(goal, "coq-interval").domains


def test_support_is_checked_before_scheduling():
    assert available_tactics("coq-interval", ATAN) == ()
    assert available_tactics("lean4-real", MAGIC) == ()
    assert available_tactics("lean4-bv", MAGIC) == ("default", "bv_decide", "mul_shift_div")
    assert available_tactics("lean4-real", real(r"\true", "x == x")) == ()
    with pytest.raises(Unsupported):
        lower_coq_interval(real(r"\true", "n/2 == n/2", (("n", "int"),)))


def test_register_scoped_tactic_and_reconstruct_without_plugin(monkeypatch, tmp_path):
    from veriplanner import tactics

    # Keep this test local even when invoked twice in one Python process.
    monkeypatch.setattr(tactics, "_registry", dict(tactics._registry))
    goal = real(r"\is_finite(x)", "x + x == 2*x")
    recipe = register_tactic("lean4", "twice", ("ring",), version="2",
                             applicable=lambda g: len(g.parameters) == 1)
    assert "twice" in available_tactics("lean4", goal)
    assert "twice" not in available_tactics("lean4", ATAN)
    with pytest.raises(ValueError, match="duplicate"):
        register_tactic("lean4", "twice", ("linarith",))
    with use_tactic("lean4", "twice"):
        with pytest.raises(Unsupported):
            lower_goal_to_task(ATAN, "lean4-real")
        assert selected_tactic("lean4-real") == "twice"
        task = lower_goal_to_task(goal, "lean4")
    assert selected_tactic("lean4") == "default"
    assert task.recipe == recipe
    assert "linarith" not in task.source
    # Audit is independent of both the plugin and the currently selected strategy.
    del tactics._registry["lean4-real", "twice"]
    spec = DockerRunner().tools["lean4"]
    ident = "sha256:" + "a"*64
    lock = dict(toolchain="leanprover/lean4:v4.36.0", image_id=ident)
    monkeypatch.setattr(backend, "binding", lambda: (spec, lock))
    (tmp_path / "Goal.lean").write_bytes(task.source.encode())
    log = dict(image=ident, image_tag=spec["image"], mode="real", axioms=[], wall_ms=5,
               command=command("docker", "veriplanner-lean4-" + "0"*32, spec, ident),
               worker_version="VeriPlannerLeanWorker 4.36.0", verdict="PROVED", kernel_scope=SCOPE,
               tactic=recipe.manifest())
    with use_tactic("lean4", "algebra"):
        backend.audit_lean4(goal, tmp_path, log)
    with pytest.raises(ValueError, match="source goal"):
        backend.audit_lean4(goal, tmp_path, log | {"tactic": recipe.manifest() | {"version": "3"}})


def test_coq_explicit_recipe_skips_default_profiles():
    goal = real("1 <= x <= 2", r"\exp(x) <= 8")
    task = lower_coq_interval(goal, bisect_reduced=True)
    assert task.attempts
    statement = translate(goal, "coq-interval")
    assert all(statement.declaration in p.source for p in task.attempts)
    with use_tactic("coq-interval", "interval"):
        explicit = lower_coq_interval(goal, bisect_reduced=True)
    assert not explicit.attempts and explicit.recipe.name == "interval"
    assert statement.declaration in explicit.source


@pytest.mark.parametrize("raw", ["admit", "sorry", "apply h", "interval. Qed. Axiom fake", "rfl\nend"])
def test_registry_and_offline_audit_are_restricted(raw):
    with pytest.raises(ValueError):
        register_tactic("coq-interval", "untrusted", (raw,))
    with pytest.raises(ValueError):
        recorded_recipe("lean4-bv", {"tactic": {"name": "bv_decide", "version": "1", "steps": [raw]}})
    with pytest.raises(Unsupported):
        CoqTask("Axiom weak : False.")


def test_tactic_selection_is_scoped_to_worker():
    def render(choice):
        with use_tactic("lean4-bv", choice):
            task = lower_goal_to_task(MAGIC, "lean4-bv")
            return "u32_mul_shift_div" in task.source
    with ThreadPoolExecutor(2) as workers:
        assert list(workers.map(render, ["bv_decide", "default"] * 3)) == [False, True] * 3
    assert selected_tactic("lean4-bv") == "default"


def test_coq_selection_sees_original_goal_around_normalization(monkeypatch):
    from veriplanner import tactics

    monkeypatch.setattr(tactics, "_registry", dict(tactics._registry))
    goal = real("0 <= x <= 1", r"\tanh(x) <= 1")
    register_tactic("coq-interval", "tanh_only", ("interval",),
                    applicable=lambda g: r"\tanh" in g.normal_post)
    assert "tanh_only" in available_tactics("coq-interval", goal)
    with use_tactic("coq-interval", "tanh_only"):
        assert tool_preconditions(goal, "coq-interval")
        task = lower_goal_to_task(goal, "coq-interval")
    assert "exp " in task.source and "i_bisect" not in task.source
    assert "i_bisect v0, i_depth 8" in lower_goal_to_task(goal, "coq-interval").source


def test_shared_literal_parser_is_exact_and_rejects_undefined_arithmetic():
    from fractions import Fraction

    from veriplanner.decomp.exhaustive_oracle import _number as oracle_number
    from veriplanner.translators.literals import _number
    assert _number is oracle_number
    assert _number(parse("0x1p-12 + 1.0/3")) == Fraction(1, 4096) + Fraction(1, 3)
    for expr in ("1/2", "1.0/0", "1e10000"):
        with pytest.raises(Unsupported):
            _number(parse(expr))


@pytest.mark.docker
@docker
def test_lean_worker_divide_and_real_strategy(tmp_path):
    goal = real(r"\is_finite(x)", "x+x == 2*x")
    with Lean4WorkerPool() as pool:
        candidates = [(g, "lean4-" + mode, "default") for g, mode in
                      [*CASES, (LOG_SCALE, "scaling"), (NEGATIVE, "asymptotic")]]
        for target, tool, tactic in [*candidates, (goal, "lean4-real", "algebra")]:
            with use_tactic(tool, tactic):
                leaf = verify_goal(target, tool, runner=pool, log_dir=tmp_path, timeout_s=60)
            assert leaf.verdict == "PROVED", leaf.receipt.diagnostic
            assert audit_proof_tree(ProofTree(leaf).to_json(), expected_root=target)


@pytest.mark.docker
@docker
@pytest.mark.parametrize("pre,post,tactic,expected", [
    ("1 <= x <= 2", r"\exp(x) <= 8", "interval", "PROVED"),
    ("1 <= x <= 2", r"\sqrt(x) >= 1", "interval", "PROVED"),
    ("0 <= x <= 1", r"\tanh(x) <= 1", "default", "PROVED"),
    ("1 <= x <= 2", "1.0/x == 1.0/x", "default", "PROVED"),
    (r"\is_finite(x)", "1.0/x == 1.0/x", "arithmetic", "UNCLOSED"),
])
def test_coq_kernel_and_domain_checks(tmp_path, pre, post, tactic, expected):
    goal = real(pre, post)
    with use_tactic("coq-interval", tactic):
        leaf = verify_goal(goal, "coq-interval", log_dir=tmp_path, timeout_s=60)
    assert leaf.verdict == expected, leaf.receipt.diagnostic
    if expected == "PROVED":
        assert audit_proof_tree(ProofTree(leaf).to_json(), expected_root=goal)
