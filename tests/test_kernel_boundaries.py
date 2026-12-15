"""Adversarial inputs at the C, solver and evidence boundaries. No Docker required."""
import subprocess
from copy import copy
from dataclasses import replace
from types import SimpleNamespace

import pytest
from receipt_fixtures import docker_argv

from veriplanner.decomp.coq_interval import CoqTask
from veriplanner.decomp.dual_exit import tool_preconditions, verify_goal
from veriplanner.kernel.coq import dependencies, monitored
from veriplanner.kernel.docker import check_invocation, pinned_image
from veriplanner.kernel.goals import DualExitGoal
from veriplanner.kernel.rules import tactic_conditional, tactic_seq
from veriplanner.runtime import docker_runner as runtime
from veriplanner.support._c_source import Unsupported


def program(body, params="int n"):
    return DualExitGoal.from_source(r"/*@ ensures \true; */ int f(" + params + ") {" + body + "}")


@pytest.mark.parametrize("prefix, index", [
    ("int x;",1), ("int x; if (n) x=1;",2), ("int x; x=x;",2),
    ("int x; while (n) { x=1; n--; }",2),
    ("int x; { int x; x=1; }",2), ("int x=x;",1),
    ("if (n) goto end; int x=1; end: ;",3),
])
def test_cannot_invent_initialization_at_an_ordinary_cut(prefix,index):
    with pytest.raises(Unsupported,match="initialization|shadowed"):
        tactic_seq(program(prefix+"return x;"),index,r"\true")


@pytest.mark.parametrize("body, index", [
    ("int x; if(n){x=1;} else {x=2;} return x;",2),
    ("int x; x=0; return x;",1),
    ("int x; if(n)return 0; x=1; return x;",3),
    ("int x; {union {int x; int y;} u={1}; x=u.x;} return x;",2),
])
def test_initialized_or_overwritten_inputs_are_still_accepted(body,index):
    tactic_seq(program(body), index,r"\true")


def test_cut_predicate_cannot_observe_an_indeterminate_value():
    with pytest.raises(Unsupported,match="initialization"):
        tactic_seq(program("int x; x=7; return x;"),1,"x==0")


@pytest.mark.parametrize("expr,expected",[("x!=x",True),("x==x",False),("x<1.0",False),("x",True)])
def test_handlers_agree_on_nan_arms(expr,expected,tmp_path):
    src=program(f"if({expr}) return 1; else return 0;", "double x")
    yes,no=tactic_conditional(src)
    for goal,active in [(yes,expected),(no,not expected)]:
        assert r"\is_NaN(x)" in goal.pre
        with pytest.raises(Unsupported,match="finite"):
            tool_preconditions(goal,"framac-wp")
        implication=replace(goal,pre=rf"\is_NaN(x) && ({goal.pre})",body="",normal_post=r"\false")
        got=verify_goal(implication,"z3",log_dir=tmp_path)
        assert got.verdict == ("DISPROVED" if active else "PROVED")


def test_ieee_solver_and_real_wp_share_only_the_finite_fragment():
    g=DualExitGoal("",r"\true","x == x",r"\true",{"x":"double"})
    with pytest.raises(Unsupported,match="finite"):
        tool_preconditions(g,"framac-wp")
    for tool in ("z3","framac-wp"):
        assert tool_preconditions(replace(g,pre=r"\is_finite(x)"),tool)


@pytest.mark.parametrize("extra", [["--network","host"],["--mount","type=bind,source=/tmp,target=/other"],
                                      ["--entrypoint","other"],["--privileged"],["--cpus","4"]])
def test_reject_extra_docker_options_even_with_the_right_tail(tmp_path,extra):
    argv=docker_argv("esbmc-bitwuzla",["/work/in.c"],tmp_path)
    def check(cmd):
        check_invocation(cmd,tmp_path,tool="esbmc-bitwuzla",args=["/work/in.c"])
    check(argv)
    for other in [argv[:11]+extra+argv[11:],argv[11:],["esbmc-bitwuzla","/work/in.c"],
                  argv[:15]+["sha256:"+"1"*64]+argv[16:]]:
        with pytest.raises(ValueError):
            check(other)


def test_coq_assumptions_checked_against_the_target_and_qualified_names():
    with pytest.raises(Unsupported):
        CoqTask("Variable leak : False. Theorem certificate : False. exact leak. Qed.")
    assert monitored("Theorem t : True. Proof. exact I. Qed.").endswith("Print Assumptions t.\n")
    assert dependencies("Closed under the global context\n")==[]
    assert dependencies("Axioms:\nClassical_Prop.classic : forall P : Prop, P \\/ ~P")==["Classical_Prop.classic"]
    for bad in ("","Axioms:","Axioms:\nleak : False","Axioms:\nPrimInt63.not_a_primitive : True"):
        with pytest.raises(ValueError):
            dependencies(bad)
    with pytest.raises(ValueError):
        pinned_image("invented:latest")


def test_reap_gives_up_if_the_daemon_is_unresponsive(monkeypatch):
    state={"killed":False,"calls":0}
    runner=runtime.DockerRunner()
    clone=copy(runner)
    def hang(*a,**kw):
        state["calls"]+=1
        raise subprocess.TimeoutExpired("docker",1)
    proc=SimpleNamespace(kill=lambda:state.update(killed=True),communicate=hang)
    monkeypatch.setattr(runtime.subprocess,"run",hang)
    monkeypatch.setattr(runtime.time,"sleep",lambda _:None)
    with pytest.raises(RuntimeError,match="termination"):
        runner._remove_and_reap("vp", proc)
    assert state["killed"] and state["calls"]<=5
    with pytest.raises(RuntimeError,match="disabled"):
        clone.run("gappa")
