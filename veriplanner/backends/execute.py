"""One dispatched proof action. Low-level resource admission lives in ResourceBudget."""

import subprocess
from copy import copy
from dataclasses import dataclass
from threading import Event
from time import perf_counter

from veriplanner.kernel.proof import ProofNode
from veriplanner.rules.assembly import assemble
from veriplanner.runtime.docker_runner import NativeDockerRunner
from veriplanner.support._c_source import Unsupported
from veriplanner.tactics import use_tactic

from .dispatch import verify_goal


@dataclass
class Outcome:
    verdict: str
    proof: ProofNode | None = None
    diagnostic: str = ""


class Runner(NativeDockerRunner):
    """Each action has its own cancellation flag and shares the session budget."""

    cancel = None

    def run(self, *args, **kwargs):
        if self.cancel is not None:
            if self.cancel.is_set():
                raise TimeoutError("action cancelled")
            kwargs.setdefault("cancel_event", self.cancel)
        remaining = self.deadline - perf_counter()
        if remaining <= 0:
            raise TimeoutError("session deadline exceeded")
        kwargs["timeout_s"] = min(kwargs.get("timeout_s") or remaining, remaining)
        return super().run(*args, **kwargs)


def execute(route, goal, children, runner, directory, limit, cancel: Event, options):
    active = copy(runner)
    active.cancel = cancel
    active.deadline = min(active.deadline, perf_counter() + limit)
    try:
        if route.action != "verify":
            verdict, proof, diagnostic = assemble(
                route, goal, children, runner=active, log_dir=directory, timeout_s=limit
            )
            return Outcome(verdict, proof, diagnostic[-1500:])
        with use_tactic(route.tool, route.tactic):
            node = verify_goal(
                goal,
                route.tool,
                runner=active,
                timeout_s=limit,
                log_dir=directory,
                expected=route.arguments,
                limits=options,
            )
        return Outcome(node.verdict, node, node.receipt.diagnostic[-1500:])
    except Unsupported as exc:
        return Outcome("UNSUPPORTED", diagnostic=str(exc))
    except TimeoutError as exc:
        return Outcome("TIMEOUT", diagnostic=str(exc))
    except (OSError, RuntimeError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as exc:
        return Outcome("ERROR", diagnostic=str(exc))
