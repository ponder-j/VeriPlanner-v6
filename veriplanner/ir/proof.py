"""Source-bound proof obligations and their AND/OR alternatives.

Graphs contain no scheduler state. Premises are ordered because the same
collection of goals in another order need not instantiate the same rule.
"""

from __future__ import annotations

import json
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import TYPE_CHECKING

from veriplanner.defaults import DEFAULT_RULES, DEFAULT_TOOLS
from veriplanner.ir.identity import sha256_canonical_json

if TYPE_CHECKING:
    from veriplanner.kernel.goals import DualExitGoal
    from veriplanner.kernel.proof import ProofNode

FORMAT = "veriplanner.plan.v6"


def write_json(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        json.dumps(data, ensure_ascii=False, indent=2, allow_nan=False) + "\n", encoding="utf-8"
    )


def read_json(path):
    return json.loads(Path(path).read_text(encoding="utf-8-sig"))


@dataclass(frozen=True)
class VerificationProblem:
    source: str
    sources: dict[str, str]
    functions: tuple[str, ...]
    hints: dict
    tools: tuple[str, ...] = DEFAULT_TOOLS
    rules: tuple[str, ...] = DEFAULT_RULES
    tactics: dict[str, list[str]] = field(default_factory=dict)
    frontend: str = "source"

    @classmethod
    def load(cls, data):
        return cls(**(data | {k: tuple(data[k]) for k in ("functions", "rules", "tools")}))


@dataclass(frozen=True)
class ProofRoute:
    target: str
    action: str
    premises: tuple[str, ...] = ()
    arguments: dict = field(default_factory=dict)
    tool: str = ""
    tactic: str = "default"

    @property
    def is_domain(self):
        return "domain" in self.arguments

    @property
    def is_error(self):
        return self.action in ("error_decomp", "rel_error_decomp")

    def pending(self, proved):
        """An error budget must be checked before spending resources on its other premises."""
        if self.is_error and self.premises[0] not in proved:
            return (self.premises[0],)
        return tuple(k for k in self.premises if k not in proved)

    @property
    def is_join(self):
        return self.action in {"partition_join", "guarded_return"}

    @property
    def id(self):
        return sha256_canonical_json(asdict(self))


@dataclass
class ProofPlan:
    problem: VerificationProblem
    roots: dict[str, str]
    goals: dict[str, DualExitGoal]
    routes: list[ProofRoute]
    frontend_records: dict
    dependencies: dict[str, tuple[str, ...]]
    rejected: list[dict]

    def to_dict(self):
        return {
            "format": FORMAT,
            "problem": asdict(self.problem),
            "roots": self.roots,
            "goals": {k: asdict(v) for k, v in self.goals.items()},
            "routes": [asdict(r) | {"id": r.id} for r in self.routes],
            "frontend_records": self.frontend_records,
            "dependencies": self.dependencies,
            "rejected": self.rejected,
        }

    def route_index(self):
        index = {}
        for route in self.routes:
            index.setdefault(route.target, []).append((route.id, route))
        return index

    def dispatchable(self, state, *, index=None):
        """Compute legal targets independently of the configured search policy.

        Per-route barriers are only local. A shared obligation remains available
        if any live consumer is entitled to ask for it.
        """
        if index is None:
            index = self.route_index()
        visited, ready = set(), set()
        pending = list(self.roots.values())
        while pending:
            key = pending.pop()
            if key in visited or key in state.proofs or key in state.refuted:
                continue
            visited.add(key)
            deps = [k for k in self.dependencies.get(key, ()) if k not in state.proofs]
            if deps:
                pending.extend(deps)
                continue
            for rid, route in index.get(key, ()):
                if rid in state.attempted or not state.refuted.isdisjoint(route.premises):
                    continue
                need = route.pending(state.proofs)
                if need:
                    pending.extend(need)
                else:
                    ready.add(rid)
        return ready

    def fingerprint(self):
        # Exclude session paths and diagnostics from the experiment identity.
        data = self.to_dict()
        data.pop("frontend_records")
        data.pop("rejected")
        inputs = data["problem"]
        manifest = inputs.pop("sources")
        inputs["source"] = manifest.pop(inputs["source"])
        inputs["extra_sources"] = sorted(manifest.values())
        return sha256_canonical_json(data)

    def save(self, destination):
        write_json(destination, self.to_dict())


@dataclass
class ExecutionState:
    proofs: dict[str, ProofNode] = field(default_factory=dict)
    winners: dict[str, str] = field(default_factory=dict)
    refuted: set[str] = field(default_factory=set)
    attempted: set[str] = field(default_factory=set)
    running: dict[str, ProofRoute] = field(default_factory=dict)
    events: list[dict] = field(default_factory=list)
    # Resource hints for optional overlapping attempts. Actual admission
    # remains the responsibility of ResourceBudget.
    resource_limits: tuple[int, int] | None = None
    reservations: dict[str, tuple[int, int]] = field(default_factory=dict)
    review_due: dict[str, float] = field(default_factory=dict)
    selection_s: float = 0.0
    selections: int = 0
