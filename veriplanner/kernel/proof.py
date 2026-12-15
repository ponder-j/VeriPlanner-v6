"""Proof tree serialization and theorem identity."""
from __future__ import annotations

import json
from dataclasses import asdict, dataclass, field

from veriplanner.support._c_source import (
    digest,
)

from .goals import DualExitGoal


@dataclass(frozen=True)
class Receipt:
    tool: str
    verdict: str
    goal_sha256: str
    timeout_s: float
    directory: str
    files: dict[str, str]
    diagnostic: str
    wp_goal_timeout: int | None = None


@dataclass(frozen=True)
class ProofNode:
    goal: DualExitGoal
    tactic: str
    children: tuple[ProofNode, ...] = ()
    arguments: dict = field(default_factory=dict)
    receipt: Receipt | None = None

    @property
    def verdict(self):
        return self.receipt.verdict if self.receipt else None


@dataclass(frozen=True)
class ProofTree:
    root: ProofNode

    def nodes(self):
        """Visit the root before its children, in proof order."""
        pending = [self.root]
        while pending:
            node = pending.pop()
            yield node
            pending.extend(reversed(node.children))

    def to_json(self):
        def export(node):
            goal = asdict(node.goal) | {"entry_snapshots": dict(node.goal.entry_snapshots)}
            if node.goal.fp_contract:
                del goal["fp_contract"]
            if not node.goal.assigns_nothing:
                del goal["assigns_nothing"]
            receipt = asdict(node.receipt) if node.receipt else None
            if receipt and receipt["wp_goal_timeout"] is None:
                del receipt["wp_goal_timeout"]
            return dict(goal=goal, tactic=node.tactic, arguments=node.arguments,
                        children=[export(child) for child in node.children],
                        receipt=receipt)
        document = {"schema_version": "v6"}
        document["root"] = export(self.root)
        return json.dumps(document, ensure_ascii=False, indent=2)

    @classmethod
    def from_json(cls, text):
        def read(goal, tactic, children, arguments, receipt):
            snapshots = goal.pop("entry_snapshots")
            goal.setdefault("label_posts", ())
            goal = DualExitGoal(**goal)
            if snapshots != goal.entry_snapshots:
                raise ValueError("invalid entry snapshot map")
            return ProofNode(goal, tactic, tuple(read(**c) for c in children),
                             arguments, Receipt(**receipt) if receipt is not None else None)
        data = json.loads(text)
        if set(data) != {"schema_version", "root"} or data["schema_version"] != "v6":
            raise ValueError("invalid proof tree")
        return cls(read(**data["root"]))


def _goal_digest(goal):
    fields = asdict(goal)
    if not goal.label_posts:
        del fields["label_posts"]  # Keep existing receipts replayable.
    if goal.fp_contract:
        del fields["fp_contract"]
    if not goal.assigns_nothing:
        del fields["assigns_nothing"]
    return digest(json.dumps(fields, sort_keys=True, separators=(",", ":")))
