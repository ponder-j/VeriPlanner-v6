"""Expose floating partitions as ordered proof obligations for the local scheduler."""

from veriplanner.decomp.domain_partition import CasePlan, split_cases
from veriplanner.decomp.floating_cases import floating_partition
from veriplanner.kernel.goals import DualExitGoal
from veriplanner.kernel.proof import ProofNode
from veriplanner.kernel.rules import tactic_guarded_return

__all__ = ["join", "propose"]


def applicable(goal):
    return goal.return_type in ("float", "double")


def propose(goal: DualExitGoal) -> tuple[str, dict, tuple[DualExitGoal, ...]] | None:
    """Propose a coverage proof, optional exit implications, and all cells.

    The first arguments.get("logic_count", 1) entries are logical premises.
    Remaining goals retain their order even if two guards coincide.
    """
    plan = floating_partition(goal)
    return (plan.action, plan.arguments, plan.premises) if plan else None


def join(goal: DualExitGoal, action: str, arguments: dict, children: tuple[ProofNode, ...]) -> ProofNode:
    """Reconstruct ordinary proof-tree rules without running any proof search.

    The scheduler supplies checked children. Replay checks the complete resulting
    subtree independently of the heuristic that originally suggested this split.
    """
    if action == "guarded_return" and arguments == {}:
        cover, *branches = tactic_guarded_return(goal)
        plan = CasePlan(goal, (cover,), tuple(branches))
    elif action == "partition_join" and isinstance(arguments, dict):
        predicates = arguments.get("predicates")
        if (
            set(arguments) != {"logic_count", "predicates"}
            or type(arguments["logic_count"]) is not int
            or not isinstance(predicates, list)
            or not 2 <= len(predicates) <= 68
        ):
            raise ValueError("invalid partition arguments")
        plan = split_cases(goal, predicates)
        if arguments != plan.arguments:
            raise ValueError("partition arguments differ from the reconstructed premises")
    else:
        raise ValueError("invalid partition action or arguments")
    return plan.assemble(children)
