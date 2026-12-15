"""A native program and its exact tool-specific input, before execution."""

from dataclasses import dataclass

from .c import Task


@dataclass(frozen=True)
class NativeInput:
    source: Task
    harness: str = ""
    formula: str = ""
    inputs: tuple[str, ...] = ()


def bmc(goal, options):
    from .bmc import lower_bmc

    task, harness = lower_bmc(goal, options.tool)
    return NativeInput(task, harness=harness)


def wp(goal, options):
    from .wp import lower_wp

    return NativeInput(lower_wp(goal))


def gappa(goal, options):
    from .gappa import lower_gappa

    task, formula, inputs = lower_gappa(goal)
    return NativeInput(task, formula=formula, inputs=inputs)
