"""Expose class-specific and constant-result proofs as ordinary checked premises."""
from veriplanner.decomp.floating_cases import _class_contract, _early_values, _entry_bounds
from veriplanner.kernel.goals import _conjunction

from .domain import Application, _register


def _scalar(goal):
    return goal.at_entry and goal.return_type in ("float", "double") and bool(goal.body)


@_register("ieee.classes", applicable=_scalar)
def class_contract(goal):
    frame = _class_contract(goal)
    if frame:
        return Application("frame_return", frame)


@_register("scalar.constant", applicable=_scalar)
def constant(goal):
    for value in _early_values(goal):
        post = _conjunction([_entry_bounds(goal), r"\is_finite(\result)", rf"\result == {value}"])
        yield Application("consequence", {"return_post": post})
