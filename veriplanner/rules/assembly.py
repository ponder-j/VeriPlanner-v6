"""Reconstruct and bind a planned rule application. No search happens here."""

from veriplanner.kernel.proof import ProofNode

from .recipes import parameters

_STRUCTURAL = frozenset(("seq", "while", "consequence"))


def assemble(route, goal, children, *, runner, log_dir, timeout_s):
    if route.is_domain:
        args = parameters(route)
        if route.action == "symbolic_binade":
            from veriplanner.decomp.tabular_assembly import compose_binade

            return compose_binade(
                goal, args, children, runner=runner, log_dir=log_dir, timeout_s=timeout_s
            )
        if route.is_error:
            from veriplanner.decomp.coq_error_compose import compose_error

            return compose_error(
                goal, route.action, args, children, runner=runner, log_dir=log_dir, timeout_s=timeout_s
            )
        node = ProofNode(goal, route.action, children, args)
    elif route.action in _STRUCTURAL:
        node = ProofNode(goal, route.action, children, route.arguments)
    elif route.is_join:
        from veriplanner.rules.partition import join

        node = join(goal, route.action, route.arguments, children)
    else:
        raise ValueError("unknown proof action")
    return "PROVED", node, ""


def check_assembly(route, goal, children, node):
    if route.is_domain:
        from .recipes import bind_application

        bind_application(route, goal, children, node)
    elif route.is_join:
        from .partition import join

        if node != join(goal, route.action, route.arguments, children):
            raise ValueError("partition does not bind the checked cells in order")
    elif route.action in _STRUCTURAL:
        if node.tactic != route.action or node.arguments != route.arguments or node.children != children:
            raise ValueError("rule evidence does not bind the selected premises")
    else:
        raise ValueError("unknown proof action")
