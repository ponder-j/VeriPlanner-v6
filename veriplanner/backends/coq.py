"""CoqInterval binding for the canonical translated declaration."""

from veriplanner.extensions import Result


def render(goal, statement, recipe, options):
    from veriplanner.decomp.coq_interval import _render_task
    from veriplanner.tactics.coq import prefer_bisection

    return _render_task(
        statement,
        recipe,
        bisect_first=prefer_bisection(goal, statement),
        bisect_reduced=options.executing,
    )


def run(task, call):
    from veriplanner.decomp.coq_interval import execute_coq_interval

    verdict, diagnostic = execute_coq_interval(task, call.directory, call.runner, call.timeout_s)
    return Result(verdict, diagnostic)


def check(evidence):
    from veriplanner.decomp.coq_interval import audit_coq_interval

    audit_coq_interval(evidence.goal, evidence.folder, evidence.log)
    return True
