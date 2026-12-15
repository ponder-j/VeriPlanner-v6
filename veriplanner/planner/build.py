"""Enumerate admissible proof alternatives without launching any prover."""

from dataclasses import asdict

from veriplanner.backends.dispatch import probe
from veriplanner.extensions import current_catalog
from veriplanner.frontend.problem import recover
from veriplanner.ir import sha256_canonical_json
from veriplanner.ir.proof import (
    DEFAULT_RULES,
    FORMAT,
    ProofPlan,
    ProofRoute,
    VerificationProblem,
)
from veriplanner.kernel.inference import ERROR_RULES
from veriplanner.planner.domain import candidates, selected_tactics
from veriplanner.rules import partition
from veriplanner.rules.recipes import Expansion, action_route
from veriplanner.rules.structural import expand, validate_hints
from veriplanner.support._c_source import Unsupported
from veriplanner.tactics import available_tactics
from veriplanner.tactics.return_ranges import range_strategy


def validate(spec):
    validate_hints(spec.hints)
    tools = tuple(current_catalog().backends)
    if not spec.tools or set(spec.tools) - set(tools):
        raise ValueError(f"expected a nonempty subset of {tools}")
    if not spec.rules or set(spec.rules) - set(DEFAULT_RULES):
        raise ValueError(f"expected a nonempty subset of {DEFAULT_RULES}")
    selected_tactics(spec)
    for tool, names in spec.tactics.items():
        if tool == "domain":
            continue
        if (
            tool not in spec.tools
            or not isinstance(names, (tuple, list))
            or not names
            or set(names) - set(available_tactics(tool))
        ):
            raise ValueError(f"invalid tactic list for {tool}")


def build(spec, records):
    validate(spec)
    origins, needs = recover(spec, records)
    roots, goals, routes, rejected = {}, {}, [], []
    goal_keys = {}
    dependencies = {}
    seen = set()
    strategies = selected_tactics(spec)
    gates = {tool for tool in spec.tools if current_catalog().backend(tool).logical_gate}
    leaf_checks = set()
    used = set()

    def add(route):
        if route.id not in seen:
            seen.add(route.id)
            routes.append(route)

    def add_leaves(key, goal, logic=False):
        if (key, logic) in leaf_checks:
            return
        leaf_checks.add((key, logic))

        def reject(candidate, reason):
            rejected.append({"goal": key, "candidate": candidate, "reason": reason})

        for tool in spec.tools:
            if logic and gates and tool not in gates:
                continue
            for name in spec.tactics.get(tool, ("default",)):
                try:
                    args = probe(goal, tool, name)
                except Unsupported as exc:
                    reject(tool + "/" + name, str(exc))
                    continue
                add(ProofRoute(key, "verify", arguments=args, tool=tool, tactic=name))

    def add_expansion(key, expansion, strategy, owner):
        premises = []
        for index, child in enumerate(expansion.children):
            leaf = not isinstance(child, Expansion)
            g = child if leaf else child.goal
            subkey = sha256_canonical_json([owner, False, asdict(g)])
            goals.setdefault(subkey, g)
            if leaf:
                # The budget is a pure arithmetic obligation. The other
                # premises compete over the user-selected applicable tools.
                budget = expansion.rule in ERROR_RULES and index == 0
                add_leaves(subkey, g, budget)
            else:
                add_expansion(subkey, child, strategy, owner)
            premises.append(subkey)
        add(action_route(key, expansion, tuple(premises), strategy))

    def visit(goal, hints, owner, *, entry=False, cell=False, logic=False):
        # Root contracts are bound to their owning function. Identical children
        # may be shared across alternatives within the same semantic scope.
        key = sha256_canonical_json([owner, entry, asdict(goal)])
        first = key not in used
        used.add(key)
        goals[key] = goal

        def reject(candidate, reason):
            rejected.append({"goal": key, "candidate": candidate, "reason": reason})

        for action, args, children in expand(goal, hints, spec.rules, reject):
            premises = tuple(visit(g, h, owner) for g, h in children)
            add(ProofRoute(key, action, premises, args))
        if not first:
            return key
        # An explicit rule-only experiment can still close terminal premises.
        # A declared cut or loop with NO valid proposal must not silently fall back.
        structural = (
            entry
            or "prefix_return_post" in hints
            or ("while" in spec.rules and bool(hints.get("invariants")))
        )
        local = strategies
        if hints.get("return_ranges") and "domain" in spec.rules:
            # Explicit hints replace implicit defaults only on the owning goal.
            ranges = range_strategy(goal, hints["return_ranges"])
            local = (ranges, *strategies) if "domain" in spec.tactics else (ranges,)
        if not logic and local:
            for strategy, expansion in candidates(goal, local, spec.tools, reject):
                add_expansion(key, expansion, strategy, owner)
        if "direct" in spec.rules or (not structural and not (cell and strategies)):
            add_leaves(key, goal, logic)
        if entry and "partition" in spec.rules and partition.applicable(goal):
            try:
                proposal = partition.propose(goal)
            except Unsupported as exc:
                reject("partition", str(exc))
                proposal = None
            if proposal is None:
                reject("partition", "no domain split")
            else:
                action, arguments, children = proposal
                n = arguments.get("logic_count", 1)
                if not 0 < n < len(children):
                    raise ValueError("partition must prove its cover and have at least one cell")
                gates = tuple(visit(g, {}, owner, logic=True) for g in children[:n])
                cells = tuple(visit(g, {}, owner, cell=True) for g in children[n:])
                # The proof requires both cover and cells. The additional dependency
                # is a dispatch barrier, not a permission to assume the cover.
                for child in cells:
                    dependencies[child] = tuple(dict.fromkeys(gates))
                add(ProofRoute(key, action, gates + cells, arguments))
        return key

    for name, goal in origins.items():
        hints = spec.hints if spec.hints.get("function", name) == name else {}
        is_entry = spec.frontend != "modular" or name in spec.functions
        key = visit(goal, hints if is_entry else {}, name, entry=is_entry)
        goal_keys[name] = key
        if is_entry:
            roots[name] = key
        if needs.get(name):
            dependencies[key] = tuple(goal_keys[dep] for dep in needs[name])
    return ProofPlan(spec, roots, goals, routes, records, dependencies, rejected)


def restore(document):
    """Never dispatch a route solely on the strength of imported JSON."""
    if document.get("format") != FORMAT:
        raise ValueError("expected a v6 source-bound plan")
    plan = build(VerificationProblem.load(document["problem"]), document["frontend_records"])
    if sha256_canonical_json(plan.to_dict()) != sha256_canonical_json(document):
        raise ValueError("plan differs from reconstructed goals, premises or registered tactics")
    return plan
