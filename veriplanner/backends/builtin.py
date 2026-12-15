"""Composition root for built-in solvers. Only this module enumerates them."""

from veriplanner.extensions import Backend, Checker, Translator, Unsupported


def _lean(goal, options):
    from veriplanner.kernel.goals import _uses_pointer

    if _uses_pointer(goal) or goal.label_posts:
        raise Unsupported("Lean requires a scalar goal with no labeled exits")
    from veriplanner.translators.lean import translate_real

    return translate_real(goal)


def _bitvectors(goal, options):
    from veriplanner.kernel.goals import _uses_pointer

    if _uses_pointer(goal) or goal.label_posts:
        raise Unsupported("Lean requires a scalar goal with no labeled exits")
    from veriplanner.translators.lean_bv import translate_bv

    return translate_bv(goal)


def _coq(goal, options):
    from veriplanner.translators.coq import translate_coq

    return translate_coq(goal)


def _smt(goal, options):
    from veriplanner.translators.smtlib import lower_smtlib

    return lower_smtlib(goal)


def _oracle(goal, options):
    from veriplanner.translators.domains import ExhaustiveConfig
    from veriplanner.translators.oracle import lower_oracle

    if options.planning:
        config = ExhaustiveConfig(max_cardinality=(1 << 63) - 1)
    elif options.oracle_config is not None:
        config = options.oracle_config
    elif options.max_points is not None:
        config = ExhaustiveConfig(max_cardinality=options.max_points, workers=min(2, options.workers))
    else:
        config = ExhaustiveConfig()
    return lower_oracle(goal, config)


def install(catalog):
    from veriplanner.decomp.lean4_worker import MODES
    from veriplanner.translators import native

    from . import coq, lean, oracle, smt
    from .native import BMC, check_native, run_native

    translators = (
        Translator("smtlib", _smt),
        Translator("lean-real", _lean),
        Translator("lean-bv", _bitvectors),
        Translator("coq-real", _coq),
        Translator("oracle", _oracle),
        Translator("c-wp", native.wp),
        Translator("bmc", native.bmc),
        Translator("gappa", native.gappa),
    )
    for t in translators:
        catalog = catalog.with_translator(t)
    for name, fn in (
        ("smt-unsat", smt.check),
        ("lean-kernel", lean.check),
        ("coq-kernel", coq.check),
        ("finite-domain", oracle.check),
        ("native", check_native),
    ):
        catalog = catalog.trust_checker(Checker(name, fn))
    adapters = [
        Backend("z3", "smtlib", smt.run_smt, "smt-unsat", prior_s=0.03, logical_gate=True),
        Backend("framac-wp", "c-wp", run_native, "native", prior_s=2.4, capabilities={"wp-timeout"}),
        Backend("gappa", "gappa", run_native, "native", prior_s=4.0),
        Backend(
            "coq-interval",
            "coq-real",
            coq.run,
            "coq-kernel",
            prior_s=5.0,
            render=coq.render,
            tactic_family="coq-interval",
            capabilities={"coq-composition"},
        ),
        Backend(
            "exhaustive-oracle",
            "oracle",
            oracle.run,
            "finite-domain",
            prior_s=8.0,
            capabilities={"oracle-config"},
        ),
    ]
    for name in BMC:
        adapters.append(
            Backend(
                name,
                "bmc",
                run_native,
                "native",
                prior_s={"esbmc-bitwuzla": 1.0, "esbmc-z3": 1.5}.get(name, 3.0),
            )
        )
    for name, mode in MODES.items():
        adapters.append(
            Backend(
                name,
                "lean-bv" if mode == "bv" else "lean-real",
                lean.run,
                "lean-kernel",
                prior_s=1.8 if mode == "bv" else 3.0,
                render=lean.render,
                session=lean.session,
                tactic_family="lean4-" + mode,
                capabilities={"serialized-lean"},
            )
        )
    for backend in adapters:
        catalog = catalog.with_backend(backend)
    return catalog
