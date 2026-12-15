"""The host orchestrates opaque bindings. It must not grow a second solver switch."""

import ast
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1] / "veriplanner"


def imports(path):
    for n in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
        if isinstance(n, ast.ImportFrom):
            yield n.module or ""
        if isinstance(n, ast.Import):
            yield from (a.name for a in n.names)


def test_new_code_uses_owners_instead_of_legacy_facades():
    legacy = {"dual_exit", "_obligations", "_native", "exhaustive_oracle"}
    for path in ROOT.rglob("*.py"):
        for module in imports(path):
            assert module.rsplit(".", 1)[-1] not in legacy, (path, module)


@pytest.mark.parametrize("area", ["engine", "planner", "scheduler", "evidence"])
def test_search_has_no_solver_implementation_dependencies(area):
    for path in (ROOT / area).glob("*.py"):
        for module in imports(path):
            if module.startswith("veriplanner.backends"):
                assert module in {"veriplanner.backends.execute", "veriplanner.backends.dispatch"}
            assert module.split(".")[0] != "z3"
            assert not module.startswith(("veriplanner.decomp.", "veriplanner.translators.")), (
                path,
                module,
            )


def test_translation_does_not_import_execution_or_search():
    for path in (ROOT / "translators").glob("*.py"):
        for module in imports(path):
            assert not module.startswith(
                (
                    "veriplanner.backends",
                    "veriplanner.engine",
                    "veriplanner.scheduler",
                    "veriplanner.planner",
                    "veriplanner.tactics",
                    "subprocess",
                )
            ), (path, module)
