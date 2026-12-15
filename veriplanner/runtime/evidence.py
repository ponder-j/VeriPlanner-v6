"""Resolve scoped, relocated proof receipts."""
from contextlib import contextmanager
from contextvars import ContextVar
from pathlib import Path, PurePosixPath, PureWindowsPath

_RELOCATION = ContextVar("veriplanner_relocation", default=None)


@contextmanager
def replay_location(record, run, source):
    """Use relocated evidence for a moved, self-contained single-file proof."""
    if (_RELOCATION.get() is not None or
            (Path(record["directory"]) == run.resolve() and Path(record["source"]) == source.resolve())):
        yield
    else:
        with relocated_evidence(record, run, source):
            yield


@contextmanager
def relocated_evidence(record, run, source):
    """Resolve original paths exclusively under this run, never on the original host."""
    path_type = PureWindowsPath if PureWindowsPath(record["directory"]).drive else PurePosixPath
    original = path_type(record["directory"])
    original_source = path_type(record["source"])
    if not original.is_absolute() or not original_source.is_absolute() or ".." in original.parts:
        raise ValueError("invalid original evidence location")
    folders = set()
    token = _RELOCATION.set((original, run.resolve(), original_source, source, folders))
    try:
        yield folders
    finally:
        _RELOCATION.reset(token)


def cil_input_path(raw):
    binding = _RELOCATION.get()
    if binding is None:
        return Path(raw)
    _, _, original, source, _ = binding
    if type(original)(raw) != original:
        raise ValueError("portable CIL replay requires a self-contained translation unit")
    return source


def receipt_path(raw):
    """Translate only known historic prefixes, without rewriting signed bytes."""
    binding = _RELOCATION.get()
    if binding is not None:
        original, run, _, _, folders = binding
        relative = type(original)(raw).relative_to(original)
        if not relative.parts or any(p == ".." or ":" in p or "\\" in p for p in relative.parts):
            raise ValueError("invalid portable receipt path")
        folder = run.joinpath(*relative.parts)
        if folder.resolve() != folder or not folder.is_dir():
            raise ValueError("missing or redirected portable evidence")
        folders.add(folder)
        return folder
    return Path(raw)
