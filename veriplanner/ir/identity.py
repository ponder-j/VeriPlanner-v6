"""Stable content hashes for verification inputs, plans and evidence."""

from __future__ import annotations

import hashlib
import json
from collections.abc import Iterable, Mapping
from dataclasses import fields, is_dataclass
from enum import Enum
from pathlib import Path
from typing import Any


def json_data(value: Any) -> Any:
    """Preserve all keys, including function and variable names such as pid."""
    if isinstance(value, Enum):
        return value.value
    if is_dataclass(value) and not isinstance(value, type):
        value = {f.name: getattr(value, f.name) for f in fields(value)}
    if isinstance(value, Mapping):
        result = {}
        for key, item in value.items():
            if not isinstance(key, str):
                raise TypeError("JSON object keys must be strings")
            result[key] = json_data(item)
        return result
    if isinstance(value, (set, frozenset)):
        value = sorted(value)  # State sets contain only string IDs.
    if isinstance(value, (tuple, list)):
        return [json_data(item) for item in value]
    return value


def canonical_json(value: Any) -> str:
    return json.dumps(json_data(value), sort_keys=True,
                      ensure_ascii=False, allow_nan=False, separators=(",", ":"))


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: str | Path) -> str:
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def sha256_canonical_json(value: Any) -> str:
    return sha256_bytes(canonical_json(value).encode("utf-8"))


def compute_source_manifest(root: str | Path, source_files: Iterable[str | Path]) -> dict[str, str]:
    """Hash files under root using checkout-independent, slash-separated keys."""
    root = Path(root).absolute()
    resolved_root = root.resolve()
    manifest = {}
    for source in source_files:
        path = root / source
        # Keep the declared logical name of an in-tree symlink, but never
        # dereference a link outside the source tree to compute its digest.
        relative = path.relative_to(root)
        resolved = path.resolve()
        resolved_relative = resolved.relative_to(resolved_root)
        if ".." in relative.parts:
            relative = resolved_relative
        manifest[relative.as_posix()] = sha256_file(resolved)
    return dict(sorted(manifest.items()))
