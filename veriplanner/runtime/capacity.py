"""Read the container engine's ceiling, independently of the Windows host."""

import os
import subprocess
from dataclasses import dataclass
from functools import lru_cache

from .docker_runner import load_tools_config


@dataclass(frozen=True)
class Capacity:
    slots: int
    memory_mb: int
    source: str


def detect(docker):
    try:
        result = subprocess.run(
            [docker, "info", "--format", "{{.NCPU}} {{.MemTotal}}"],
            capture_output=True,
            timeout=3,
            check=True,
        )
        slots, total = map(int, result.stdout.split())
        if slots > 0 and total >= 1024**2:
            return Capacity(slots, total // 1024**2, "docker")
    except (OSError, subprocess.SubprocessError, ValueError):
        pass
    # Keep planning and in-process backends usable when Docker is offline.
    return Capacity(min(os.cpu_count() or 1, 4), 8192, "offline")


@lru_cache(maxsize=1)
def capacity():
    return detect(load_tools_config()["docker"]["command"][0])


def resolve(slots, memory_mb):
    if slots is not None and memory_mb is not None:
        return slots, memory_mb
    detected = capacity()
    return (
        detected.slots if slots is None else slots,
        detected.memory_mb if memory_mb is None else memory_mb,
    )
