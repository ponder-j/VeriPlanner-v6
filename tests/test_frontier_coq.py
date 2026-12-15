"""Compile and independently recheck the abstract Frontier result."""

import json
import os
import subprocess
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]


@pytest.mark.docker
@pytest.mark.skipif(os.getenv("RUN_DOCKER_ALL") != "1", reason="set RUN_DOCKER_ALL=1")
def test_frontier_has_no_open_assumptions():
    pin = json.loads((ROOT / "docker/native.lock.json").read_bytes())
    proof_dir = ROOT / "proofs"
    result = subprocess.run(
        [
            os.getenv("VERIPLANNER_DOCKER_BIN") or "docker",
            "run",
            "--rm",
            "--network",
            "none",
            "--user",
            "10001:10001",
            "--cpus",
            "1",
            "--memory",
            "2048m",
            "--mount",
            f"type=bind,source={proof_dir},target=/src,readonly",
            "--workdir",
            "/tmp",
            "--entrypoint",
            "/bin/sh",
            pin["image_id"],
            "-c",
            "cp /src/Frontier.v . && coqc -q Frontier.v && coqchk -silent Frontier",
        ],
        capture_output=True,
        text=True,
        timeout=90,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    assert result.stdout.splitlines() == ["Closed under the global context"] * 6
