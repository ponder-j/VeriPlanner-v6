"""Exact Docker receipt grammar shared by native, Coq and oracle proofs."""
from __future__ import annotations

import csv
import json
import re
import sysconfig
from pathlib import Path

from veriplanner.runtime.evidence import receipt_path

_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")


def asset(relative):
    base = Path(__file__).resolve().parents[2]
    if (base / "pyproject.toml").is_file() and (base / relative).is_file():
        return base / relative
    return Path(sysconfig.get_path("data")) / "share/veriplanner" / relative


def pinned_image(image):
    if _DIGEST.fullmatch(image):
        return image
    interval = json.loads(asset("docker/coq-interval.lock.json").read_bytes())
    pins = {interval["tag"]:interval["image_id"], interval["base"]:interval["base_id"]}
    for filename in ("docker/native.lock.json", "docker/lean4-mathlib.lock.json"):
        lock = json.loads(asset(filename).read_bytes())
        pins[lock["tag"]] = lock["image_id"]
    digest = pins.get(image)
    if not digest or not _DIGEST.fullmatch(digest):
        raise ValueError(f"unlocked verifier image {image!r}")
    return digest


def check_invocation(command, folder, *, tool, args, cpus=None, image_tool=None):
    """Allow exactly one writable /work mount and the configured argv in order."""
    from veriplanner.decomp.musl_prep import tools_config
    config = tools_config()
    spec = config["tools"][tool]
    image = pinned_image(config["tools"][image_tool or tool]["image"])
    cpu = spec["cpu_slots"] if cpus is None else cpus
    argv = command
    if (not isinstance(argv, (tuple,list)) or len(argv)<16
            or not all(type(a) is str for a in argv)
            or argv[0] not in {"docker", config["docker"]["command"][0]}
            or list(argv[1:6]) != ["run","--rm","--network","none","--name"]
            or not re.fullmatch("veriplanner-[0-9a-f]{32}", argv[6])
            or list(argv[7:14]) != ["--cpus",str(cpu),"--memory",f"{spec['mem_mb']}m",
                                    "--entrypoint",spec["bin"],"--mount"]
            or list(argv[15:]) != [image,*spec["default_args"],*args]):
        raise ValueError(f"{tool} Docker binding or verifier arguments mismatch")
    try:
        fields = next(csv.reader([argv[14]], strict=True))
        if (len(fields) != 3 or fields[0]!="type=bind" or fields[2]!="target=/work"
                or not fields[1].startswith("source=") or "\n" in argv[14] or "\r" in argv[14]
                or receipt_path(fields[1][7:]).resolve(strict=True) != folder.resolve(strict=True)):
            raise ValueError("unexpected work mount")
    except (OSError, csv.Error, ValueError, StopIteration) as exc:
        raise ValueError(f"{tool} Docker binding or work mount mismatch") from exc
