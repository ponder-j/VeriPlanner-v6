"""Build and smoke-test the pinned Linux/amd64 Lean environment, then record its ID."""

import json
import os
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.parse import urlsplit

HERE = Path(__file__).resolve().parent
LOCK = Path(os.environ.get("VERIPLANNER_LEAN_LOCK") or (HERE / "lean4-mathlib.lock.json"))
DOCKER = os.environ.get("VERIPLANNER_DOCKER_BIN", "").strip() or "docker"


def image_id(tag):
    return subprocess.check_output(
        [DOCKER, "image", "inspect", "--format", "{{.Id}}", tag], text=True
    ).strip()


def build():
    lock = json.loads(LOCK.read_bytes())
    reuse = os.environ.get("VERIPLANNER_LEAN_REUSE_PINNED_BUILD") == "1"
    if not reuse and image_id(lock["base"]) != lock["base_id"]:
        raise ValueError("ubuntu:24.04 differs from the locked base image")
    args = [
        "docker",
        "build",
        "--pull=false",
        "--progress=plain",
        "--build-arg",
        "TOOLCHAIN=" + lock["toolchain"],
        "--build-arg",
        "LEAN_SHA256=" + lock["linux_x86_64_sha256"],
        "--build-arg",
        "CACHE_SHA256=" + lock["prelude_cache_tar_sha256"],
        "--build-arg",
        "MATHLIB_REV=" + lock["mathlib_commit"],
    ]
    if reuse:
        # Offline incremental build from the exact locked developer environment.
        prior = lock["previous_worker"]
        if prior["tag"] == lock["tag"] or image_id(prior["tag"]) != prior["image_id"]:
            raise ValueError("invalid Lean incremental build image")
        args.extend(["--network=none", "--build-arg", "LEAN_BUILD_ENV=" + prior["tag"]])
    for key in ("http_proxy", "https_proxy"):
        proxy = os.environ.get(key.upper())
        if proxy and os.name == "nt" and urlsplit(proxy).hostname in ("127.0.0.1", "localhost"):
            proxy = proxy.replace(urlsplit(proxy).hostname, "host.docker.internal", 1)
        if proxy:
            args.extend(["--build-arg", key + "=" + proxy])
    scratch = HERE.parent / ".tmp"
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix="lean4-build-", dir=scratch) as temp:
        context = Path(temp)
        shutil.copytree(HERE / "lean4", context / "lean4")
        shutil.copyfile(HERE / "Dockerfile.lean4-mathlib", context / "Dockerfile")
        downloads = context / "downloads"
        downloads.mkdir()
        cache_archives = context / "mathlib-cache"
        cache_archives.mkdir()
        # Optional host cache for slow connections. The toolchain checksum and
        # git revisions are checked inside the build, including on a cache hit.
        cache = Path(
            os.environ.get("VERIPLANNER_LEAN_DOWNLOADS", HERE.parent / ".tmp/lean4-mathlib-downloads")
        )
        for name in ("lean.tar.zst", "repos.tar", "oleans.tar"):
            src = cache / name
            if not reuse and src.is_file():
                dest = (cache_archives if name == "oleans.tar" else downloads) / name
                try:
                    os.link(src, dest)
                except OSError:
                    shutil.copyfile(src, dest)
        subprocess.run([DOCKER, *args[1:], "-t", lock["tag"], str(context)], check=True)
    ident = image_id(lock["tag"])
    subprocess.run(
        [DOCKER, "run", "--rm", "--init", "--network", "none", ident, "python3", "smoke.py"], check=True
    )
    lock["image_id"] = ident
    tmp = LOCK.with_suffix(".tmp")
    tmp.write_bytes((json.dumps(lock, indent=2) + "\n").encode())
    tmp.replace(LOCK)
    print(lock["tag"], ident)


if __name__ == "__main__":
    build()
