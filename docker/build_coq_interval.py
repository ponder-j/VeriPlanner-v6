"""Stage SHA256-pinned public packages on the host and build without networking."""
import hashlib
import json
import shutil
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def image_id(tag):
    return subprocess.check_output(["docker","image","inspect","--format","{{.Id}}",tag],text=True).strip()


def build(cache):
    lock = json.loads((HERE/"coq-interval.lock.json").read_bytes())
    if image_id(lock["base"]) != lock["base_id"]:
        raise ValueError("CoqInterval build would use a different base image")
    cache.mkdir(parents=True, exist_ok=True)

    def stage(pkg):
        name = Path(pkg["file"]).name
        path = cache/name
        if not path.is_file():
            download = path.with_suffix(".download")
            with urlopen(lock["repository"] + pkg["file"],timeout=120) as response, download.open("wb") as f:
                shutil.copyfileobj(response,f)
            if digest(download) != pkg["sha256"]:
                raise ValueError(f"checksum mismatch: {name}")
            download.replace(path)
        if digest(path) != pkg["sha256"]:
            raise ValueError(f"cached package checksum mismatch: {name}")
        return path

    with ThreadPoolExecutor(max_workers=8) as pool:
        packages = list(pool.map(stage,lock["packages"]))
    with TemporaryDirectory(prefix="veriplanner-coq-interval-") as temp:
        context=Path(temp)
        (context/"packages").mkdir()
        for path in packages:
            shutil.copyfile(path,context/"packages"/path.name)
        shutil.copyfile(HERE/"Dockerfile.coq-interval",context/"Dockerfile")
        subprocess.run(["docker","build","--network","none","--pull=false","--build-arg",
                        f"BASE={lock['base']}","-t",lock["tag"],str(context)],check=True)
    if image_id(lock["base"]) != lock["base_id"]:
        raise ValueError("base image changed during CoqInterval build")
    result = image_id(lock["tag"])
    if result != lock["image_id"]:
        raise ValueError(f"new image {result} differs from the reviewed lock; inspect before updating")
    print(f"{lock['tag']} {result}")


if __name__ == "__main__":
    import argparse
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--cache",type=Path,default=HERE.parent/".tmp/coqinterval-packages/debs")
    build(cli.parse_args().cache)
