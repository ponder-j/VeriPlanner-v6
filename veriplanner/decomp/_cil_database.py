"""Stage a compilation database entry with container-visible paths."""
import json
import re
import shlex
from pathlib import Path, PurePosixPath

from veriplanner.runtime.docker_runner import MountSpec


def stage_database(db, directory, mounts, path, input_path, *, extra_inputs=()):
    """Pin build commands to mounted inputs. Frama-C silently ignores a
    database entry whose absolute host filename differs from its Docker path.
    """
    data = (db / "compile_commands.json" if db.is_dir() else db).read_bytes()
    (directory / "compile_commands.original.json").write_bytes(data)
    db_dir = db if db.is_dir() else db.parent

    def host(s, relative):
        for m in mounts:
            posix = PurePosixPath(s)
            if posix.is_relative_to(m.container_path):
                return (Path(m.host_path) / posix.relative_to(m.container_path)).resolve()
        return (relative / s).resolve()

    def mounted(p):
        for m in mounts:
            if p.is_relative_to(m.host_path):
                return str(PurePosixPath(m.container_path) / p.relative_to(m.host_path).as_posix())
        dest = f"/db_path{len(mounts)}"
        mounts.append(MountSpec(p.resolve(strict=True), dest))
        return dest

    requested = {path:input_path, **dict(extra_inputs)}
    matches = {}
    for row in json.loads(data):
        cwd = host(row["directory"], db_dir)
        entry = host(row["file"], cwd)
        if entry in requested:
            matches.setdefault(entry, []).append((row, cwd))
        elif path is None and entry in (directory/"input.c", db_dir/"input.c"):
            matches.setdefault(None, []).append((row,cwd))
    normalized = []
    for source,target in requested.items():
        candidates = matches.get(source, ())
        if not candidates and source != path:
            continue   # An auxiliary file without a DB entry uses common flags.
        if len(candidates) != 1:
            raise ValueError(f"expected one compilation database entry for {target}, found {len(candidates)}")
        row,cwd = candidates[0]
        argv = row.get("arguments")
        if argv is None:
            # Map Windows drive paths before applying POSIX shell tokenization.
            command = re.sub(r'[A-Za-z]:\\[^"\s]*', lambda m: m[0].replace("\\", "/"), row["command"])
            argv = shlex.split(command)
        argv = list(argv)
        path_options = ("-isystem", "-iquote", "-idirafter", "-include", "-imacros", "-I")
        i = 0
        while i < len(argv):
            arg = argv[i]
            option = next((flag for flag in path_options if arg.startswith(flag)), None)
            if option:
                separate = arg == option
                i += separate
                if i == len(argv) or separate and not argv[i]:
                    raise ValueError(f"missing path after {option} in compilation database")
                operand = argv[i] if separate else arg[len(option):]
                local = host(operand, cwd)
                if local.exists():
                    argv[i] = ("" if separate else option) + mounted(local)
            i += 1
        normalized.append(dict(file=target,directory=mounted(cwd),arguments=argv))
    (directory / "compile_commands.json").write_bytes(json.dumps(normalized, indent=2).encode())
