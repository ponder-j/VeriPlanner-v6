"""Read-only musl source snapshots and the common C AST front end."""
from __future__ import annotations

import re
import shutil
import tempfile
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path

from pycparser import c_ast as C
from pycparser import c_generator

from veriplanner.frontend.clang_c import (
    parse_c_to_ast,
    parse_translation_unit,
    standalone_translation_unit,
)
from veriplanner.ir import sha256_bytes, sha256_file
from veriplanner.runtime.docker_runner import load_tools_config


def tools_config(path=None):
    return load_tools_config(path)


def workspace_output(path):
    root = Path(__file__).resolve().parents[2]
    path = Path(path).resolve()
    if not path.is_relative_to(root):
        raise ValueError(f"output must be inside {root}")
    return path


def generate_headers(root, include_dir, *, output_root=None):
    """Generate musl headers in the checkout or a caller-owned scratch directory."""
    root = Path(root).resolve()
    bits = Path(include_dir) / "bits"
    if output_root is None:
        bits = workspace_output(bits)
    else:
        bits = bits.resolve()
        if not bits.is_relative_to(Path(output_root).resolve()):
            raise ValueError(f"headers must be generated inside {output_root}")
    if bits.is_relative_to(root):
        raise ValueError("cannot generate headers in the source tree")
    arch = root / "arch/x86_64/bits"
    lines = []
    for template in (arch / "alltypes.h.in", root / "include/alltypes.h.in"):
        for line in template.read_text(encoding="utf-8").splitlines():
            match = re.fullmatch(r"TYPEDEF (.*) ([^ ]+);", line)
            if match:
                body, key = match.groups()
                declaration = f"typedef {body} {key};"
            elif match := re.fullmatch(r"(STRUCT|UNION)\s+(\w+) (.*);", line):
                kind, name, body = match.groups()
                key = f"{kind.lower()}_{name}"
                declaration = f"{kind.lower()} {name} {body};"
            else:
                lines.append(line)
                continue
            lines.extend((f"#if defined(__NEED_{key}) && !defined(__DEFINED_{key})",
                          declaration, f"#define __DEFINED_{key}", "#endif", ""))
    syscall = (arch / "syscall.h.in").read_text(encoding="utf-8")
    aliases = [s.replace("__NR_", "SYS_", 1) for s in syscall.splitlines() if "__NR_" in s]
    bits.mkdir(parents=True, exist_ok=True)
    (bits / "alltypes.h").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    (bits / "syscall.h").write_text(syscall + "\n".join(aliases) + "\n", encoding="utf-8", newline="\n")
    return bits.parent


def walk(node):
    if node is not None:
        yield node
        for _, child in node.children():
            yield from walk(child)


def render(node):
    return c_generator.CGenerator().visit(node)


@dataclass(frozen=True)
class Function:
    name: str
    ast: C.FuncDef
    path: str
    digest: str
    view: str
    contract: str
    typedefs: dict
    manifest: dict[str, str]

    @property
    def parameters(self):
        args = self.ast.decl.type.args
        return {p.name: C.PtrDecl(p.type.dim_quals, p.type.type) if isinstance(p.type, C.ArrayDecl) else p.type
                for p in (args.params if args else ()) if isinstance(p, C.Decl)}


_LEX = re.compile(r'''/\*[\s\S]*?\*/|//[^\n]*|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*' '''.rstrip())


def parse_functions(source, *, path="input.c", view="portable", include_paths=(), digest=None, root=None):
    """Parse a translation unit, retaining coordinates for contract attachment."""
    if view not in ("portable", "gnu"):
        raise ValueError(f"unknown C view {view}")
    if not include_paths and re.search(r"(?m)^\s*#\s*include\b", source):
        with musl_snapshot() as snapshot:
            paths = (Path(path).resolve().parent, *snapshot.include_paths)
            return parse_functions(source, path=path, view=view, include_paths=paths,
                                   digest=digest, root=snapshot.root)
    unit = (Path(root or ".") / path).resolve()
    flags = () if view == "gnu" else ("-U__GNUC__",)
    if include_paths:
        tu = parse_translation_unit(source, filename=unit, include_dirs=include_paths,
                                    extra_args=("-nostdinc", *flags))
    else:
        tu = standalone_translation_unit(
            source, filename=unit, extra_args=flags,
            defines=("weak_alias(old,new)=extern __typeof__(old) new",
                     "strong_alias(old,new)=extern __typeof__(old) new"))
    includes = {Path(inc.include.name).resolve() for inc in tu.get_includes()}
    tree = parse_c_to_ast(tu, header_types=True, opaque_asm=True)
    # Only record aliases that survived preprocessing in this translation unit.
    active = {n.name for n in tree.ext if isinstance(n, C.Decl)}
    stripped = _LEX.sub(lambda m: " " * len(m[0]), source)
    aliases = {new: old for old, new in re.findall(
        r"\b(?:weak_alias|strong_alias)\s*\(\s*(\w+)\s*,\s*(\w+)\s*\)", stripped) if new in active}
    aliases.update({new: old for old, new in re.findall(
        r"\bextern\s+__typeof_?_?\s*\(\s*(\w+)\s*\)\s*(\w+)\s*;", stripped) if new in active})
    typedefs = {n.name: n.type for n in tree.ext if isinstance(n, C.Typedef)}
    typedefs.update({f"{type(n).__name__.lower()} {n.name or n.coord}": n for n in walk(tree)
                     if isinstance(n, C.Enum) and n.values or isinstance(n, C.Union) and n.decls})
    comments = [m for m in _LEX.finditer(source) if m[0].startswith("/*@")]
    offsets = [0, *(m.end() for m in re.finditer("\n", source))]
    digest = digest or sha256_bytes(source.encode())
    manifest = {str(path): digest}
    for header in sorted(includes):
        key = header.as_posix()
        if root and header.is_relative_to(root):
            key = header.relative_to(root).as_posix()
        elif root and header.is_relative_to(Path(root).parent / "obj/include"):
            key = header.relative_to(Path(root).parent).as_posix()
        manifest[key] = sha256_file(header)
    result = []
    for node in tree.ext:
        if not isinstance(node, C.FuncDef) or Path(node.decl.coord.file).name != unit.name:
            continue
        # Include declarations starting on the same line as their contract.
        coord = node.decl.coord
        name = node.decl.name
        end = offsets[coord.line - 1] + coord.column - 1
        contract = ""
        for comment in reversed(comments):
            if comment.end() <= end:
                between = _LEX.sub(" ", source[comment.end():end])
                if not re.search(r"[;{}#]", between):
                    contract = comment[0][3:-2]
                break
        result.append(Function(name, node, str(path), digest, view, contract, typedefs, manifest))
    return result, aliases


@dataclass
class MuslSnapshot:
    sources: dict[str, bytes]
    include_paths: tuple[Path, ...]
    include_dir: Path
    root: Path

    def units(self, view="portable"):
        for path, data in sorted(self.sources.items()):
            yield parse_functions(data.decode("utf-8-sig"), path=path, view=view,
                                  include_paths=self.include_paths, digest=sha256_bytes(data), root=self.root)

    def function(self, name, view="portable"):
        # File names are only a search-order hint; internal entry names may differ.
        paths = sorted(self.sources, key=lambda p: (Path(p).stem != name, p))
        for path in paths:
            data = self.sources[path]
            if not re.search(rb"\b" + re.escape(name.encode()) + rb"\s*\(", data):
                continue
            functions, _ = parse_functions(data.decode("utf-8-sig"), path=path, view=view,
                                          include_paths=self.include_paths, digest=sha256_bytes(data), root=self.root)
            for function in functions:
                if function.name == name:
                    return function
        raise KeyError(name)


@contextmanager
def musl_snapshot(root=None, *, work_dir=None):
    root = Path(root or tools_config()["assets"]["musl"]["path"]).resolve(strict=True)
    base = workspace_output(work_dir) if work_dir is not None else Path(tempfile.gettempdir()).resolve()
    if base.is_relative_to(root):
        raise ValueError("snapshot output overlaps the read-only tree")
    base.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="musl-", dir=base) as tmp:
        snapshot = Path(tmp) / "source"
        for directory in ("arch/x86_64", "arch/generic", "src/include", "src/internal", "include",
                          "src/string/acsl"):
            for file in (root / directory).rglob("*"):
                if file.is_file() and file.suffix in (".h", ".in"):
                    dest = snapshot / file.relative_to(root)
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(file, dest)
        (snapshot / "tools").mkdir()
        shutil.copyfile(root / "tools/mkalltypes.sed", snapshot / "tools/mkalltypes.sed")
        include = generate_headers(snapshot, Path(tmp) / "obj/include", output_root=tmp)
        paths = (snapshot / "arch/x86_64", snapshot / "arch/generic", snapshot / "src/include",
                 snapshot / "src/internal", include, snapshot / "include")
        sources = {p.relative_to(root).as_posix(): p.read_bytes()
                   for p in (root / "src/string").glob("*.c")}
        if not sources:
            raise FileNotFoundError(root / "src/string/*.c")
        for path, data in sources.items():
            dest = snapshot / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
        yield MuslSnapshot(sources, paths, include, snapshot)
