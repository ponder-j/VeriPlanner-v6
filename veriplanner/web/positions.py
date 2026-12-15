"""Read-only source coordinates for external workbench hints."""

from bisect import bisect_left

from pycparser import c_ast as C

from veriplanner.frontend.clang_c import ClangParseError
from veriplanner.support._c_source import annotation, parse_units, value_type


def positions(source: str, function: str | None = None) -> dict:
    """Return one-based statement indices and lines, and [start, end) JS offsets.

    The viewer normalizes line endings to LF. This projection never rewrites
    the verifier input. Positions describe syntactic attachment points only;
    the kernel still checks whether a proposed rule is admissible.
    """
    text = source.replace("\r\n", "\n").replace("\r", "\n")
    try:
        units = [u for u in parse_units(text) if function is None or u.function.name == function]
    except ClangParseError as exc:
        raise ValueError("cannot locate statements in invalid C") from exc
    if len(units) != 1:
        raise ValueError("expected one matching function")
    (unit,) = units
    # Python counts Unicode code points, whereas JS slice counts UTF-16 units.
    astral = [i for i, char in enumerate(text) if ord(char) > 0xFFFF]

    def js_offset(offset):
        return offset + bisect_left(astral, offset)

    # As in tactic_seq, multiple declarators at one offset count as one
    # statement. Tokens exclude comments, including any attached annotations.
    top = dict(unit.statements)
    cursor = unit.by_offset[unit.opening] + 1
    statements = []
    for index, node in enumerate(top.values(), 1):
        after = unit.end_statement(cursor)
        start = unit.tokens[cursor].start()
        end = unit.tokens[after - 1].end()
        # The JSON model can target a complete while as the root or as the
        # entire prefix of a cut. Its control header must be detachable.
        loop = index == 1 and isinstance(node, C.While)
        if loop:
            body = unit.tokens[unit.pairs[cursor + 1] + 1].start()
            loop = not any(annotation(m) and unit.opening < m.start() < body for m in unit.comments)
        statements.append(
            {
                "index": index,
                "line": unit.line(start),
                "end_line": unit.line(end - 1),
                "start": js_offset(start),
                "end": js_offset(end),
                "can_cut": index < len(top),
                "can_invariant": loop,
            }
        )
        cursor = after

    fn = unit.function
    return {
        "function": fn.name,
        "body_start": js_offset(unit.opening + 1),
        "opening_line": unit.line(unit.opening),
        "return_type": value_type(fn.ast.decl.type.type, fn.typedefs),
        "statements": statements,
    }
