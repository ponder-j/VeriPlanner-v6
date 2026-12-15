"""Check that loop annotations preserve the original executable source."""

import re
from difflib import SequenceMatcher

_LOOP = re.compile(rb"[ \t]*(while|for|do)\b")
_PAREN = re.compile(rb"\s*\(")
_SPLICE = re.compile(rb"(?:\\|\?\?/)[ \t]*\r?\n")
_COMMENT = re.compile(rb'/\*@([^*/]*(?:(?:/(?![*/])|\*(?!/))[^*/]*)*)\*/', re.S)
_FORBIDDEN = re.compile(rb"\b(?:admit\w*|axiom\w*|lemma|ghost|ensures|requires|assumes?|"
                        rb"behavior|assert|check|pragma|terminates|decreases|allocates|frees)\b", re.I)
_CLAUSE = re.compile(rb"\s*loop\s+(?:invariant|assigns|variant)\s+")
_BINDER = re.compile(rb"\\(?:forall|exists)\s+integer\s+[a-zA-Z_]\w*\s*;")
_LABEL = re.compile(rb"(?<=\w)\{\s*(?:Pre|Here|LoopEntry|LoopCurrent)\s*\}")
_LEXEMES = re.compile(rb'/\*[\s\S]*?(?:\*/|\Z)|//[^\n]*|"(?:\\.|[^"\\])*"|'
                      rb"'(?:\\.|[^'\\])*'")


def _check_loop_comment(comment):
    body = _LABEL.sub(b"", comment[1].strip())
    if (not body or _FORBIDDEN.search(body) or
            re.search(rb"[^a-zA-Z0-9_\\\s.,:;()\[\]+*/%<>=!&|?-]|\\(?![a-zA-Z])|\?\?", body)):
        raise ValueError("invalid token or proof directive in loop annotation")
    clauses = _BINDER.sub(b"bound_integer ", body).split(b";")
    if clauses.pop().strip() or not clauses:
        raise ValueError("unterminated loop clause")
    for clause in clauses:
        head = _CLAUSE.match(clause)
        if not head or not clause[head.end():].strip():
            raise ValueError("expected loop invariant, assigns or variant")


def verify_annotation_safety(raw_bytes: bytes, annotated_bytes: bytes, *, loop_offsets=None) -> bool:
    """Accept only loop clauses inserted at source loop anchors.

    Byte offsets supplied by the C AST also support loops on shared lines.
    Each insertion must preserve the surrounding source byte for byte.
    """
    if loop_offsets is not None:
        if _SPLICE.search(raw_bytes) or _SPLICE.search(annotated_bytes):
            raise ValueError("loop annotations require unspliced source")
        masked = _LEXEMES.sub(lambda m: b" " * len(m[0]), raw_bytes)
        raw_pos = annotated_pos = 0
        for offset in sorted(set(loop_offsets)):
            anchor = _LOOP.match(masked, offset)
            if (not anchor or offset and raw_bytes[offset-1:offset] == b"\\" or
                    anchor[1] != b"do" and not _PAREN.match(masked, anchor.end())):
                raise ValueError("expected a loop header at the annotation offset")
            unchanged = raw_bytes[raw_pos:offset]
            if not annotated_bytes.startswith(unchanged, annotated_pos):
                raise ValueError("loop annotation edited the source")
            raw_pos, annotated_pos = offset, annotated_pos + len(unchanged)
            if comment := _COMMENT.match(annotated_bytes, annotated_pos):
                _check_loop_comment(comment)
                if annotated_bytes[comment.end():comment.end()+1] != b"\n":
                    raise ValueError("expected a newline after the loop annotation")
                annotated_pos = comment.end() + 1
        if raw_bytes[raw_pos:] != annotated_bytes[annotated_pos:]:
            raise ValueError("loop annotation edited the source")
        return True

    before = raw_bytes.splitlines(keepends=True)
    after = annotated_bytes.splitlines(keepends=True)
    # Translation-phase splicing precedes C comment recognition. Mask comments
    # on the spliced view so even a loop-looking line inside a comment is rejected.
    spliced = _SPLICE.sub(b"", raw_bytes)
    masked = _LEXEMES.sub(lambda m: re.sub(rb"[^\n]", b" ", m[0]), spliced)
    for op, first, _, start, stop in SequenceMatcher(None, before, after, autojunk=False).get_opcodes():
        if op == "equal":
            continue
        if op != "insert" or first >= len(before) or not (anchor := _LOOP.match(before[first])):
            raise ValueError("only complete loop annotation lines may be inserted")
        prefix = b"".join(before[:first])
        offset = len(_SPLICE.sub(b"", prefix))
        if re.search(rb"(?:\\|\?\?/)[ \t]*\r?\n\Z", prefix) or not masked.startswith(anchor[0], offset):
            raise ValueError("loop anchor lies in a comment or continued line")
        if anchor[1] != b"do" and not _PAREN.match(masked, offset + anchor.end()):
            raise ValueError("expected a loop header")
        block = b"".join(after[start:stop]).strip()
        while block:
            comment = _COMMENT.match(block)
            if not comment:
                raise ValueError("expected a standalone ACSL loop annotation")
            _check_loop_comment(comment)
            block = block[comment.end():].strip()
    return True
