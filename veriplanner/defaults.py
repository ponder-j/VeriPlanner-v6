"""Ordered public defaults shared by verification requests and the workbench."""

# Order affects plan fingerprints and breaks ties between equally ranked routes.
# Registration alone must not expose a plugin or a special-purpose backend here.
DEFAULT_TOOLS = (
    "z3",
    "lean4-bv",
    "esbmc-bitwuzla",
    "framac-wp",
    "gappa",
    "lean4-real",
    "coq-interval",
    "esbmc-z3",
    "cbmc",
)
DEFAULT_RULES = ("direct", "seq", "while", "partition", "domain")
