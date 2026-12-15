"""Public, proof-free translation for any backend in the active catalog."""


def translate(goal, tool, **options):
    from veriplanner.extensions import current_catalog

    return current_catalog().translate(goal, tool, **options)
