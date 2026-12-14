"""Validation shared by the input reader, checker and replay command."""


def require(condition: bool, detail: object) -> None:  # noqa: FBT001 - predicate
    """Reject inconsistent data even when Python optimizations are enabled."""
    if not condition:
        raise ValueError(detail)
