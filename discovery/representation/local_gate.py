"""Exact future equality for bounded programs. See LocalGate.line_iff."""
from collections.abc import Iterable, Sequence

Gate = Sequence[tuple[int, int]]
Key = tuple[int, frozenset[tuple[int, int]]]


def line_key(g: int, word: Iterable[str], gate: Gate | None = None) -> Key:
    """Return signed displacement and the changed (label, position) pairs.

    For two programs at the SAME g and gate, equality of these keys is
    equivalent to equality on every ring larger than 2*g. This comparison
    is unconditional. To include the size 2*g, check it separately.

    Each X runs all swaps in the supplied order, counting as one move.
    """
    if type(g) is not int or g < 1:
        raise ValueError("Expected a positive integer gap")
    swaps = ((0, g),) if gate is None else tuple(gate)
    for i, j in swaps:
        if any(type(k) is not int or not 0 <= k <= g for k in (i, j)):
            raise ValueError("Each swap must be within the window from 0 to g")
    cursor = 0
    at = {}
    for length, op in enumerate(word, 1):
        if length > g+2:
            raise ValueError(f"Each program may have at most {g+2} moves")
        if op == "L":
            cursor += 1
        elif op == "R":
            cursor -= 1
        elif op == "X":
            for i, j in swaps:
                x, y = cursor+i, cursor+j
                at[x], at[y] = at.get(y, y), at.get(x, x)
        else:
            raise ValueError("Expected single moves L, R or X")
    return cursor, frozenset((label, pos) for pos, label in at.items() if pos != label)
