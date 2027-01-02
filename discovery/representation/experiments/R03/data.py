"""R03 observation interface. The fitting module has no simulator access."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from lab.observations import groups, play  # noqa: E402


def registers(word):
    a = b = 0
    for token in word:
        if token == "X":
            b = -b
        else:
            delta = 1 if token == "L" else -1
            a += delta
            b -= delta
    return a, b


def tasks(g):
    """Yield a cell at the initial size with its complete future labels."""
    for cell in groups(g, g+1, 2*g):
        labels = {}
        readings = []
        for w in cell:
            trace = tuple(play(w, size, g) for size in range(2*g+1, 3*g+3))
            label = labels.setdefault(trace, len(labels))
            readings.append((w, (*registers(w), g), label))
        yield readings


def volume(g):
    # One simulation from scratch per word and size, including the empty word.
    count = sum(3**k for k in range(g+2))
    moves = sum(k * 3**k for k in range(g+2))
    return dict(g=g, words=count, first_size=2*g, last_size=3*g+2,
                observations=count*(g+3), moves=moves*(g+3))
