"""One-pass opposite-swap tag. See proofs/Online.lean for the formal definitions."""
import argparse
from collections.abc import Iterable
import json

# Small.missingAt. The three final positions determine an unused colour.
MISSING = (0,4,4,2, 0,1,0,3, 0,0,1,0, 2,2,2,2,
           2,2,3,2, 0,2,3,2, 0,0,2,2, 1,2,2,2)


def _scan(g: int, word: Iterable[str], ring: dict | None):
    if type(g) is not int or g < 3:
        raise ValueError("The gap must be an integer of at least three")
    a = 0
    sites = []
    cap = 6 if g < 5 else 2
    labels = [1, 2, 3] if g == 4 else []
    n = 2*g
    for count, op in enumerate(word, 1):
        if count > g+2:
            raise ValueError(f"Each program may have at most {g+2} moves")
        if op in ("L", "R"):
            turn = 1 if op == "L" else -1
            a += turn
            if labels:
                labels = [(x-turn) % n for x in labels]
        elif op == "X":
            if sites is not None:
                if len(sites) == cap:
                    sites = None
                else:
                    sites.append(a)
            if labels:
                labels = [g if x == 0 else 0 if x == g else x for x in labels]
            if ring is not None:
                i, j = a % n, (a+g) % n
                ring[i], ring[j] = ring.get(j,j), ring.get(i,i)
        else:
            raise ValueError("Expected single moves L, R or X")
    if g >= 5:
        flag = sum(2*i-a >= g or 2*i-a < -g for i in sites or ()) % 2
        code = 2*(a < 0) + (flag ^ (a == 0))
    else:
        code = 2*((a >= 2) + (a >= -1)) + sum(2*i > a for i in sites) % 2
        if g == 4 and code == 5:
            x, y, z = labels
            code = MISSING[4*x + 2*(y >= 4) + (z >= 4)]
    return code, a % n


def tag(g: int, word: Iterable[str]) -> int:
    """For use alongside an existing starting-order measurement."""
    return _scan(g, word, None)[0]


def compare(g: int, p: Iterable[str], q: Iterable[str]) -> dict:
    """Also compute the starting orders, storing only positions ever swapped."""
    left, right = {}, {}
    first, a = _scan(g, p, left)
    second, b = _scan(g, q, right)
    n = 2*g
    # At unlisted output positions the label is the position plus the drift.
    changed = {(i-a) % n for i in left} | {(j-b) % n for j in right}
    same = (a == b or len(changed) == n) and all(
        left.get((x+a) % n, (x+a) % n) == right.get((x+b) % n, (x+b) % n)
        for x in changed)
    return dict(starting_tiles=n, same_at_start=same, tags=[first, second],
                agree_on_every_larger_ring=(first == second) if same else None)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("gap", type=int)
    parser.add_argument("first", help="Program in L, R, X")
    parser.add_argument("second", help="Program in L, R, X")
    args = parser.parse_args()
    try:
        print(json.dumps(compare(args.gap, args.first, args.second)))
    except ValueError as error:
        parser.error(str(error))
