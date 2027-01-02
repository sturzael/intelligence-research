"""Generate labelled data. No learner imports the puzzle interpreter."""
from collections import defaultdict
from itertools import product

ALPHABET = "LRX"


def words(limit):
    for length in range(limit + 1):
        for letters in product(ALPHABET, repeat=length):
            yield "".join(letters)


def play(word, size, gap):
    if not 1 <= gap < size:
        raise ValueError("swap outside the list")
    ring = list(range(size))
    for letter in word:
        if letter == "L":
            ring = ring[1:] + ring[:1]
        elif letter == "R":
            ring = ring[-1:] + ring[:-1]
        elif letter == "X":
            ring[0], ring[gap] = ring[gap], ring[0]
        else:
            raise ValueError(letter)
    return bytes(ring)


def groups(gap, d, n):
    cells = defaultdict(list)
    for word in words(d):
        cells[play(word, n, gap)].append(word)
    return list(cells.values())


def training(gap):
    # Only supply partition membership. The order is the order of first
    # occurrence in shortlex, independent of numerical output values.
    data = []
    for cell in groups(gap, 3, 4):
        labels = defaultdict(list)
        for word in cell:
            labels[play(word, 5, gap)].append(word)
        data.append(list(labels.values()))
    return data
