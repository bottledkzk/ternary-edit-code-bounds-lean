"""Count ordered long-word codes by inclusion–exclusion on index equalities.

This direct implementation of the paper's finite formula is intended for
small parameters. It never generates alphabet words or computes edit distances.
"""
from argparse import ArgumentParser
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product


@lru_cache(maxsize=None)
def forbidden_anchors(left, right, d):
    """Minimal increasing sets of equal positions that force distance < d."""
    events = []
    for size in range(1, min(left, right)+1):
        for xs in combinations(range(left), size):
            for ys in combinations(range(right), size):
                gaps = zip(zip((-1,)+xs, xs+(left,)), zip((-1,)+ys, ys+(right,)))
                cost = sum(max(i1-i0-1, j1-j0-1) for (i0,i1),(j0,j1) in gaps)
                if cost < d:
                    event = frozenset(zip(xs, ys))
                    if not any(earlier <= event for earlier in events):
                        events.append(event)
    return events


def merge_positions(partition, event):
    # A component is named by its least vertex, so keys do not depend on union order.
    labels = list(partition)
    for x, y in event:
        a, b = sorted((labels[x], labels[y]))
        if a != b:
            labels = [a if z == b else z for z in labels]
    return tuple(labels)


def count_lengths(lengths, d):
    offsets = [0]
    for length in lengths:
        offsets.append(offsets[-1]+length)
    coefficients = {tuple(range(offsets[-1])): 1}
    for i, j in combinations(range(len(lengths)), 2):
        for anchors in forbidden_anchors(lengths[i], lengths[j], d):
            event = [(offsets[i]+x, offsets[j]+y) for x, y in anchors]
            new = defaultdict(int, coefficients)
            for partition, coefficient in coefficients.items():
                new[merge_positions(partition, event)] -= coefficient
            coefficients = {p: c for p, c in new.items() if c}
    return sum(c * 3**len(set(p)) for p, c in coefficients.items())


def ordered_count(n, d, m):
    if not 1 <= d <= n or m < 0:
        raise ValueError("require 1 <= d <= n and m >= 0")
    return sum(count_lengths(lengths, d) for lengths in product(range(d, n+1), repeat=m))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("n", "d", "m"):
        parser.add_argument(name, type=int)
    args = parser.parse_args()
    try:
        print(ordered_count(args.n, args.d, args.m))
    except ValueError as error:
        parser.error(str(error))
