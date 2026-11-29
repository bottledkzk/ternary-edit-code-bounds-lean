"""Exact ternary edit-code decision by simultaneous one-letter extensions.

python frontier.py                 # reproduce the boundary cases
python frontier.py 10 8            # compute the optimal size including the empty word
python frontier.py 10 8 6          # can six words of lengths 8..10 coexist?
The empty word is added separately to the long-word optimum.
"""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, islice, permutations, product
from math import comb


ALPHABET = "012"
RENAMINGS = [str.maketrans(ALPHABET, "".join(p)) for p in permutations(ALPHABET)]
# Entries start at d=1. Each row continues with 4 indefinitely.
DIAGONALS = {1: (13, 10, 8, 6, 5), 2: (40, 31, 17, 14, 9, 8, 7, 6, 5, 5)}


@lru_cache(maxsize=200_000)
def distance(x, y):
    """Wagner–Fischer on single characters, with unit costs for all three edits."""
    row = list(range(len(y) + 1))
    for i, a in enumerate(x, 1):
        diagonal, row[0] = row[0], i
        for j, b in enumerate(y, 1):
            old = row[j]
            row[j] = min(old + 1, row[j-1] + 1, diagonal + (a != b))
            diagonal = old
    return row[-1]


def agreements(m):
    a, b = divmod(m, 3)
    return 3 * comb(a, 2) + a * b


def distance_two_long_count(n):
    return sum(3**(k-1) for k in range(n, 1, -2))


def find_long_code(n, d, m, *, layers=None):
    """Return m long words or None. Initial words may repeat, final words cannot."""
    if not 1 <= d <= n or m < 0:
        raise ValueError("require 1 <= d <= n and m >= 0")
    if m <= 3:
        return tuple(c*n for c in ALPHABET[:m])
    r = n-d
    # Puncturing d-1 columns injects long words into the nonempty words of length <= r+1.
    if m > (3**(r+2)-3)//2 or d*agreements(m) > r*comb(m, 2):
        return None
    if d == 1:
        words = ("".join(s) for k in range(1, n+1) for s in product(ALPHABET, repeat=k))
        return tuple(islice(words, m))
    if d == 2:
        if m > distance_two_long_count(n):
            return None
        words = ("".join(s) + str(-sum(map(int, s)) % 3)
                 for k in range(n, 1, -2) for s in product(ALPHABET, repeat=k-1))
        return tuple(islice(words, m))
    pairs = tuple(combinations(range(m), 2))
    by_row = [[(i, p) for p, (i, j) in enumerate(pairs) if j == row] for row in range(m)]
    subset_tests = []
    for k in range(4, m):
        for subset in combinations(range(m), k):
            edges = [p for p, (i, j) in enumerate(pairs) if i in subset and j in subset]
            subset_tests.append((edges, agreements(k)))

    def visit(words, budgets, t):
        remaining = d-t
        if sum(budgets) < remaining*agreements(m):
            return None
        if any(sum(budgets[p] for p in edges) < remaining*cost for edges, cost in subset_tests):
            return None
        if layers is not None:
            layers[t] += 1
        if not remaining:
            return words

        # If a pair previously had distance t+b, the largest possible new
        # distance is t+b+1. Precompute how much of b each choice consumes.
        choices = [[a+w for a in ALPHABET] for w in words]
        losses = []
        for p, (i, j) in enumerate(pairs):
            old = t + budgets[p]
            left = [distance(u, words[j]) for u in choices[i]]
            right = [distance(words[i], v) for v in choices[j]]
            losses.append([[old+1-min(old+(a != b), 1+left[a], 1+right[b])
                            for b in range(3)] for a in range(3)])

        selected = []
        new_budgets = list(budgets)

        def choose(row, room):
            if row == m:
                new_words = tuple(choices[i][a] for i, a in enumerate(selected))
                return visit(new_words, new_budgets, t+1)
            # Exchanging identical current words only permutes rows. Every
            # future extension remains available after that permutation.
            first = selected[-1] if row and words[row] == words[row-1] else 0
            for a in range(first, 3):
                spent = 0
                for i, p in by_row[row]:
                    loss = losses[p][selected[i]][a]
                    if loss > budgets[p]:
                        break
                    new_budgets[p] = budgets[p]-loss
                    spent += loss
                else:
                    if spent <= room:
                        selected.append(a)
                        result = choose(row+1, room-spent)
                        selected.pop()
                        if result is not None:
                            return result
            return None

        return choose(0, sum(budgets)-(remaining-1)*agreements(m))

    tails = sorted("".join(s) for k in range(r+1) for s in product(ALPHABET, repeat=k))
    for root in combinations_with_replacement(tails, m):
        budgets = [distance(root[i], root[j]) for i, j in pairs]
        if sum(budgets) < d * agreements(m):
            continue
        if any(tuple(sorted(w.translate(p) for w in root)) < root for p in RENAMINGS[1:]):
            continue
        result = visit(root, budgets, 0)
        if result is not None:
            return result
    return None


def capacity(n, d):
    if min(n, d) < 0:
        raise ValueError("n and d must be nonnegative")
    if d > n:
        return 1
    if d <= 1:
        return (3**(n+1)-1)//2
    if d == 2:
        return 1 + distance_two_long_count(n)
    r = n-d
    if d > 6*r:
        return 4
    if r in DIAGONALS:
        row = DIAGONALS[r]
        return row[d-1] if d <= len(row) else 4
    # Feasibility is hereditary. The first infeasible number of long words
    # equals the optimum including one short word.
    m = 4
    while find_long_code(n, d, m) is not None:
        m += 1
    return m


def verify_code(n, d, words):
    if not all(len(w) <= n and set(w) <= set(ALPHABET) for w in words):
        raise ValueError("invalid word")
    if max(map(len, words)) != n:
        raise ValueError("length n is not attained")
    return min(distance(u, v) for u, v in combinations(words, 2)) >= d


def verify():
    from positional_count import ordered_count

    for n, d in [(3, 2), (4, 3)]:
        words = ["".join(s) for k in range(d, n+1) for s in product(ALPHABET, repeat=k)]
        direct = 2*sum(distance(u, v) >= d for u, v in combinations(words, 2))
        if ordered_count(n, d, 2) != direct:
            raise AssertionError((n, d, "positional count"))
        print(f"({n},{d}) positional formula and direct count: {direct} ordered pairs", flush=True)
    witnesses = {
        (10, 8): ("", "0220122022", "0000001211", "1112222111", "1121000000", "2011111120"),
        (12, 10): ("", "2222002112", "000000000000", "001111111111", "110011222222"),
    }
    witnesses[11, 9] = tuple(w[1:] for w in witnesses[12, 10])
    for (n, d), code in witnesses.items():
        if not verify_code(n, d, code):
            raise AssertionError((n, d, code))
        print(f"({n},{d}) witness: {len(code)} words", flush=True)
    for n, d, m in [(7, 6, 4), (9, 7, 7), (10, 8, 6), (11, 9, 5), (13, 11, 4)]:
        layers = [0]*(d+1)
        if find_long_code(n, d, m, layers=layers) is not None:
            raise AssertionError((n, d, m))
        print(f"({n},{d}) excluded {m} long words, surviving tuples by layer {layers}", flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("parameters", nargs="*", type=int, metavar="N")
    args = parser.parse_args()
    if not args.parameters:
        verify()
    elif len(args.parameters) in (2, 3):
        try:
            if len(args.parameters) == 2:
                print(capacity(*args.parameters))
            else:
                code = find_long_code(*args.parameters)
                print("no such long-word code" if code is None else repr(code))
        except ValueError as error:
            parser.error(str(error))
    else:
        parser.error("supply n d, n d m, or no arguments for verification")
