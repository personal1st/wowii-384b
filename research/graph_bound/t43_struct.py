"""Exact sample counts for the three cases of the t = 43 theorem."""

from collections import Counter
from fractions import Fraction
from math import comb


def choose(n, r):
    return comb(n, r) if 0 <= r <= n else 0


def hits(n, retained, marked, count):
    """Number of retained sets hitting exactly 'count' of the marked points."""
    return choose(marked, count) * choose(n - marked, retained - count)


def success_count(clique, clique_kept, pool, pool_kept, degree):
    # The tested vertex belongs to the pool and is already assumed sampled.
    total = choose(clique, clique_kept) * choose(pool - 1, pool_kept)
    inside = range(max(0, degree - (pool - 1)), min(clique, degree) + 1)
    counts = []
    for c in inside:
        rest = degree - c
        bad = sum(hits(clique, clique_kept, c, i) * hits(pool - 1, pool_kept, rest, j)
                  for i, j in ((0, 0), (0, 1), (1, 0)))
        good = sum(hits(clique, clique_kept, c, i) * hits(pool - 1, pool_kept, rest, j)
                   for i in range(c + 1) for j in range(rest + 1) if i + j >= 2)
        if good + bad != total:
            raise ValueError("inconsistent count of retained witnesses")
        counts.append(good)
    return min(counts)


def bound(clique, clique_deleted, sample, anchor, improved, *, ranks=42):
    pool = ranks - clique
    caps = {i: next(d for d in range(2, 11) if comb(d, 2) >= i)
            for i in range(1, ranks + 1)}
    for i in improved:
        caps[i] += 1
    if anchor is not None:
        del caps[anchor]
    # Any pool drawn outside the clique has a sorted degree vector dominating
    # the smallest 'pool' lower bounds among the ranks other than the anchor.
    degrees = Counter(sorted(caps.values())[:pool])
    clique_kept, pool_kept = clique - clique_deleted, pool - sample
    total = choose(clique, clique_kept) * choose(pool, pool_kept)
    good = sum(number * success_count(clique, clique_kept, pool, pool_kept, d)
               for d, number in degrees.items())
    return clique_deleted + Fraction(good, total), degrees


if __name__ == "__main__":
    cases = [
        (5, 3, 24, 6, (), Fraction(21919557, 197914850)),
        (6, 4, 24, 10, (6,), Fraction(23899, 3851316)),
        (0, 0, 26, None, (6, 10), Fraction(8630, 752913)),
    ]
    for k, b, m, anchor, improved, margin in cases:
        value, degrees = bound(k, b, m, anchor, improved)
        if value - 21 != margin or margin <= 0:
            raise ValueError((k, value, margin))
        print(f"clique={k}, outside sampled={m}/{42-k}, "
              f"degree multiplicities={list(sorted(degrees.items()))}, E >= 21 + {margin}")
