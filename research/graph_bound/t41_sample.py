"""Exact checks for the two-stage proof for 40 distinct positive triangle counts."""

from fractions import Fraction
from itertools import combinations_with_replacement

from t43_sample import choose, first, one_fixed


# Integer edge-end weights indexed by degree minus two, for degrees 2 through 19.
# For n vertices the common multiplier for both rows is (n-34)/600000.
DEGREE_WEIGHT = (200, 200, 200, 200, 200, 162, 46, -149, -116,
                 -130, -162, -181, -192, -197, -199, -200, -201, -201)
TRIANGLE_WEIGHT = (0, 0, 0, 0, 0, 6, 21, 43, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0)


def ranks(n):
    return [*range(1, 41), *([1] * (n - 40))]


def least_degree(rank):
    return next(d for d in range(2, 11) if choose(d, 2) >= rank)


def anchor_bound(pool, drawn, neighbours, rank_list):
    degrees = [least_degree(rank) for rank in rank_list]
    baseline = [first(pool, drawn, d) for d in degrees]
    gains = [one_fixed(pool, drawn, d) - b for d, b in zip(degrees, baseline)]
    if min(gains) < 0:
        raise ArithmeticError("fixing a neighbour decreased the lower bound")
    # The anchor may be any vertex. Use the smallest remaining gains for
    # the specified number of its neighbours in every possible case.
    return min(sum(baseline) - b + sum(sorted(gains[:i] + gains[i+1:])[:neighbours])
               for i, b in enumerate(baseline))


def fixed_vertex(n):
    return anchor_bound(n-1, n-14, 20, ranks(n))


def small_degrees(n):
    return two_rounds(n, n-14, ranks(n), Fraction(n-34, 600000), DEGREE_WEIGHT, TRIANGLE_WEIGHT)


def two_rounds(n, drawn, rank_list, scale, degree_weights, triangle_weights):
    degrees = range(2, 2 + len(degree_weights))
    a = dict(zip(degrees, (scale * w for w in degree_weights), strict=True))
    b = dict(zip(degrees, (scale * w for w in triangle_weights), strict=True))
    if min(b.values()) < 0:
        raise ArithmeticError("a negative triangle weight invalidates the rank bound")
    denominator = choose(n, drawn)
    checked = 0
    for d, e in combinations_with_replacement(degrees, 2):
        for c in range(1, d):
            size = d + e - c
            p1 = Fraction(choose(n - size, drawn - size + 1), denominator)
            p2 = Fraction(choose(n - size, drawn - size + 2), denominator)
            private_pairs = (d - 1 - c) * (e - 1 - c)
            both_directions = Fraction(1, d - 1) + Fraction(1, e - 1)
            bonus = p1 + p2 * private_pairs * both_directions / 2
            if a[d] + a[e] + c * (b[d] + b[e]) > bonus:
                raise ArithmeticError(("insufficient edge contribution", n, d, e, c))
            checked += 1
    result = sum(min(first(n, drawn, d) + d * a[d] + 2 * rank * b[d]
                     for d in degrees if choose(d, 2) >= rank)
                 for rank in rank_list)
    return result, checked


def run():
    large = sum(first(45, 28, least_degree(r)) for r in ranks(45))
    cases = [("45 selected vertices", large)]
    for n in range(40, 45):
        low, checks = small_degrees(n)
        cases.append((f"n={n}, maximum degree <= 19 ({checks} edge checks)", low))
        cases.append((f"n={n}, maximum degree >= 20", fixed_vertex(n)))
    for label, value in cases:
        excess = value - 20
        if excess <= 0:
            raise ArithmeticError((label, excess))
        print(f"{label}: E >= 20 + {excess} ({float(excess):.9f} above 20)")


if __name__ == "__main__":
    run()
