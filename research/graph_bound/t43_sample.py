"""Check the two-stage t=43 sampling proof using only exact rational arithmetic."""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb


# Entry d-2 gives the weight of one end of an edge, multiplied by 10000.
WEIGHTS = (19, 19, 19, 19, 17, 11, 6, 0, -5, -11, -14, -16, -18, -19, -19, -20, -20)


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def first(pool, drawn, degree):
    bad = choose(drawn-1, degree) + (pool-drawn)*choose(drawn-1, degree-1)
    return Fraction(drawn, pool) * (1 - Fraction(bad, choose(pool-1, degree)))


def one_fixed(pool, drawn, degree):
    bad = Fraction(choose(drawn-1, degree-1), choose(pool-1, degree-1))
    return Fraction(drawn, pool) * (1-bad)


def degrees(n):
    ranks = [*range(1, 43), *([1] * (n-42))]
    return [next(d for d in range(2, 11) if choose(d, 2) >= rank) for rank in ranks]


def anchor_bound(n):
    pool, drawn = n-1, n-15
    minimum = degrees(n)
    baseline = [first(pool, drawn, d) for d in minimum]
    gains = [one_fixed(pool, drawn, d)-base for d, base in zip(minimum, baseline)]
    if min(gains) < 0:
        raise ArithmeticError("fixing a neighbour lowered its success probability")
    # Any rank may belong to the anchor. Among all choices of 19 neighbours
    # take the smallest 19 gains left after removing this rank.
    return min(sum(baseline)-base+sum(sorted(gains[:j]+gains[j+1:])[:19])
               for j, base in enumerate(baseline))


def two_stage_bound(n):
    m = n-15
    weights = {d: Fraction(a, 10000) for d, a in enumerate(WEIGHTS, 2)}
    denom = choose(n, m)
    for d, e in combinations_with_replacement(weights, 2):
        for c in range(1, d):
            h = d+e-c
            p1 = Fraction(choose(n-h, m-h+1), denom)
            p2 = Fraction(choose(n-h, m-h+2), denom)
            private = (d-1-c)*(e-1-c)
            bonus = p1 + Fraction(private, 2)*(Fraction(1, d-1)+Fraction(1, e-1))*p2
            if weights[d]+weights[e] > bonus:
                raise ArithmeticError(("edge weight too large", n, d, e, c))
    return sum(min(first(n, m, d)+d*w for d, w in weights.items() if d >= d0)
               for d0 in degrees(n))


def run():
    large = sum(first(45, 28, d) for d in degrees(45))
    cases = [("45 selected representatives", large)]
    for n in (42, 43, 44):
        cases.append((f"{n} vertices, maximum degree at least 19", anchor_bound(n)))
        cases.append((f"{n} vertices, maximum degree at most 18", two_stage_bound(n)))
    for label, result in cases:
        if result <= 21:
            raise ArithmeticError((label, result))
        print(f"{label}: excess over 21 = {result-21} ({float(result-21):.9f})")


if __name__ == "__main__":
    run()
