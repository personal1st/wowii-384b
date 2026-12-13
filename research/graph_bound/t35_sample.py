"""Exact arithmetic for the 33- and 35-count proofs, assuming the two-centre lemma."""

from fractions import Fraction
from itertools import combinations_with_replacement
from typing import NamedTuple

from t41_sample import least_degree
from t43_sample import choose, first, one_fixed


DEGREES = range(2, 19)
SCALE = 10**6


class Certificate(NamedTuple):
    lo: int  # hundredths
    hi: int  # zero for an infinite upper endpoint
    beta: int  # millionths, as are the following vectors for degrees 2..18
    a: tuple[int, ...]
    b: tuple[int, ...]
    anchor: tuple[int, ...]


CERTIFICATES = (
    Certificate(0, 15, 355770,
                (7356, 8893, 8375, 7026, 3936, 1270, -1801, -6888, -8428, -3899, -1650, -2315, 151, 27, -387, -321, -86),
                (0, 0, 0, 43, 418, 577, 763, 1174, 1097, 495, 203, 224, 0, 0, 28, 20, 0),
                (0, 0, 0, 0, 0, 0, 0, 0, 2405, 21560, 33375, 31656, 47546, 47658, 44806, 45281, 46695)),
    Certificate(15, 0, 0,
                (6768, 8418, 8301, 6854, 4101, 1069, -1647, -5196, 502, 559, 507, 145, -11, -75, -95, -96, -91),
                (0, 0, 0, 95, 404, 626, 729, 945, 116, 42, 0, 0, 0, 0, 0, 0, 0),
                (0, 0, 0, 0, 0, 0, 0, 4406, 30393, 38149, 42135, 42232, 42438, 42602, 42723, 42812, 42880)),
    Certificate(0, 0, 0,
                (6462, 7233, 6693, 5205, 2970, 848, -1422, -5720, -4756, -3367, -2047, -1069, -107, -198, -283, -225, -221),
                (0, 0, 0, 135, 346, 472, 587, 944, 663, 385, 213, 100, 0, 0, 0, 0, 0),
                (0, 0, 0, 0, 0, 0, 0, 0, 10082, 17920, 26780, 34035, 41033, 40144, 39740, 40235, 40418)),
    Certificate(0, 0, 0,
                (6619, 7673, 7057, 6113, 3658, 1184, -1283, -5337, -5792, -4027, -2338, -1918, -129, -120, -108, -315, -202),
                (0, 0, 0, 0, 288, 476, 622, 943, 790, 482, 240, 175, 0, 0, 0, 0, 0),
                (0, 0, 0, 0, 0, 0, 0, 0, 5850, 16079, 24998, 29464, 41119, 43002, 43996, 40673, 42437)),
)


def improved(rank):
    d = least_degree(rank)
    return d + int(d >= 5 and rank >= choose(d, 2) - d + 4)


def ranks(t, n):
    return [*range(1, t), *([1] * (n - t + 1))]


def worst_sum(labels, value):
    # All but at most one representative obey the improved lower bound.
    full = [value(r, improved(r)) for r in labels]
    losses = [v - value(r, least_degree(r)) for r, v in zip(labels, full)]
    if min(losses) < 0:
        raise ArithmeticError("inconsistent effect of raising a minimum degree")
    return sum(full) - max(losses)


def large(t):
    pool, drawn = 38, (23 if t == 33 else 24)
    return worst_sum(ranks(t, pool), lambda r, d: first(pool, drawn, d))


def high(t, n):
    drawn = n - 11 - (n - 32) // 3
    return high_bound(t, n, drawn, improved, worst_sum)


def high_bound(t, n, drawn, degree, lower_sum):
    pool = n - 1
    labels = ranks(t, n)
    base = lambda d: first(pool, drawn, d)
    gain = lambda d: one_fixed(pool, drawn, d) - base(d)
    if any(not gain(least_degree(r)) >= gain(degree(r)) >= 0 for r in labels):
        raise ArithmeticError("invalid monotonicity for these gains")
    total = lower_sum(labels, lambda r, d: base(d))
    removed = max(base(degree(r)) for r in labels)
    return total - removed + sum(sorted(gain(degree(r)) for r in labels)[:19])


def low(t, n, cert):
    m = 21 if n == 32 else n - 12
    return low_bound(t, n, m, cert, worst_sum)


def low_bound(t, n, m, cert, lower_sum):
    if cert.hi == 0 and cert.beta:
        raise ArithmeticError("nonzero multiplier on absent upper bound")
    if min(cert.beta, *cert.b, *cert.anchor) < 0:
        raise ArithmeticError("a multiplier needs to be nonnegative")
    a = dict(zip(DEGREES, cert.a, strict=True))
    b = dict(zip(DEGREES, cert.b, strict=True))
    anchor = dict(zip(DEGREES, cert.anchor, strict=True))
    labels = ranks(t, n)
    threshold = (t - 1) // 2
    base = {d: first(n - 1, m, d) for d in DEGREES}
    gain = {d: one_fixed(n - 1, m, d) - base[d] for d in DEGREES}
    baseline = lower_sum(labels, lambda r, d: base[d])
    denominator = choose(n, m)
    checked = 0
    for d, e in combinations_with_replacement(DEGREES, 2):
        extra = anchor[d] * gain[e] + anchor[e] * gain[d]
        for c in range(1, d):
            union = d + e - c
            p1 = Fraction(choose(n - union, m - union + 1), denominator)
            p2 = Fraction(choose(n - union, m - union + 2), denominator)
            private = (d - 1 - c) * (e - 1 - c)
            edge = p1 + p2 * private * (Fraction(1, d - 1) + Fraction(1, e - 1)) / 2
            if a[d] + a[e] + c * (b[d] + b[e]) > SCALE * edge + extra:
                raise ArithmeticError(("edge inequality", t, n, cert.lo, d, e, c))
            checked += 1
    lower = Fraction(cert.lo, 100)
    upper = Fraction(cert.hi, 100)
    vertex = {d: SCALE * first(n, m, d) + d * a[d] + cert.beta * base[d]
              + anchor[d] * (baseline + lower - threshold - base[d]) for d in DEGREES}

    def value(r, minimum):
        return min(vertex[d] + 2 * r * b[d] for d in DEGREES if d >= minimum)

    total = lower_sum(labels, value) - cert.beta * (baseline + upper)
    return total / SCALE, checked


def run():
    cases = []
    edges = 0
    for t in (33, 35):
        cases.append((t, "pool of 38", large(t)))
        for n in range(t - 1, 38):
            cases.append((t, f"n={n}, degree >= 19", high(t, n)))
            certs = CERTIFICATES[:2] if n == 32 else [CERTIFICATES[2 if t == 33 else 3]]
            last = 0
            for cert in certs:
                if cert.lo != last or (cert.hi and cert.hi <= cert.lo):
                    raise ArithmeticError("interval gap or order")
                last = cert.hi
                bound, checked = low(t, n, cert)
                cases.append((t, f"n={n}, degree <= 18, 100U from {cert.lo} to {cert.hi or 'inf'}", bound))
                edges += checked
            if last:
                raise ArithmeticError("missing final interval")
    for t, label, bound in cases:
        margin = bound - (t - 1) // 2
        if margin <= 0:
            raise ArithmeticError((t, label, margin))
        print(f"t={t}, {label}: margin = {margin} ({float(margin):.9f})")
    print(f"{edges} edge inequalities and {len(cases)} strict margins checked")


if __name__ == "__main__":
    run()
