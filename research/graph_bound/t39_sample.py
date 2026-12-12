"""Verify the t=39 certificate using rational arithmetic and finite sums."""

from fractions import Fraction
from itertools import combinations_with_replacement

from t41_sample import anchor_bound, least_degree
from t43_sample import choose, first, one_fixed


# All weights below have denominator SCALE. Degrees run from 2 to 20.
SCALE = 100000
ANCHOR_WEIGHT = Fraction(4200, SCALE)
DEGREE_WEIGHT = (712, 905, 852, 734, 408, 151, -182, -598, -914, 33,
                 -5, -51, -74, -81, -65, -80, -77, -73, -70)
TRIANGLE_WEIGHT = (0, 0, 0, 0, 34, 47, 71, 87, 117, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0)


def ranks(n):
    return [*range(1, 39), *([1] * (n - 38))]


def fixed_high_vertex(n):
    return anchor_bound(n-1, n-14, 21, ranks(n))


def small_degrees(n):
    drawn = n - 13 - (n - 37) // 3
    fixed_drawn = n - 14 - (n - 38) // 3
    degrees = range(2, 21)
    a = dict(zip(degrees, (Fraction(w, SCALE) for w in DEGREE_WEIGHT), strict=True))
    b = dict(zip(degrees, (Fraction(w, SCALE) for w in TRIANGLE_WEIGHT), strict=True))
    base = {d: first(n - 1, fixed_drawn, d) for d in degrees}
    gain = {d: one_fixed(n - 1, fixed_drawn, d) - base[d] for d in degrees}
    baseline = sum(base[least_degree(r)] for r in ranks(n))
    if min(b.values()) < 0 or ANCHOR_WEIGHT < 0:
        raise ArithmeticError("invalid multiplier")
    denominator = choose(n, drawn)
    checks = 0
    for d, e in combinations_with_replacement(degrees, 2):
        anchors = ANCHOR_WEIGHT * ((d >= 11) * gain[e] + (e >= 11) * gain[d])
        for c in range(1, d):
            union = d + e - c
            p1 = Fraction(choose(n - union, drawn - union + 1), denominator)
            p2 = Fraction(choose(n - union, drawn - union + 2), denominator)
            pairs = (d - 1 - c) * (e - 1 - c)
            directions = Fraction(1, d - 1) + Fraction(1, e - 1)
            edge = p1 + p2 * pairs * directions / 2
            if a[d] + a[e] + c * (b[d] + b[e]) > edge + anchors:
                raise ArithmeticError(("edge inequality failed", n, d, e, c))
            checks += 1

    # For a counterexample, each eligible anchor contributes a nonpositive
    # term after its incident gains have been included in the edge test.
    vertex = {d: first(n, drawn, d) + d * a[d]
              + ANCHOR_WEIGHT * (d >= 11) * (baseline - 19 - base[d]) for d in degrees}
    value = sum(min(vertex[d] + 2 * r * b[d] for d in degrees if choose(d, 2) >= r)
                for r in ranks(n))
    return value, checks


def run():
    large = sum(first(45, 27, least_degree(r)) for r in ranks(45))
    cases = [("pool of 45", large)]
    for n in range(38, 45):
        low, checks = small_degrees(n)
        cases.append((f"n={n}, degree at most 20 ({checks} edge checks)", low))
        cases.append((f"n={n}, degree at least 21", fixed_high_vertex(n)))
    for label, value in cases:
        excess = value - 19
        if excess <= 0:
            raise ArithmeticError((label, excess))
        print(f"{label}: excess = {excess} ({float(excess):.9f})")


if __name__ == "__main__":
    run()
