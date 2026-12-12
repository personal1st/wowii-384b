"""Exact certificate for the two-stage bound with 36 distinct positive counts."""
from fractions import Fraction
from itertools import combinations_with_replacement
from typing import NamedTuple

from t41_sample import anchor_bound, least_degree
from t43_sample import choose, first, one_fixed


class Certificate(NamedTuple):
    # Breakpoints in hundredths. None means the interval is unbounded above.
    lower: int
    upper: int | None
    # These four quantities have a common denominator of one million.
    beta: int
    degree: tuple[int, ...]
    triangle: tuple[int, ...]
    anchor: tuple[int, ...]


SCALE = 1_000_000
DEGREES = range(2, 21)

# Each vector below is indexed by degree minus two.
CERTIFICATES = (
    Certificate(
        0, 25, 1247508,
        (11999, 14562, 13693, 11571, 5086, -1718, -9647, -13891, -11974, -17146,
         -5281, -4069, -2990, -1551, -168, -691, -534, -253, -259),
        (0, 0, 0, 0, 870, 1497, 2121, 2121, 1571, 1814,
         567, 384, 240, 121, 0, 36, 20, 0, 0),
        (0, 0, 0, 0, 0, 0, 0, 0, 14659, 0,
         46031, 52743, 58030, 67523, 76946, 73232, 74249, 76628, 76385),
    ),
    Certificate(
        25, 35, 639088,
        (11689, 14718, 13817, 11642, 5090, -1378, -10066, -9459, -9018, -4855,
         -3635, -116, -1948, -1629, -413, -901, -626, -631, -534),
        (0, 0, 0, 27, 866, 1426, 2181, 1634, 1276, 655,
         424, 13, 158, 108, 0, 36, 0, 9, 0),
        (0, 0, 0, 0, 0, 0, 0, 16045, 25833, 45516,
         53499, 71322, 63124, 64931, 74405, 70069, 71522, 71588, 72170),
    ),
    Certificate(
        35, 43, 457331,
        (11439, 14749, 13747, 11653, 5093, -1382, -9953, -13808, -4176, -5533,
         414, 273, -125, -349, -1169, -624, -596, -632, -665),
        (0, 0, 0, 16, 863, 1429, 2161, 2118, 746, 721,
         0, 0, 0, 0, 54, 0, 0, 0, 0),
        (0, 0, 0, 0, 0, 0, 0, 1300, 42022, 42725,
         69704, 75759, 75283, 74546, 67180, 69958, 71826, 70804, 69704),
    ),
    Certificate(
        43, None, 0,
        (9355, 11045, 10499, 9175, 4835, 1665, -3190, -5549, -530, -388,
         454, 298, -43, -119, -145, -146, -96, -125, -113),
        (0, 0, 0, 0, 543, 690, 1034, 1032, 252, 148,
         20, 0, 0, 0, 0, 0, 0, 0, 0),
        (0, 0, 0, 0, 0, 0, 0, 9564, 36782, 46083,
         56613, 59172, 58547, 59306, 59822, 60182, 61141, 60639, 60790),
    ),
    Certificate(
        0, 35, 797616,
        (9586, 11842, 11260, 9733, 4051, -1563, -8487, -12147, -10271, -11538,
         -4277, -1389, -1840, -338, -30, -93, -173, -136, -143),
        (0, 0, 0, 0, 771, 1266, 1822, 1822, 1334, 1246,
         460, 155, 153, 28, 0, 0, 0, 0, 0),
        (0, 0, 0, 0, 0, 0, 0, 0, 11992, 9886,
         37506, 51597, 49949, 59542, 62045, 61752, 61220, 61657, 61519),
    ),
    Certificate(
        35, None, 0,
        (7305, 9045, 8577, 7498, 3709, 1270, -2514, -4655, -2104, -381,
         -489, -480, 45, -94, -105, 16, 5, 0, -1),
        (0, 0, 0, 0, 500, 563, 823, 854, 389, 124,
         91, 64, 0, 0, 0, 0, 0, 0, 0),
        (0, 0, 0, 0, 0, 0, 0, 7934, 24318, 36178,
         39791, 42132, 46393, 46133, 46621, 48457, 48440, 48488, 48508),
    ),
)


def ranks(n):
    return [*range(1, 37), *([1] * (n - 36))]


def high_degree(n):
    return anchor_bound(n-1, n-13, 21, ranks(n))


def low_degree(n, cert):
    drawn = n - 12 - (n - 34) // 3
    fixed_drawn = n - 13 - (n - 36) // 3
    lower = Fraction(cert.lower, 100)
    if cert.upper is None and cert.beta != 0:
        raise ArithmeticError("multiplier on absent upper bound")
    upper = Fraction(cert.upper or 0, 100)
    if min(cert.beta, *cert.triangle, *cert.anchor) < 0:
        raise ArithmeticError("negative multiplier")
    a = dict(zip(DEGREES, cert.degree, strict=True))
    b = dict(zip(DEGREES, cert.triangle, strict=True))
    anchor = dict(zip(DEGREES, cert.anchor, strict=True))

    base = {d: first(n - 1, fixed_drawn, d) for d in DEGREES}
    gain = {d: one_fixed(n - 1, fixed_drawn, d) - base[d] for d in DEGREES}
    baseline = sum(base[least_degree(r)] for r in ranks(n))
    denominator = choose(n, drawn)
    for d, e in combinations_with_replacement(DEGREES, 2):
        fixed_gain = anchor[d] * gain[e] + anchor[e] * gain[d]
        for c in range(1, d):
            union = d + e - c
            p1 = Fraction(choose(n - union, drawn - union + 1), denominator)
            p2 = Fraction(choose(n - union, drawn - union + 2), denominator)
            pairs = (d - 1 - c) * (e - 1 - c)
            directions = Fraction(1, d - 1) + Fraction(1, e - 1)
            edge = p1 + p2 * pairs * directions / 2
            if a[d] + a[e] + c * (b[d] + b[e]) > SCALE * edge + fixed_gain:
                raise ArithmeticError(("edge inequality", n, cert.lower, d, e, c))

    vertex = {d: SCALE * first(n, drawn, d) + d * a[d]
              + anchor[d] * (baseline + lower - 18 - base[d])
              for d in DEGREES}
    total = -cert.beta * upper
    for r in ranks(n):
        degree_min = least_degree(r)
        total += min(vertex[d] + 2 * r * b[d] + cert.beta * (base[d] - base[degree_min])
                     for d in DEGREES if d >= degree_min)
    return total / SCALE


def run():
    large = sum(first(45, 27, least_degree(r)) for r in ranks(45))
    cases = [("pool of 45", large)]
    for n in range(36, 45):
        cases.append((f"n={n}, maximum degree >= 21", high_degree(n)))
        certs = CERTIFICATES[:4] if n == 36 else CERTIFICATES[4:]
        last = 0
        for cert in certs:
            if cert.lower != last or (cert.upper is not None and cert.upper <= cert.lower):
                raise ArithmeticError(("interval gap or order", n, last, cert))
            last = cert.upper
            label = f"n={n}, maximum degree <= 20, 100U from {cert.lower} to {cert.upper}"
            cases.append((label, low_degree(n, cert)))
        if last is not None:
            raise ArithmeticError("missing final interval")
    for label, bound in cases:
        if bound <= 18:
            raise ArithmeticError((label, bound))
        print(f"{label}: excess = {bound-18} ({float(bound-18):.9f})")


if __name__ == "__main__":
    run()
