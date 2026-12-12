"""The two-round argument for 35 distinct positive counts, with new weights."""
from fractions import Fraction

from t41_sample import anchor_bound, least_degree, two_rounds
from t43_sample import first


DEGREE = (250, 250, 250, 250, 250, 94, -142, -155, -200, -225, -240, -250, -280, -270, -255)
TRIANGLE = (0, 0, 0, 0, 0, 26, 56, 31, 11, 0, 0, 0, 0, 0, 0)


def ranks(n):
    return [*range(1, 36), *([1] * (n-35))]


if __name__ == "__main__":
    large = sum(first(38, 23, least_degree(r)) for r in ranks(38))
    cases = [("pool of 38", large)]
    for n in range(35, 38):
        low, checks = two_rounds(n, n-13, ranks(n), Fraction(1, 100000), DEGREE, TRIANGLE)
        cases.append((f"n={n}, maximum degree <= 16 ({checks} edge checks)", low))
        cases.append((f"n={n}, maximum degree >= 17", anchor_bound(n-1, n-13, 17, ranks(n))))
    for label, value in cases:
        if value <= 17:
            raise ArithmeticError((label, value))
        print(f"{label}: excess over 17 = {value-17}")
