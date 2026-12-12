"""Exact check of the two cases at 38 distinct vertex triangle counts."""

from fractions import Fraction

from t43_struct import bound


if __name__ == "__main__":
    cases = [
        (5, 3, 20, 6, (), Fraction(20621023, 98170800)),
        (0, 0, 23, None, (6,), Fraction(3670981, 81427824)),
    ]
    for clique, deleted, sample, anchor, improved, margin in cases:
        value, degrees = bound(clique, deleted, sample, anchor, improved, ranks=37)
        if value - 18 != margin or margin <= 0:
            raise ArithmeticError((clique, value, margin))
        print(f"Clique size {clique}, degrees {sorted(degrees.items())}, E >= 18 + {margin}")
