"""Exact first moments for uniformly sampling representatives without replacement."""

from fractions import Fraction
from math import comb


def lower_bound(t):
    if t < 6:
        raise ValueError("The bound uses at least five candidates.")
    s = t - 1
    m = (5 * s + 7) // 8
    total = Fraction()
    for rank in range(1, t):
        d = next(d for d in range(2, s) if comb(d, 2) >= rank)
        # Failure means zero or one of the d potential neighbours remains outside the sample.
        bad = comb(m - 1, d) + (s - m) * comb(m - 1, d - 1)
        total += Fraction(m, s) * (1 - Fraction(bad, comb(s - 1, d)))
    return m, total


if __name__ == "__main__":
    for t in [40, 42, *range(44, 52)]:
        m, expectation = lower_bound(t)
        margin = expectation - ((t + 1) // 2 - 1)
        assert margin > 0
        print(f"t={t}, sample={m}/{t-1}, exact margin={margin}")
