"""Exact finite arithmetic for the t >= 52 proof. Run with Python 3."""
from fractions import Fraction
from math import comb


P = Fraction(16, 25)


def minimum_degree(index):
    degree = 1  # Connected graph of order > 2.
    while comb(degree, 2) < index:
        degree += 1
    return degree


def removable_probability(degree):
    return P * (1 - P**degree - degree * (1 - P) * P ** (degree - 1))


def expectation_bound(t):
    return sum(removable_probability(minimum_degree(i)) for i in range(t))


if __name__ == "__main__":
    for t in (52, 53):
        target = (t + 1) // 2
        gap = expectation_bound(t) - (target - 1)
        assert gap > 0
        print(f"t={t}, target={target}, E_lower-(target-1)={gap}")
    assert minimum_degree(52) == 11
    step = removable_probability(11) - Fraction(1, 2)
    assert step > 0
    print(f"d=11, q(d)-1/2={step}")
