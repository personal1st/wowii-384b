"""Exact certificate for 31 counts using the stronger no-exception degree bounds."""

from fractions import Fraction

from t35_sample import Certificate, high_bound, low_bound, ranks
from t41_sample import least_degree
from t43_sample import choose, first


CERTIFICATES = (
    Certificate(0, 16, 374756,
                (7733, 9857, 9387, 8171, 4533, 1282, -2306, -7961, -10408, -4339, -788, -738, -739, -90, -207, -191, -202),
                (0, 0, 0, 0, 458, 682, 899, 1344, 1327, 571, 152, 96, 69, 0, 0, 0, 0),
                (0, 0, 0, 0, 0, 0, 0, 0, 0, 23361, 40326, 43035, 44229, 48589, 48113, 48317, 48284)),
    Certificate(16, 0, 0,
                (6776, 9253, 9167, 7958, 4461, 1340, -2120, -4142, -57, 964, 596, 340, 124, -306, -304, -220, -250),
                (0, 0, 0, 62, 485, 668, 864, 864, 217, 3, 0, 0, 0, 0, 0, 0, 0),
                (0, 0, 0, 0, 0, 0, 0, 9888, 30363, 39895, 42286, 44236, 44693, 41130, 41357, 42315, 41840)),
    Certificate(0, 0, 0,
                (6594, 7998, 7364, 5850, 3206, 912, -1756, -3463, -1716, -996, -566, 92, -43, -161, -126, -129, -130),
                (0, 0, 0, 176, 428, 540, 675, 680, 332, 148, 80, 0, 0, 0, 0, 0, 0),
                (0, 0, 0, 0, 0, 0, 0, 9502, 22928, 29869, 35871, 41408, 41408, 41030, 41408, 41483, 41517)),
    Certificate(0, 0, 0,
                (7474, 9494, 9241, 8195, 4672, 1654, -1858, -3584, -8091, -2343, -2330, -954, -974, -221, 44, -11, -33),
                (0, 0, 0, 0, 432, 629, 852, 820, 1113, 361, 282, 119, 96, 27, 0, 0, 0),
                (0, 0, 0, 0, 0, 0, 0, 10241, 6289, 28274, 31655, 39715, 41056, 46273, 48524, 48263, 48296)),
)


def improved(rank, cutoff=4):
    d = least_degree(rank)
    return d + int(d >= cutoff and rank >= choose(d, 2) - d + 4)


def dense_centre(d):
    # Assume d=4 first. Once d=4 is ruled out its improvement is unconditional.
    cutoff = 5 if d == 4 else 4
    q = lambda degree: first(30, 20, degree)
    g = Fraction(85, 1000)
    values = {}
    losses = []
    for r in range(1, 31):
        degree = improved(r, cutoff)
        no_even = 1 + (2 * r + 2) // 3
        bonus = min(g, q(max(degree, no_even)) - q(degree))
        values[r] = q(degree) + bonus
        losses.append(q(degree) - q(least_degree(r)))
    # Replace the centre's own contribution by q(d). Any other dense
    # representative has to respect the two-centre lemma when d >= 5.
    centre_loss = max(values[r] - q(d) for r in range(1, choose(d, 2) + 1))
    exception = max(losses) if d == 4 else 0
    return sum(values.values()) - (d + 6) * g - centre_loss - exception


def full_sum(labels, value):
    return sum(value(r, improved(r)) for r in labels)


def run():
    cases = [(f"dense centre d={d}", dense_centre(d)) for d in range(4, 9)]
    cases.append(("pool of 36", full_sum(ranks(31, 36), lambda r, d: first(36, 22, d))))
    edges = 0
    for n in range(30, 36):
        drawn = n - 10 - (n - 30) // 3
        high = high_bound(31, n, drawn, improved, full_sum)
        cases.append((f"n={n}, degree >= 19", high))
        m = 20 if n == 30 else n - 11
        certs = CERTIFICATES[:2] if n == 30 else [CERTIFICATES[2 if n <= 32 else 3]]
        last = 0
        for cert in certs:
            if cert.lo != last or (cert.hi and cert.hi <= cert.lo):
                raise ArithmeticError("interval gap or order")
            last = cert.hi
            bound, checked = low_bound(31, n, m, cert, full_sum)
            cases.append((f"n={n}, degree <= 18, 100U from {cert.lo} to {cert.hi or 'inf'}", bound))
            edges += checked
        if last:
            raise ArithmeticError("missing final interval")
    for label, bound in cases:
        margin = bound - 15
        if margin <= 0:
            raise ArithmeticError((label, margin))
        print(f"{label}: margin = {margin} ({float(margin):.9f})")
    print(f"{edges} edge inequalities and {len(cases)} strict margins checked")


if __name__ == "__main__":
    run()
