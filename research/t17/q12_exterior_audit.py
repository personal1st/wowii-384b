"""Independently rule out all three-vertex exteriors by a triangle-count collision.

The default catalogue supplies canonical twelve-vertex base codes as JSON integers.
The extension check only uses five retained cone vertices and distinct positive counts.
"""

from argparse import ArgumentParser
from itertools import combinations
import json
from pathlib import Path


BASE = (1 << 12) - 1
APEX = 1 << 12
FIVE = [k for k in range(1 << 13) if k.bit_count() == 5]


def cone_rows(code, maximum):
    if type(code) is not int or not 0 <= code < 1 << 66 or code.bit_count() != maximum:
        raise ValueError(("invalid 66-bit base code", code, maximum))
    base = [0] * 12
    index = 65
    for v in range(1, 12):
        for u in range(v):
            if code >> index & 1:
                base[u] |= 1 << v
                base[v] |= 1 << u
            index -= 1
    return [row | APEX for row in base] + [BASE]


def exterior_candidates(cone):
    # Each such K witnesses deletion of the eight other cone vertices.
    good = [k for k in FIVE if all(k >> u & 1 or (k & row).bit_count() >= 2
                                   for u, row in enumerate(cone))]
    if not good:
        raise ValueError(("no supported five-set in cone", cone))
    covered = 0
    for k in good:
        covered |= k

    isolated, matched = [], []
    for mask in range(1 << 12):
        # A ninth deletion is immediate if any good K meets this mask twice.
        if any((mask & k).bit_count() >= 2 for k in good):
            continue
        twice = sum((mask & row).bit_count() for u, row in enumerate(cone)
                    if mask >> u & 1)
        count = twice // 2
        if count:
            isolated.append((mask, count))
        # With a retained exterior partner even one contact with K would suffice.
        if mask & covered == 0:
            matched.append((mask, count))

    # An exterior vertex of exterior degree at least two could itself be deleted
    # together with the eight. Relabel the possible single exterior edge as 13~14.
    for (a, p), (b, q), (c, r) in combinations(isolated, 3):
        if len({p, q, r}) == 3:
            yield a, b, c, False
    for (a, p), (b, q) in combinations(matched, 2):
        common = (a & b).bit_count()
        p, q = p + common, q + common
        if min(p, q) > 0 and p != q:
            for c, r in isolated:
                if r != p and r != q:
                    yield a, b, c, True


def triangle_counts(cone, a, b, c, matched):
    rows = cone + [a, b, c]
    if matched:
        rows[13] |= 1 << 14
        rows[14] |= 1 << 13
    for v, contacts in enumerate((a, b, c), 13):
        for u in range(12):
            if contacts >> u & 1:
                rows[u] |= 1 << v
    # Each pair of adjacent neighbours is counted from each of its endpoints.
    return [sum((row & other).bit_count() for u, other in enumerate(rows)
                if row >> u & 1) // 2 for row in rows]


def audit(codes, maximum):
    checked = 0
    for code in codes:
        cone = cone_rows(code, maximum)
        for a, b, c, matched in exterior_candidates(cone):
            counts = triangle_counts(cone, a, b, c, matched)
            if min(counts[13:]) <= 0 or len(set(counts[13:])) != 3:
                raise ArithmeticError(("incorrect exterior counts", counts))
            if len(set(counts)) == 16:
                raise ValueError(("extension with sixteen distinct counts",
                                  cone, a, b, c, matched, counts))
            checked += 1
    return checked


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("catalogue", type=Path, nargs="?",
                        default=Path(__file__).with_name("q12_cone.json"))
    args = parser.parse_args()
    cases = json.loads(args.catalogue.read_text(encoding="utf-8"))["cases"]
    expected = {31: (375, 131096), 32: (7, 0), 33: (0, 0), 34: (0, 0), 35: (0, 0)}
    if set(cases) != {str(m) for m in expected}:
        raise ValueError(("unexpected case keys", sorted(cases)))
    for maximum, (base_count, extension_count) in expected.items():
        codes = cases[str(maximum)]["base_codes"]
        if len(codes) != base_count or len(set(codes)) != base_count:
            raise ValueError(("catalogue size or uniqueness mismatch", maximum))
        checked = audit(codes, maximum)
        if checked != extension_count:
            raise ValueError(("extension count mismatch", maximum, checked, extension_count))
        print(f"M={maximum}: {len(codes)} bases, {checked} exterior assignments, "
              "0 with sixteen distinct counts")
