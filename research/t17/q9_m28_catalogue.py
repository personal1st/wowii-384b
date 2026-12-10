"""Certify both graph6 input lists, their orbit masses, and fixed-edge deletions.

Reads the search inputs only. Uses the Python standard library.
"""
from collections import Counter
from itertools import combinations
import json
from math import comb
from pathlib import Path

from q9_m29_audit import decode, demand, orbit


def decode_six(code):
    values = [ord(c) - 63 for c in code]
    demand(len(values) == 4 and values[0] == 6 and all(0 <= x < 64 for x in values)
           and values[-1] % 8 == 0, ("invalid six-vertex graph6", code))
    bits = [v >> n & 1 for v in values[1:] for n in reversed(range(6))]
    rows = [0] * 6
    order = ((u, v) for v in range(6) for u in range(v))
    for i, (u, v) in enumerate(order):
        if bits[i]:
            rows[u] |= 1 << v
            rows[v] |= 1 << u
    return rows


def removable(rows, mask):
    return 0 <= mask < 1 << len(rows) and all(
        not mask >> v & 1 or (row & ~mask).bit_count() >= 2 for v, row in enumerate(rows)
    )


def maximum_deletions(rows):
    best = 0
    for mask in range(1 << len(rows)):
        if mask.bit_count() > best and removable(rows, mask):
            best = mask.bit_count()
    return best


def register(orbits, rows):
    key, mass = orbit(rows)
    demand(key not in orbits, ("two isomorphic inputs", key))
    orbits[key] = mass


def audit(receipt):
    inside = {}
    outside = {}
    cone_ranks = Counter()
    outer_ranks = Counter()
    ranks = {}
    for code in receipt["exterior_graph6"]:
        rows = decode_six(code)
        register(outside, rows)
        rank = maximum_deletions(rows)
        mask = receipt["exterior_deletion_mask"][code]
        demand(mask.bit_count() == rank and removable(rows, mask), ("exterior witness", code))
        outer_ranks[rank] += 1
        ranks[code] = rank
    for code, report in receipt["neighbourhoods"].items():
        rows = decode(code)
        demand(sum(r.bit_count() for r in rows) == 56 and all(r.bit_count() < 8 for r in rows),
               ("wrong neighbourhood", code))
        register(inside, rows)
        initial = []
        for row in rows:
            neighbours = [v for v in range(9) if row >> v & 1]
            base_edges = sum(rows[u] >> v & 1 for u, v in combinations(neighbours, 2))
            initial.append(len(neighbours) + base_edges)
        eligible = all(t <= 19 + i for i, t in enumerate(sorted(initial)))
        demand(sorted(initial) == report["base_counts"] and
               eligible == (not report.get("excluded_initial_labels", False)), ("labels", code))
        if not eligible:
            continue
        cone = [r | 512 for r in rows] + [511]
        rank = maximum_deletions(cone)
        mask = report["cone_deletion_mask"]
        demand(mask.bit_count() == rank and removable(cone, mask), ("cone witness", code))
        cone_ranks[rank] += 1
        fixed = report["fixed_witnesses"]
        expected = {w for w, outer in ranks.items() if rank + outer >= 9}
        demand(len(fixed) == len(expected) and set(fixed) == expected, ("fixed pairs", code))
        covered = fixed + list(report["nonmatching"]) + list(report["matching"])
        demand(len(covered) == len(ranks) and set(covered) == set(ranks), ("pair coverage", code))
    # Inclusion-exclusion over the isolated vertices in an eight-edge complement.
    target = sum((-1)**i * comb(9, i) * comb(comb(9-i, 2), 8) for i in range(10))
    demand(sum(inside.values()) == target == 9078165, "nine-vertex catalogue incomplete")
    demand(sum(outside.values()) == 1 << 15, "six-vertex catalogue incomplete")
    demand(len(inside) == 124 and len(outside) == 156, "unexpected number of classes")
    demand(cone_ranks == {7: 69, 8: 40}, ("cone ranks", cone_ranks))
    fixed = sum(n*m for a, n in cone_ranks.items() for b, m in outer_ranks.items() if a+b >= 9)
    demand(fixed == 15464, ("fixed deletions", fixed))
    print(f"{len(inside)} neighbourhoods cover {target:,} labelled graphs")
    print(f"{len(outside)} exteriors cover {sum(outside.values()):,} labelled graphs")
    print(f"eligible cone ranks {dict(sorted(cone_ranks.items()))}, "
          f"exterior ranks {dict(sorted(outer_ranks.items()))}")
    print(f"{fixed:,} of {cone_ranks.total()*len(outside):,} pairs have a fixed nine-set")


if __name__ == "__main__":
    audit(json.loads(Path(__file__).with_name("q9_m28.json").read_bytes()))
