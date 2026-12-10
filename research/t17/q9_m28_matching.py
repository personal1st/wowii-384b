"""Check every matching exterior for q=9, M=28 by retained cone sets.

The only input from q9_m28.json is the list of neighbourhood graph6 strings.
All counts and all support families are reconstructed with the standard library.
"""

from itertools import combinations, combinations_with_replacement
from math import comb
from pathlib import Path
import json

from q9_m29_audit import decode, demand, keeping, orbit


def cone_data(code, maximum=28):
    rows = decode(code)
    edges = [(1 << u) | (1 << v) for u, v in combinations(range(9), 2)
             if rows[u] & (1 << v)]
    demand(len(edges) == maximum and all(row.bit_count() < 8 for row in rows),
           (code, "wrong edge count or isolated vertex in the complement"))
    costs = [sum(mask & edge == edge for edge in edges) for mask in range(512)]
    initial = sorted(row.bit_count() + costs[row] for row in rows)
    eligible = all(value <= maximum - 9 + i for i, value in enumerate(initial))
    return [row | 512 for row in rows] + [511], edges, costs, eligible


def signatures(masks, retained, threshold):
    # Bit i records that keeping cone set i allows this component to donate
    # an exterior vertex. For a matching edge its partner is retained.
    return {mask: sum(1 << i for i, subset in enumerate(retained)
                      if (mask & subset).bit_count() >= threshold) for mask in masks}


def matching_survivors(code, *, maximum=28, use_quads=True):
    """Count pin multisets passing the relaxation, for 0, 1, 2, 3 exterior edges."""
    cone, edges, costs, eligible = cone_data(code, maximum)
    demand(eligible, (code, "matching check requires an eligible cone"))
    pairs = keeping(cone, 2)
    triples = keeping(cone, 3)
    quads = keeping(cone, 4) if use_quads else []
    pins = [edge for edge in edges if all(not (edge & k) for k in pairs)]
    masks = [a for a, cost in enumerate(costs) if 0 < cost < maximum
             and all((a & k).bit_count() < 2 for k in pairs)]
    pin_triples = signatures(pins, triples, 1)
    pin_quads = signatures(pins, quads, 1)
    row_triples = signatures(masks, triples, 2)
    row_quads = signatures(masks, quads, 2)
    # Identical signatures and labels have the same effect on every constraint.
    options = sorted({(costs[a], row_triples[a], row_quads[a]) for a in masks},
                     reverse=True)

    def add_isolates(count, upper, triples_used, quads_used, quads_twice):
        if count == 0:
            return True
        for label, hit_three, hit_four in options:
            # Visit distinct positive isolate labels in decreasing order.
            if count <= label < upper and not (triples_used & hit_three or
                                               quads_twice & hit_four):
                if add_isolates(count - 1, label, triples_used | hit_three,
                                quads_used | hit_four, quads_twice | (quads_used & hit_four)):
                    return True
        return False

    survivors = []
    for r in range(4):
        passed = 0
        for chosen in combinations_with_replacement(pins, r):
            triples_used = quads_used = quads_twice = 0
            for edge in chosen:
                hit_three, hit_four = pin_triples[edge], pin_quads[edge]
                if triples_used & hit_three or quads_twice & hit_four:
                    break
                triples_used |= hit_three
                quads_twice |= quads_used & hit_four
                quads_used |= hit_four
            else:
                passed += add_isolates(6 - 2*r, maximum, triples_used, quads_used, quads_twice)
        survivors.append(passed)
    return tuple(survivors)


def main():
    codes = json.loads(Path(__file__).with_name("q9_m28.json").read_bytes())["neighbourhoods"]
    masses = {}
    eligible = []
    for code in codes:
        rows = decode(code)
        canonical, mass = orbit(rows)
        demand(canonical not in masses, (code, "repeated isomorphism class"))
        masses[canonical] = mass
        if cone_data(code)[3]:
            eligible.append(code)
    # Inclusion-exclusion removes labelled 8-edge complements with isolates.
    total = sum((-1)**k * comb(9, k) * comb(comb(9-k, 2), 8) for k in range(10))
    demand(sum(masses.values()) == total == 9078165, "incomplete catalogue")
    demand(len(masses) == 124 and len(eligible) == 109, "neighbourhood total")
    triple_exceptions = {}
    for code in eligible:
        fewer = matching_survivors(code, use_quads=False)
        if any(fewer):
            triple_exceptions[code] = fewer
        demand(matching_survivors(code) == (0, 0, 0, 0), (code, "matching survivor"))
    demand(triple_exceptions == {"H]~vvrx": (1, 4, 1, 0)}, triple_exceptions)
    print(f"{len(masses)} classes cover {total} labelled complements; {len(eligible)} eligible")
    print("with pairs and triples only:", triple_exceptions)
    print(f"{4*len(eligible)} matching cases checked; zero survivors")


if __name__ == "__main__":
    main()
