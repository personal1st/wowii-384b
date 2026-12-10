"""Independently certify the q=9, M=29 catalogue and the matching cases.

Only the graph6 keys are read from the main search. No graph library, search
outcomes, labelled exterior catalogue or cross-edge search is required.
"""
from collections import Counter
from itertools import chain, combinations, permutations, product
from math import comb, factorial
from pathlib import Path
import json


def demand(condition, reason):
    if not condition:
        raise ValueError(reason)


def decode(code):
    values = [ord(c) - 63 for c in code]
    demand(len(values) == 7 and values[0] == 9 and all(0 <= v < 64 for v in values), code)
    bits = [(v >> k) & 1 for v in values[1:] for k in reversed(range(6))]
    rows = [0] * 9
    for (v, u), edge in zip(((v, u) for v in range(9) for u in range(v)), bits, strict=True):
        if edge:
            rows[v] |= 1 << u
            rows[u] |= 1 << v
    return rows


def orbit(rows):
    # Sort vertices by degree. Every labelling in the canonical order comes
    # from permuting within these blocks. The multiplicity of its least code
    # is exactly the order of the automorphism group.
    blocks = {}
    for i, row in enumerate(rows):
        blocks.setdefault(row.bit_count(), []).append(i)
    parts = [list(permutations(blocks[d])) for d in sorted(blocks)]
    least = None
    multiplicity = 0
    for labels in product(*parts):
        order = list(chain.from_iterable(labels))
        code = 0
        for i, x in enumerate(order):
            for j in range(i):
                code = 2 * code + ((rows[x] >> order[j]) & 1)
        if least is None or code < least:
            least, multiplicity = code, 1
        elif code == least:
            multiplicity += 1
    return least, factorial(len(rows)) // multiplicity


def keeping(cone, size):
    witnesses = []
    for k in combinations(range(10), size):
        mask = sum(1 << i for i in k)
        if all(mask & (1 << i) or (row & mask).bit_count() >= 2 for i, row in enumerate(cone)):
            witnesses.append(mask)
    return witnesses


def audit_cone(code, rows):
    cone = [r | 512 for r in rows] + [511]
    edges = [(1 << u) | (1 << v) for u, v in combinations(range(9), 2) if rows[u] & (1 << v)]
    cost = [sum(a & edge == edge for edge in edges) for a in range(512)]
    initial = sorted(row.bit_count() + cost[row] for row in rows)
    if any(t > 20 + i for i, t in enumerate(initial)):
        return None
    budget = 216 - sum(initial)  # sum of the nine largest counts below 29
    demand(budget < 42, (code, "empty exterior"))
    pairs = keeping(cone, 2)
    triples = keeping(cone, 3)
    all_pairs_extend = all(any((1 << u | 1 << v) & h == (1 << u | 1 << v) for h in triples)
                           for u, v in combinations(range(9), 2))
    demand(pairs or all_pairs_extend, (code, "exterior with adjacent edges"))

    # A matching edge with endpoints x,y has counts e(A_x)+d and e(A_y)+d.
    # Distinct counts force one endpoint to touch both ends of a base edge.
    # If that edge meets a retained cone pair, eight cone points and the
    # exterior endpoint can already be deleted, keeping its partner.
    inner_edges = [edge for edge in edges if all(edge & k == 0 for k in pairs)]
    max_labels = 0
    for edge in inner_edges:
        restrictions = pairs + [h for h in triples if h & edge]
        possible = {cost[a] for a in range(512) if cost[a] > 0 and
                    all((a & k).bit_count() <= 1 for k in restrictions)}
        max_labels = max(max_labels, len(possible))
    # If every pair extends, the two endpoints share at most one base
    # neighbour. The increment in the base counts is at least 2*21-3=39.
    demand(max_labels < 4 or (all_pairs_extend and budget < 39), (code, "one matching edge"))

    # Pin a base edge in the contact set of each of two exterior edges.
    # Keeping both exterior partners and a cone triple meeting both pinned
    # edges supplies the two witnesses for each deleted exterior endpoint.
    for i, edge in enumerate(inner_edges):
        for other in inner_edges[i:]:
            demand(any((edge & h) and (other & h) for h in triples), (code, "two matching edges"))
    return bool(pairs), all_pairs_extend, max_labels


def main():
    data = json.loads(Path(__file__).with_name("q9_m29.json").read_bytes())
    shapes = {}
    maxima = Counter()
    results = []
    for code in data["neighbourhoods"]:
        rows = decode(code)
        demand(sum(r.bit_count() for r in rows) == 58 and max(r.bit_count() for r in rows) < 8,
               (code, "wrong edge count or isolated vertex in complement"))
        key, mass = orbit(rows)
        demand(key not in shapes, (code, "repeated isomorphism class"))
        shapes[key] = mass
        result = audit_cone(code, rows)
        if result is not None:
            results.append(result)
            maxima[result[2]] += 1
    expected = sum((-1)**i * comb(9, i) * comb(comb(9-i, 2), 7) for i in range(10))
    demand(sum(shapes.values()) == expected == 1351980, "missing labelled complements")
    demand(len(shapes) == 33 and len(results) == 29, "catalogue discrepancy")
    print("graph6 classes:", len(shapes), "labelled graphs:", expected, "eligible:", len(results))
    print("cones with a two-point witness:", sum(pair for pair, _, _ in results))
    print("cones covering every base pair with a triple:", sum(cover for _, cover, _ in results))
    print("maximum available isolated labels for one exterior edge:", dict(sorted(maxima.items())))
    print("all eligible cones exclude 0, 1, 2 and 3 matching edges")


if __name__ == "__main__":
    main()
