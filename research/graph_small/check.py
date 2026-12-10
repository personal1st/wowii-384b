"""Finite neighbourhood certificate for WOWII 384b when t = 7 or 8."""

import json
from collections import Counter
from itertools import combinations, permutations


# Edges on vertices 0,...,q-1. Each representative omits the additional cone vertex.
REPRESENTATIVES = (
    (4, ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))),
    (5, ((0, 1), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4))),
    (5, ((0, 1), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4))),
    (6, ((0, 4), (1, 5), (2, 3), (3, 4), (3, 5), (4, 5))),
)


def all_labellings(size, edges):
    return {frozenset(tuple(sorted((p[a], p[b]))) for a, b in edges)
            for p in permutations(range(size))}


def removable_sets(neighbours, count):
    result = []
    for chosen in combinations(range(len(neighbours)), count):
        removed = frozenset(chosen)
        if all(len(neighbours[v] - removed) >= 2 for v in removed):
            result.append(removed)
    return result


def triangle_counts(neighbours):
    counts = [0] * len(neighbours)
    for a, b, c in combinations(range(len(neighbours)), 3):
        if b in neighbours[a] and c in neighbours[a] and c in neighbours[b]:
            for v in (a, b, c):
                counts[v] += 1
    return sorted(set(counts))


def census():
    lookup = {}
    for number, (size, edges) in enumerate(REPRESENTATIVES, 1):
        for labelled in all_labellings(size, edges):
            assert (size, labelled) not in lookup
            lookup[size, labelled] = number
    survivor_counts = Counter()
    certificates = {}
    tested = {}
    for size in range(1, 7):
        possible_edges = list(combinations(range(size), 2))
        tested[size] = 1 << len(possible_edges)
        for bits in range(tested[size]):
            if bits.bit_count() < 6:
                continue
            edges = frozenset(e for j, e in enumerate(possible_edges) if bits & (1 << j))
            adj = [set() for _ in range(size)]
            for a, b in edges:
                adj[a].add(b)
                adj[b].add(a)
            if any(not row or len(row) > 3 for row in adj):
                continue
            cone = [row | {size} for row in adj] + [set(range(size))]
            if removable_sets(cone, 4):
                continue
            number = lookup[size, edges]
            triples = removable_sets(cone, 3)
            for pair in combinations(range(size + 1), 2):
                assert any(s.isdisjoint(pair) for s in triples), (number, pair)
            values = triangle_counts(cone)
            assert len(set(values) | {0}) <= 6
            survivor_counts[number] += 1
            details = {"neighbourhood_order": size, "edges": len(edges),
                       "removable_triples": len(triples), "triangle_values": values,
                       "pairs_checked": size * (size + 1) // 2}
            assert certificates.setdefault(number, details) == details
    assert sum(survivor_counts.values()) == len(lookup)
    return {"labelled_graphs_by_order": tested,
            "total": sum(tested.values()),
            "cones_without_four_removable_vertices": dict(sorted(survivor_counts.items())),
            "certificates": dict(sorted(certificates.items()))}


if __name__ == "__main__":
    print(json.dumps(census(), ensure_ascii=False, indent=2))
